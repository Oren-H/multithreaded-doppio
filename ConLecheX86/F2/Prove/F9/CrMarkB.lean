import ConLecheX86.F2.Prove.F9.CrOut
import ConLecheX86.F2.Prove.F9.CrCall
import ConLecheX86.Prove.F9.LpFacts
import X86WP.Heap.Store
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.Prove.Kit.Atoms
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp ConLecheX86.Prove.Walk
open ConLecheX86.Prove.Env
open ConLecheX86.F2.Prove.F9.CrCode
open ConLecheX86.Prove.Kit

/-! ## Three tactics for stepped states the kernel must not compare -/

/-- `xcutm5F j`: `exit_cut` at the cut `j` WITHOUT `xcut`'s definitional normalisation of the stepped state; the
three goals are left as they are. -/
macro "xcutm5F " j:term : tactic =>
  `(tactic| refine X86WP.Loop.exit_cut $j rfl (fun $(Lean.mkIdent `m) $(Lean.mkIdent `hm) => ⟨?_, ?_, ?_⟩))

open Lean Elab Tactic Meta in
/-- `xexact5F h`: close the goal with `h` only when its type IS the goal (no definitional unfolding for the kernel to
redo on a stepped state). -/
elab "xexact5F " h:term : tactic => withMainContext do
  let g ← getMainGoal
  let e ← Term.elabTerm h none
  let ty ← instantiateMVars (← inferType e)
  let tgt ← instantiateMVars (← g.getType)
  if ty.consumeMData == tgt.consumeMData then
    g.assign e; replaceMainGoal []
  else throwError "xexact5F: the types differ:{indentExpr ty}\nand the goal{indentExpr tgt}"

macro "xn5F " h:term : tactic => `(tactic| (xnormt; xexact5F $h))

open Lean Elab Tactic Meta in
elab "xatomF " e:term " as " x:ident " with " h:ident : tactic => withMainContext do
  let v ← instantiateMVars (← Lean.Elab.Tactic.elabTerm e none)
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless (t.find? (· == v)).isSome do throwError "xatomF: the term does not occur in the goal:{indentExpr v}"
  let g' ← ConLecheX86.Prove.Kit.atomize g v x.getId h.getId
  replaceMainGoal [g']

namespace ConLecheX86.F2.Prove.F9.Cr
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

open ConLecheX86.Prove.F9.Lp (put2_eq)

/-! ## The slot of kind 5 as a named function -/

/-- The area slot of a key in kind 5 (`crKind`). -/
def crJB (key : BitVec 64) : Nat := kslot crKind (slotOf key)

/-- **The memo slot's address** of a key: byte `16 * crJB key` of the walk area at `A`. -/
def crSlotB (A key : BitVec 64) : BitVec 64 := A + BitVec.ofNat 64 (16 * crJB key)

theorem crJB_lt (key : BitVec 64) : 2 * crJB key + 1 < aWords := by
  have hs := slotOf_lt key
  unfold crJB kslot crKind at *
  simp only [kSlots, aWords, kWords] at *
  lia

/-- `y &&& -16` is `y` rounded down to 16. -/
theorem and_m16_toNatB (y : BitVec 64) : (y &&& 18446744073709551600#64).toNat = 16 * (y.toNat / 16) := by
  rw [BitVec.toNat_and]
  have hm : (18446744073709551600#64).toNat = (2 ^ 60 - 1) <<< 4 := by decide
  rw [hm, ConLecheX86.Prove.Store.and_mask]
  have := y.isLt
  lia

/-- The text's slot offset `((HC * key) >> 44) & -16` is `16 * slotOf key`. -/
theorem off5B (key : BitVec 64) :
    ((11400714819323198485#64 * key) >>> 44 &&& 18446744073709551600#64).toNat = 16 * slotOf key := by
  rw [and_m16_toNatB, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  unfold slotOf WHC
  rw [BitVec.mul_comm, Nat.div_div_eq_div_mul]

/-- **The text's slot address is `crSlotB`**: the offset plus `rbx` = the walk area's address `A` with kind 5's
offset `5 * 2^20`. -/
theorem slot_eq5B (A key : BitVec 64) :
    ((11400714819323198485#64 * key) >>> 44 &&& 18446744073709551600#64) + (A + 5242880#64) = crSlotB A key := by
  have e1 := off5B key
  have hs := slotOf_lt key
  apply BitVec.eq_of_toNat_eq
  have hA := A.isLt
  unfold crSlotB crJB kslot crKind at *
  simp only [kSlots, aWords, kWords] at *
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, e1, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  lia

theorem slot_eq5cB (A key : BitVec 64) :
    (A + 5242880#64) + ((11400714819323198485#64 * key) >>> 44 &&& 18446744073709551600#64) = crSlotB A key := by
  rw [BitVec.add_comm]; exact slot_eq5B A key

/-- The slot's 16 bytes lie inside the walk area. -/
theorem slot_in5B (A key : BitVec 64) :
    (crSlotB A key - A).toNat = 16 * crJB key ∧ 16 * crJB key + 16 ≤ 8 * aWords := by
  have hj := crJB_lt key
  unfold crSlotB
  rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
  simp only [aWords, kWords] at *
  constructor <;> lia

/-! ## The slot as two 8-byte cells -/

/-- The walk area's words outside slot `crJB key` (words `2 crJB key` and `2 crJB key + 1`). -/
def Rest5B (A : BitVec 64) (ws : List (BitVec 64)) (key : BitVec 64) : SepProp :=
  (A ↦₆₄* ws.take (2 * crJB key)) ∗ ((crSlotB A key + 16#64) ↦₆₄* ws.drop (2 * crJB key + 2))

theorem drop_cons5B {ws : List (BitVec 64)} {i : Nat} (hi : i < ws.length) :
    ws.drop i = ws.getD i 0#64 :: ws.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- **The slot's two cells**: the key word at `crSlotB A key`, the stamp-and-result word 8 bytes above. -/
theorem split5B (A : BitVec 64) (ws : List (BitVec 64)) (key : BitVec 64) (hl : ws.length = aWords) :
    (A ↦₆₄* ws) = (crSlotB A key ↦₆₄ ws.getD (2 * crJB key) 0#64) ∗
      (((crSlotB A key + 8#64) ↦₆₄ ws.getD (2 * crJB key + 1) 0#64) ∗ Rest5B A ws key) := by
  have hj := crJB_lt key
  rw [ConLecheX86.Prove.Store.words_cell A ws (2 * crJB key) (by lia)]
  have e : A + BitVec.ofNat 64 (8 * (2 * crJB key)) = crSlotB A key := by
    unfold crSlotB; rw [show 8 * (2 * crJB key) = 16 * crJB key by lia]
  rw [e, drop_cons5B (show 2 * crJB key + 1 < ws.length by lia), pointsToWords64_cons]
  have e16 : crSlotB A key + 8#64 + 8#64 = crSlotB A key + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [e16, show 2 * crJB key + 1 + 1 = 2 * crJB key + 2 by lia]
  unfold Rest5B
  rw [sepConj_left_comm (A ↦₆₄* ws.take (2 * crJB key))]

theorem take_set_ge5B {α : Type} (l : List α) {i n : Nat} (h : n ≤ i) (v : α) :
    (l.set i v).take n = l.take n := by
  apply List.ext_getElem (by simp only [List.length_take, List.length_set])
  intro m h1 h2
  simp only [List.length_take, List.length_set] at h1
  simp only [List.getElem_take, List.getElem_set]
  split <;> first | lia | rfl

theorem drop_set_lt5B {α : Type} (l : List α) {i n : Nat} (h : i < n) (v : α) :
    (l.set i v).drop n = l.drop n := by
  apply List.ext_getElem (by simp only [List.length_drop, List.length_set])
  intro m h1 h2
  simp only [List.getElem_drop, List.getElem_set]
  split <;> first | lia | rfl

theorem rest5_setB (A : BitVec 64) (ws : List (BitVec 64)) (key k W : BitVec 64) :
    Rest5B A ((ws.set (2 * crJB key) k).set (2 * crJB key + 1) W) key = Rest5B A ws key := by
  unfold Rest5B
  rw [take_set_ge5B _ (by lia), take_set_ge5B _ (by lia), drop_set_lt5B _ (by lia), drop_set_lt5B _ (by lia)]

/-- **The text's two stores folded back**: the slot's cells after the stores, with the rest, are the area with
the two words set. -/
theorem join5B (A : BitVec 64) (ws : List (BitVec 64)) (key : BitVec 64) (hl : ws.length = aWords)
    (k W : BitVec 64) :
    (crSlotB A key ↦₆₄ k) ∗ (((crSlotB A key + 8#64) ↦₆₄ W) ∗ Rest5B A ws key) =
      (A ↦₆₄* ((ws.set (2 * crJB key) k).set (2 * crJB key + 1) W)) := by
  have hj := crJB_lt key
  have hl' : ((ws.set (2 * crJB key) k).set (2 * crJB key + 1) W).length = aWords := by
    simp only [List.length_set]; exact hl
  have g0 : ((ws.set (2 * crJB key) k).set (2 * crJB key + 1) W).getD (2 * crJB key) 0#64 = k := by
    rw [Walk.getD_set_ne _ _ _ (by lia), Walk.getD_set_same _ _ _ (by lia)]
  have g1 : ((ws.set (2 * crJB key) k).set (2 * crJB key + 1) W).getD (2 * crJB key + 1) 0#64 = W := by
    rw [Walk.getD_set_same _ _ _ (by rw [List.length_set]; lia)]
  rw [split5B A _ key hl', rest5_setB, g0, g1]

/-! ## The hit and the put -/

/-- **The text's put keeps `AOKf`**: the key word, then the stamp-and-result word `W` (stamp = the generation,
result = 1), at slot `crJB key`, for a key whose answer is `true`. -/
theorem put5fB {ans : Handle → Option Bool} {x : CArgs} {aws : List (BitVec 64)} {f : Nat}
    (hok : AOKf ans x aws f) (key : BitVec 64) (hkey : ans key.toNat = some true) (W : BitVec 64)
    (hlo : W.setWidth 32 = x.gen) (hhi : (W >>> 32).setWidth 32 = 1#32) :
    AOKf ans x ((aws.set (2 * crJB key) key).set (2 * crJB key + 1) W) f := by
  obtain ⟨⟨hl, hm, hs, hlive⟩, hf⟩ := hok
  have hj := crJB_lt key
  rw [put2_eq aws (crJB key) key W (by lia), hlo, hhi]
  exact ⟨⟨by rw [length_wPut]; exact hl, memo_put hm hl (by decide) (slotOf_lt key) hkey,
    stamps_put hs _ (by lia) _ _,
    fun k hk hne => LiveFrom.put_ne (hlive k hk hne) hne (slotOf_lt key) _ _ _⟩, hf⟩

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_markB {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : CArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) (v : NodeE) (aws : List (BitVec 64)) (f : Nat) :
    (cuts ans x R ra t).Region ((crGoX ans).Outcome 0 x R ra t) (.mark v aws f) := by
  xenter hk
  obtain ⟨⟨hrs, hbx1, h121, h131, h141, h151, hbp, hdf, hkept⟩, hent, hv, hans, haok⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, h12, hdi, hok, hrep, ⟨v', hv'⟩, hhn, hspec, hal, hmo, hst, hlo, hA, hf64⟩,
    ⟨hsacc, heacc, hrH, hrL, hwG, hwA, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h141]; exact h14
  have hbxs : s.regs.rbx.toBitVec = x.A + 5242880#64 := by rw [hbx1]; exact hbx
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hlo8 : x.lo.toNat + 8 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hlen : aws.length = aWords := haok.1.1
  have hkey : ans s.regs.rbp.toBitVec.toNat = some true := by rw [hbp]; exact hans
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec := hrs.symm
  have hW : WrOK s.regs.rsp.toBitVec 16 := by
    have := (StackArea.guard (slack := 8) hsa (by lia)).2
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec from e1] at this; exact this
  have hR : RdOK s.regs.rsp.toBitVec 16 := RdOK.of_wr hW
  have hin := slot_in5B x.A s.regs.rbp.toBitVec
  have hWs : WrOK (crSlotB x.A s.regs.rbp.toBitVec) 16 := hwA.within (by rw [hin.1]; lia)
  have hWs8 : WrOK (crSlotB x.A s.regs.rbp.toBitVec + 8#64) 8 :=
    hWs.within (by rw [X86WP.bv_add_sub_cancel_left]; decide)
  have hWG : WrOK (s.regs.r14.toBitVec + 532#64) 4 := by rw [h14s]; exact hwG
  have hRG : RdOK (s.regs.r14.toBitVec + 532#64) 4 := RdOK.of_wr hWG
  have hslot : s.regs.rbx.toBitVec + ((11400714819323198485#64 * s.regs.rbp.toBitVec) >>> 44 &&&
      18446744073709551600#64) = crSlotB x.A s.regs.rbp.toBitVec := by
    rw [hbxs]; exact slot_eq5cB x.A s.regs.rbp.toBitVec
  simp only [Mem1, CrCells]
  rw [e1, e0, ← h14s, split5B x.A aws s.regs.rbp.toBitVec hlen]
  unfold Rest5B
  revert hWs hWs8 hslot
  xatomF (crSlotB x.A s.regs.rbp.toBitVec) as Sl with hSl
  xatomF (crJB s.regs.rbp.toBitVec) as J with hJ
  intro hWs hWs8 hslot
  xrun hk
  rw [hslot]
  xatoms
  xstep 7
  xatoms
  xrun hk
  xatoms
  xend
  xunatom at hm
  have hm2 : m ⊨ Mem1 x R ra t ((aws.set (2 * crJB s.regs.rbp.toBitVec) s.regs.rbp.toBitVec).set
      (2 * crJB s.regs.rbp.toBitVec + 1) (4294967296#64 ||| BitVec.setWidth 64 x.gen)) f := by
    rw [← hSl, ← hJ] at hm
    simp only [Mem1, CrCells]
    rw [e1, e0, ← h14s, ← join5B x.A aws s.regs.rbp.toBitVec hlen s.regs.rbp.toBitVec
      (4294967296#64 ||| BitVec.setWidth 64 x.gen)]
    unfold Rest5B
    xsep hm
  have hput := put5fB haok s.regs.rbp.toBitVec hkey (4294967296#64 ||| BitVec.setWidth 64 x.gen)
    (ConLecheX86.Prove.F9.Lp.stamp_lo' x.gen) (ConLecheX86.Prove.F9.Lp.stamp_hi' x.gen)
  refine cr_ret1 (b := true) hlo8 ?_ ?_ ?_ ?_ hput hans ?_ hm2
  · xnormt; rw [← hxv1, e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · xn5F hdf
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · xn5F hbx1
    · xnormt; try rfl
    · xn5F h121
    · xn5F h131
    · xn5F h141
    · xn5F h151
  · refine ⟨?_, ?_, ?_, ?_⟩
    · xn5F hkept.1
    · xn5F hkept.2.1
    · xn5F hkept.2.2.1
    · xn5F hkept.2.2.2
  · xnormt; try rfl

end ConLecheX86.F2.Prove.F9.Cr
