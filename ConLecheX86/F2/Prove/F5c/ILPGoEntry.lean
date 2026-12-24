import ConLecheX86.F2.Prove.F5c.ILPGoCuts
import ConLecheX86.F2.Prove.F5c.LPModelT
import X86WP.Heap.Words
import ConLecheX86.M1.LinkBase
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5c.CalleesC
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F5c.ILPCode
import ConLecheX86.F2.Prove.F5c.LPModel
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Walk.LiftGoFacts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (StoreStep cStackSlack LimitCell)

namespace ConLecheX86.F2.Prove.F5c.ILPGo.Entry
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5c ConLecheX86.Prove.F5c.ILPGo

open_if_ns ConLecheX86.F2.Prove.F5c ConLecheX86.F2.Prove.F5c.ILPGo

/-! ## `rfl` restatements of other modules' definitions (no equation lemma of theirs is generated here) -/

theorem lpMem_eq {V : Tables2} (x : LPArgs V) (B S r : BitVec 64) (img : StoreImg2) (vi : V.Img) (gen : BitVec 32)
    (ws : List (BitVec 64)) :
    LPMem x B S r img vi gen ws = (StoreCells2 B S img ∗ V.cells S vi ∗ x.L.cells ∗ ((S + 56#64) ↦₆₄ x.lim) ∗
      (((S + 532#64) ↦₃₂ gen) ∗ ((S + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* ws)) ∗ StackCells x.lo r) := rfl

theorem wKey_def (ws : List (BitVec 64)) (j : Nat) : wKey ws j = ws.getD (2 * j) 0#64 := rfl
theorem wGen_def (ws : List (BitVec 64)) (j : Nat) : wGen ws j = (ws.getD (2 * j + 1) 0#64).setWidth 32 := rfl
theorem wRes_def (ws : List (BitVec 64)) (j : Nat) :
    wRes ws j = ((ws.getD (2 * j + 1) 0#64) >>> 32).setWidth 32 := rfl
theorem slotOf_def (key : BitVec 64) : slotOf key = (key * WHC).toNat / 2 ^ 48 := rfl
theorem WHC_def : WHC = 11400714819323198485#64 := rfl
theorem kslot14 (i : Nat) : kslot kILP i = 917504 + i := by
  show 14 * 65536 + i = 917504 + i; rfl
theorem aWords_def : aWords = 2097152 := rfl
theorem kSlots_def : kSlots = 65536 := rfl
theorem cStackSlack_def : cStackSlack = 331776 := rfl

/-! ## The slot of kind 14 at the text's address, as three cells -/

/-- The area words outside slot `j`. -/
def SlotRest (a : BitVec 64) (ws : List (BitVec 64)) (j : Nat) : SepProp :=
  (a ↦₆₄* ws.take (2 * j)) ∗ ((a + BitVec.ofNat 64 (16 * j) + 16#64) ↦₆₄* ws.drop (2 * j + 2))

theorem lo32_eq (v : BitVec 64) : v.setWidth 32 = v.extractLsb' 0 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

theorem hi32_eq (v : BitVec 64) : (v >>> 32).setWidth 32 = v.extractLsb' 32 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight]

theorem drop_getD {ws : List (BitVec 64)} {i : Nat} (hi : i < ws.length) :
    ws.drop i = ws.getD i 0#64 :: ws.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- **The slot `j` of the area at the address `A`** (`A = a + 16 j`): the key, the stamp, the result, the rest. -/
theorem slot_cells (a A : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (hA : A = a + BitVec.ofNat 64 (16 * j))
    (hj : 2 * j + 1 < ws.length) :
    (a ↦₆₄* ws) = ((A ↦₆₄ wKey ws j) ∗ (((A + 8#64) ↦₃₂ wGen ws j) ∗
      (((A + 12#64) ↦₃₂ wRes ws j) ∗ SlotRest a ws j))) := by
  subst hA
  rw [words_cell a ws (2 * j) (by lia), show 8 * (2 * j) = 16 * j by lia, drop_getD (by lia),
    pointsToWords64_cons,
    pointsTo64_halves (a + BitVec.ofNat 64 (16 * j) + 8#64), wKey_def, wGen_def, wRes_def, lo32_eq, hi32_eq]
  have e12 : a + BitVec.ofNat 64 (16 * j) + 8#64 + 4#64 = a + BitVec.ofNat 64 (16 * j) + 12#64 := by
    rw [BitVec.add_assoc]; rfl
  have e16 : a + BitVec.ofNat 64 (16 * j) + 8#64 + 8#64 = a + BitVec.ofNat 64 (16 * j) + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [e12, e16, show 2 * j + 1 + 1 = 2 * j + 2 by lia]
  show _ = _ ∗ (_ ∗ (_ ∗ ((a ↦₆₄* ws.take (2 * j)) ∗
    ((a + BitVec.ofNat 64 (16 * j) + 16#64) ↦₆₄* ws.drop (2 * j + 2)))))
  rw [sepConj_assoc, sepConj_left_comm (a ↦₆₄* ws.take (2 * j)), sepConj_left_comm (a ↦₆₄* ws.take (2 * j))]

/-- The text's slot address without kind 14's offset (`((key * HC) >> 44) & -16` and the area's base) is the
area's byte `16 * slotOf key`. -/
theorem slot_addr0 (wbase key : BitVec 64) :
    wbase + ((11400714819323198485#64 * key) >>> 44 &&& 18446744073709551600#64) =
      wbase + BitVec.ofNat 64 (16 * slotOf key) := by
  have hs := slotOf_lt key
  rw [kSlots_def] at hs
  have e1 : ((11400714819323198485#64 * key) >>> 44 &&& 18446744073709551600#64).toNat = 16 * slotOf key := by
    rw [LiftGo.and_m16_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, slotOf_def, WHC_def,
      BitVec.mul_comm, Nat.div_div_eq_div_mul]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]

/-- The text's slot address (`((key * HC) >> 44) & -16`, the area's base, kind 14's offset) is the area's byte
`16 * kslot 14 (slotOf key)`. -/
theorem slot_addr14 (wbase key : BitVec 64) (_hw : wbase.toNat + 8 * aWords ≤ 2 ^ 64) :
    wbase + ((11400714819323198485#64 * key) >>> 44 &&& 18446744073709551600#64) + 14680064#64 =
      wbase + BitVec.ofNat 64 (16 * kslot kILP (slotOf key)) := by
  have hs := slotOf_lt key
  rw [kSlots_def] at hs
  have e1 : ((11400714819323198485#64 * key) >>> 44 &&& 18446744073709551600#64).toNat = 16 * slotOf key := by
    rw [LiftGo.and_m16_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, slotOf_def, WHC_def,
      BitVec.mul_comm, Nat.div_div_eq_div_mul]
  rw [kslot14]
  apply BitVec.eq_of_toNat_eq
  have hw' := wbase.isLt
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, e1, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  lia

/-! ## Opening the seven words below the return cell -/

theorem exitS_pick {E : Int64 → MachineData → Prop} {a : Int64} {s : MachineData} {M : DataMem → Prop}
    (h : ∀ m0, M m0 → ExitS E a s (fun m => m = m0)) : ExitS E a s M := fun m hm => h m hm m rfl

theorem sat_ex {α : Type} {P : α → SepProp} {m : Mem 64} (h : m ⊨ ∃∗ a, P a) : ∃ a, m ⊨ P a := by
  obtain ⟨hh, ⟨a, ha⟩, hk⟩ := h; exact ⟨a, hh, ha, hk⟩

theorem split8 {a b : BitVec 64} {n k : Nat} (hab : a + 8#64 = b) (hnk : n = 8 + k) (hn : n ≤ 2 ^ 64) :
    memRegion a n = memRegion a 8 ∗ memRegion b k := by
  subst hnk; rw [memRegion_split a 8 k hn]; rw [show BitVec.ofNat 64 8 = 8#64 from rfl, hab]

theorem frame7_eq (t : MachineData) (a1 a2 a3 w3 w2 w1 w0 : BitVec 64) :
    Frame7 t a1 a2 a3 w3 w2 w1 w0 =
      (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ a1) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ a2) ∗
        ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ a3) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ w3) ∗
        ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ w2) ∗ ((t.regs.rsp.toBitVec - 48#64) ↦₆₄ w1) ∗
        ((t.regs.rsp.toBitVec - 56#64) ↦₆₄ w0)) := rfl

theorem lscells_ofArgs {V : Tables2} (x : LPArgs V) (t : MachineData) :
    LSCells x t (LS.ofArgs x) = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      V.cells t.regs.r14.toBitVec x.vi ∗ x.L.cells ∗ ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
      (((t.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ ((t.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗
        (x.wbase ↦₆₄* x.ws))) := rfl

/-- **The memory of the cut `miss`** from the entry's memory: the 56 bytes below the return cell opened as seven
words (their current contents). -/
theorem open_frame7 {V : Tables2} {x : LPArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {m : Mem 64}
    (h56 : x.lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat)
    (hm : m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (LPMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.img x.vi x.gen x.ws ∗ R)) :
    ∃ a1 a2 a3 w3 w2 w1 w0, m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Frame7 t a1 a2 a3 w3 w2 w1 w0 ∗
      StackCells x.lo (t.regs.rsp.toBitVec - 56#64) ∗ (LSCells x t (LS.ofArgs x) ∗ R) := by
  have hr := t.regs.rsp.toBitVec.isLt
  have e1 : t.regs.rsp.toBitVec - 56#64 + 8#64 = t.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 48#64 + 8#64 = t.regs.rsp.toBitVec - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : t.regs.rsp.toBitVec - 40#64 + 8#64 = t.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : t.regs.rsp.toBitVec - 32#64 + 8#64 = t.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : t.regs.rsp.toBitVec - 24#64 + 8#64 = t.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : t.regs.rsp.toBitVec - 16#64 + 8#64 = t.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [lpMem_eq, stackCells_below (n := 56) h56, split8 e1 (k := 48) rfl (by decide),
    split8 e2 (k := 40) rfl (by decide), split8 e3 (k := 32) rfl (by decide), split8 e4 (k := 24) rfl (by decide),
    split8 e5 (k := 16) rfl (by decide), split8 e6 (k := 8) rfl (by decide)] at hm
  simp only [memRegion_eight, sepConj_sepExists, sepExists_sepConj] at hm
  obtain ⟨a1, hm⟩ := sat_ex hm
  obtain ⟨a2, hm⟩ := sat_ex hm
  obtain ⟨a3, hm⟩ := sat_ex hm
  obtain ⟨w3, hm⟩ := sat_ex hm
  obtain ⟨w2, hm⟩ := sat_ex hm
  obtain ⟨w1, hm⟩ := sat_ex hm
  obtain ⟨w0, hm⟩ := sat_ex hm
  refine ⟨a1, a2, a3, w3, w2, w1, w0, ?_⟩
  rw [frame7_eq, lscells_ofArgs]
  xsep hm

theorem slotAddr_eq {V : Tables2} (x : LPArgs V) (t : MachineData) :
    slotAddr x t = x.wbase + BitVec.ofNat 64 (16 * slotOf t.regs.rdi.toBitVec) := rfl

/-! ## The probe against the model's table -/

theorem ofNat_hOf (t : MachineData) : BitVec.ofNat 64 (hOf t) = t.regs.rdi.toBitVec := by
  unfold hOf; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem ilpSlot_hOf (t : MachineData) : ilpSlot (hOf t) = slotOf t.regs.rdi.toBitVec := by
  show (BitVec.ofNat 64 (hOf t) * 11400714819323198485#64).toNat / 2 ^ 48 = _
  rw [ofNat_hOf, slotOf_def, WHC_def]

/-- The probe's miss over a bare state (no literal of the area's layout for the kernel to unfold). -/
theorem hit_none_of {s : ILPS} {h : Handle} (hn : ∀ r, s.tab (ilpSlot h) ≠ some (h, r)) : s.hit h = none := by
  unfold ILPS.hit
  split
  · rename_i k r he
    split
    · rename_i hk; subst hk; exact absurd he (hn r)
    · rfl
  · rfl

/-- The probe's hit over a bare state. -/
theorem hit_some_of {s : ILPS} {h r : Handle} (hs : s.tab (ilpSlot h) = some (h, r)) : s.hit h = some r := by
  unfold ILPS.hit; rw [hs]; exact if_pos rfl

theorem tab_ofArgs {V : Tables2} (x : LPArgs V) : (LS.ms x (LS.ofArgs x)).tab = lpTabOf x.gen x.ws := rfl

/-- The probe's miss in the model: the slot's key is not the visited handle, or its stamp is not the generation. -/
theorem hitM_none' {V : Tables2} {x : LPArgs V} {t : MachineData} {j : Nat}
    (hjd : kslot kILP (slotOf t.regs.rdi.toBitVec) = j)
    (hm : wKey x.ws j ≠ t.regs.rdi.toBitVec ∨ wGen x.ws j ≠ x.gen) : hitM x t = none := by
  apply hit_none_of
  intro r
  rw [tab_ofArgs, ilpSlot_hOf]
  exact lpTabOf_ne (gen := x.gen) (ws := x.ws) (j := slotOf t.regs.rdi.toBitVec) (h := hOf t)
    t.regs.rdi.toBitVec.isLt (by rw [ofNat_hOf, hjd]; exact hm) r

/-- The probe's hit in the model: the slot's result. -/
theorem hitM_some {V : Tables2} {x : LPArgs V} {t : MachineData} {j : Nat}
    (hjd : kslot kILP (slotOf t.regs.rdi.toBitVec) = j)
    (hk : wKey x.ws j = t.regs.rdi.toBitVec) (hg : wGen x.ws j = x.gen) :
    (LS.ms x (LS.ofArgs x)).hit (hOf t) = some (wRes x.ws j).toNat := by
  have hs := lpTabOf_some (gen := x.gen) (ws := x.ws) (j := slotOf t.regs.rdi.toBitVec) (h := hOf t)
    (slotOf_lt _) (by rw [ofNat_hOf, hjd]; exact hk) t.regs.rdi.toBitVec.isLt (by rw [hjd]; exact hg)
  rw [hjd] at hs
  apply hit_some_of
  rw [tab_ofArgs, ilpSlot_hOf]
  exact hs

theorem ult_eq {a b : BitVec 64} {v : Bool} (h : a.ult b = v) : decide (a.toNat < b.toNat) = v := h

theorem toNat_setWidth32 (r : BitVec 32) : (BitVec.setWidth 64 r).toNat = r.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le r.isLt (by decide))

open Lean Elab Tactic Meta in
/-- `xcut j` without its `dsimp only` (goals: the cut's pre, memory and measure, with `m`, `hm`). -/
elab "xcutK " j:term : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some C := X86WP.Loop.Tac.tableOf? t | throwError "xcutK: the goal names no cut table"
  let Cs ← Term.exprToSyntax C
  let m := mkIdent `m; let hm := mkIdent `hm
  evalTactic (← `(tactic|
    refine X86WP.Loop.exit_cut (C := $Cs) $j rfl (fun $m $hm => ⟨?pre, ?mem, ?meas⟩)))
  let gs ← getGoals
  let mut out := #[]
  for g' in gs do
    out := out.push (← g'.withContext (X86WP.Loop.Tac.reduceGoal C g'))
  setGoals out.toList

/-! ## The stack below the entry's stack pointer -/

theorem stack_acc [XHost] {lo r : BitVec 64} (hsa : StackArea lo r) (h56 : lo.toNat + 56 ≤ r.toNat) (k : Nat)
    (hk : k ≤ 56) : WrOK (r - BitVec.ofNat 64 k) 8 ∧ RdOK (r - BitVec.ofNat 64 k) 8 := by
  have hS := StackArea.guard hsa (slack := 56) h56
  have e : r - BitVec.ofNat 64 56 + BitVec.ofNat 64 (56 - k) = r - BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    have := r.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  have h1 := hS.2.sub (56 - k) 8 (by lia)
  have h2 := hS.1.sub (56 - k) 8 (by lia)
  rw [e] at h1 h2
  exact ⟨h1, h2⟩

/-! ## The memory after the pushes, in the arm regions' form (`MemA`) -/

def StoreRest (S : BitVec 64) (img : StoreImg2) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗
    HotCellsLam2 S img.tlam ∗
    HotCellsPi2 S img.tpi

/-- The ghost state's cells besides the arena. -/
def LSRest {V : Tables2} (x : LPArgs V) (S : BitVec 64) (ls : LS V) : SepProp :=
  StoreRest S ls.img ∗ V.cells S ls.vi ∗ x.L.cells ∗ LimitCell S x.lim ∗ WalkCells S x.gen x.wbase ls.ws

/-- The memory at an arm's cut with the stack pointer `r` (= the entry's `- 56`), the arena base `B`, the state
block `S`. -/
def MemA {V : Tables2} (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (r B S : BitVec 64) (ls : LS V)
    (w0 w1 w2 w3 : BitVec 64) : SepProp :=
  ((r + 56#64) ↦₆₄ ra.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ ((r + 40#64) ↦₆₄ slotAddr x t) ∗
    ((r + 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 24#64) ↦₆₄ w3) ∗ ((r + 16#64) ↦₆₄ w2) ∗ ((r + 8#64) ↦₆₄ w1) ∗
    (r ↦₆₄ w0) ∗ StackCells x.lo r ∗ (X86WP.Heap.pointsToWords32 B ls.img.us) ∗ LSRest x S ls ∗ R

theorem mem7_eq {V : Tables2} (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V)
    (w0 w1 w2 w3 : BitVec 64) :
    Mem7 x R ra t ls w0 w1 w2 w3 = (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t) ∗
        ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ w3) ∗
        ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ w2) ∗ ((t.regs.rsp.toBitVec - 48#64) ↦₆₄ w1) ∗
        ((t.regs.rsp.toBitVec - 56#64) ↦₆₄ w0)) ∗ StackCells x.lo (t.regs.rsp.toBitVec - 56#64) ∗
      (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec ls.img.us) ∗ StoreRest t.regs.r14.toBitVec ls.img) ∗
        V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗ LimitCell t.regs.r14.toBitVec x.lim ∗
        WalkCells t.regs.r14.toBitVec x.gen x.wbase ls.ws) ∗ R := rfl

/-- The frame's addresses from the arm's stack pointer. -/
theorem fr_addr {r t : BitVec 64} (h : r = t - BitVec.ofNat 64 56) :
    t = r + 56#64 ∧ t - 8#64 = r + 48#64 ∧ t - 16#64 = r + 40#64 ∧ t - 24#64 = r + 32#64 ∧
      t - 32#64 = r + 24#64 ∧ t - 40#64 = r + 16#64 ∧ t - 48#64 = r + 8#64 ∧ t - 56#64 = r := by
  subst h; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem mem7_memA {V : Tables2} {x : LPArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {ls : LS V}
    {w0 w1 w2 w3 r B S : BitVec 64} (hr : r = t.regs.rsp.toBitVec - BitVec.ofNat 64 56)
    (hB : B = t.regs.r15.toBitVec) (hS : S = t.regs.r14.toBitVec) :
    Mem7 x R ra t ls w0 w1 w2 w3 ⊢ MemA x R ra t r B S ls w0 w1 w2 w3 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := fr_addr hr
  rw [mem7_eq, e1, e2, e3, e4, e5, e6, e7, e0, ← hB, ← hS]
  show _ ⊢ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ (_ ∗ _ ∗ _ ∗ _ ∗ _) ∗ R
  xent

theorem memA_mem7 {V : Tables2} {x : LPArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {ls : LS V}
    {w0 w1 w2 w3 r B S : BitVec 64} (hr : r = t.regs.rsp.toBitVec - BitVec.ofNat 64 56)
    (hB : B = t.regs.r15.toBitVec) (hS : S = t.regs.r14.toBitVec) :
    MemA x R ra t r B S ls w0 w1 w2 w3 ⊢ Mem7 x R ra t ls w0 w1 w2 w3 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := fr_addr hr
  rw [mem7_eq, e1, e2, e3, e4, e5, e6, e7, e0, ← hB, ← hS]
  show _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ (_ ∗ _ ∗ _ ∗ _ ∗ _) ∗ R ⊢ _
  xent

theorem ofArgs_img {V : Tables2} (x : LPArgs V) : (LS.ofArgs x).img = x.img := rfl

theorem wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) :
    wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

theorem memA_rd {V : Tables2} {x : LPArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {ls : LS V}
    {w0 w1 w2 w3 r B S : BitVec 64} (j : Nat) (w : Width) (hj : j < ls.img.us.length) (hw : w.bytes ≤ 4)
    {addr : BitVec 64} (haddr : addr = B + BitVec.ofNat 64 (4 * j)) {v : w.type}
    (hv : (ls.img.us.getD j 0#32).setWidth w.bits = v) :
    MemRd (SepProp.Satisfies (MemA x R ra t r B S ls w0 w1 w2 w3)) addr w v := by
  subst haddr hv
  refine MemRd.of_pts32_low (F := ((r + 56#64) ↦₆₄ ra.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.rdi.toBitVec) ∗
    ((r + 40#64) ↦₆₄ slotAddr x t) ∗ ((r + 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 24#64) ↦₆₄ w3) ∗
    ((r + 16#64) ↦₆₄ w2) ∗ ((r + 8#64) ↦₆₄ w1) ∗ (r ↦₆₄ w0) ∗ StackCells x.lo r ∗
    ((X86WP.Heap.pointsToWords32 B (ls.img.us.take j)) ∗
      (X86WP.Heap.pointsToWords32 (B + BitVec.ofNat 64 (4 * j) + 4#64) (ls.img.us.drop (j + 1)))) ∗
    LSRest x S ls ∗ R) ?_ hw
  unfold MemA
  rw [WordList.words32_cell B _ j hj]
  xent

theorem ix_addr0 (a idx : BitVec 64) (n : Nat) (hi : idx.toNat = n) :
    a + idx * 4#64 = a + BitVec.ofNat 64 (4 * n) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hi]
  lia

theorem pushed_def {V : Tables2} (x : LPArgs V) (t : MachineData) (w0 w1 w2 w3 : BitVec 64) :
    Pushed x t w0 w1 w2 w3 = Frame7 t t.regs.rdi.toBitVec (slotAddr x t) t.regs.r13.toBitVec w3 w2 w1 w0 := rfl

theorem mem7_def {V : Tables2} (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V)
    (w0 w1 w2 w3 : BitVec 64) :
    Mem7 x R ra t ls w0 w1 w2 w3 = (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed x t w0 w1 w2 w3 ∗
      StackCells x.lo (t.regs.rsp.toBitVec - 56#64) ∗ (LSCells x t ls ∗ R) := rfl

/-- **The memory after the pushes** (the stepped form: `rdx`, `rcx`, `r13` pushed, `rsp` lowered by 56) in the
arm regions' form `MemA`. -/
theorem pushed_memA {V : Tables2} {x : LPArgs V} {R : SepProp} {ra : Int64} {t : MachineData}
    {r vd vc v13 w0 w1 w2 w3 B S : BitVec 64} (hd : vd = t.regs.rdi.toBitVec) (hc : vc = slotAddr x t)
    (h13 : v13 = t.regs.r13.toBitVec) (hr : r = t.regs.rsp.toBitVec) (hB : B = t.regs.r15.toBitVec)
    (hS : S = t.regs.r14.toBitVec) :
    ((r - 24#64) ↦₆₄ v13 ∗ (r - 16#64) ↦₆₄ vc ∗ (r - 8#64) ↦₆₄ vd ∗ r ↦₆₄ ra.toBitVec ∗
      ((r - 32#64) ↦₆₄ w3 ∗ (r - 40#64) ↦₆₄ w2 ∗ (r - 48#64) ↦₆₄ w1 ∗ (r - 56#64) ↦₆₄ w0) ∗
        StackCells x.lo (r - 56#64) ∗
          (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
            x.L.cells ∗ (t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim ∗ (t.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen ∗
              (t.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase ∗ x.wbase ↦₆₄* x.ws) ∗ R) ⊢
      MemA x R ra t (r - 56#64) B S (LS.ofArgs x) w0 w1 w2 w3 := by
  refine entails_trans ?_ (mem7_memA (by rw [hr]) hB hS)
  subst hd hc h13 hr
  rw [mem7_def, pushed_def, frame7_eq, lscells_ofArgs]
  xent

/-- The tag byte of unit `j`. -/
theorem tag8_unit (us : List (BitVec 32)) (j : Nat) :
    (BitVec.setWidth 8 (us.getD j 0#32)).toNat = ConLecheX86.Prove.Store.fld (hdrAt us j) 0 8 := by
  rw [show (0#32 : BitVec 32) = 0 from rfl]
  have := (us.getD j 0).isLt
  simp only [ConLecheX86.Prove.Store.fld, hdrAt, BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one]
  lia

/-- What the dispatch needs of a node: its children lie below it. -/
def KidsLt (h : Nat) : NodeE → Prop
  | .app f a => f < h ∧ a < h
  | .lam ty b => ty < h ∧ b < h
  | .forallE ty b => ty < h ∧ b < h
  | .letE ty v b => ty < h ∧ v < h ∧ b < h
  | .fvar _ ty => ty < h
  | .proj _ _ e => e < h
  | _ => True

theorem view_kids {st : Store} {h : Handle} {E : ConLeche.Expr} (hd : st.decodeE h = some E) :
    ∃ v, st.viewE? h = some v ∧ KidsLt h v := by
  cases E with
  | bvar i => exact ⟨_, ConLecheX86.Link.decodeE_bvar_inv hd, trivial⟩
  | fvar idx ety =>
    obtain ⟨_, ty, -, hv, hl, -⟩ := ConLecheX86.Link.decodeE_fvar_inv hd; exact ⟨_, hv, hl⟩
  | sort u => obtain ⟨uh, hv, -⟩ := ConLecheX86.Link.decodeE_sort_inv hd; exact ⟨_, hv, trivial⟩
  | const n us => obtain ⟨nh, ush, hv, -⟩ := ConLecheX86.Link.decodeE_const_inv hd; exact ⟨_, hv, trivial⟩
  | app ef ea =>
    obtain ⟨f, a, hv, hf, ha, -⟩ := ConLecheX86.Link.decodeE_app_inv hd; exact ⟨_, hv, hf, ha⟩
  | lam et eb =>
    obtain ⟨ty, b, hv, h1, h2, -⟩ := ConLecheX86.Link.decodeE_lam_inv hd; exact ⟨_, hv, h1, h2⟩
  | forallE et eb =>
    obtain ⟨ty, b, hv, h1, h2, -⟩ := ConLecheX86.Link.decodeE_forallE_inv hd; exact ⟨_, hv, h1, h2⟩
  | letE et ev eb =>
    obtain ⟨ty, v, b, hv, h1, h2, h3, -⟩ := ConLecheX86.Link.decodeE_letE_inv hd; exact ⟨_, hv, h1, h2, h3⟩
  | lit l =>
    cases l with
    | natVal n => exact ⟨_, ConLecheX86.Link.decodeE_natLit_inv hd, trivial⟩
    | strVal z => obtain ⟨sh, hv, -⟩ := ConLecheX86.Link.decodeE_strLit_inv hd; exact ⟨_, hv, trivial⟩
    | byteArrayVal z => obtain ⟨sh, hv, -⟩ := ConLecheX86.Link.decodeE_byteLit_inv hd; exact ⟨_, hv, trivial⟩
  | proj n i e =>
    obtain ⟨nh, eh, hv, -, h2, -⟩ := ConLecheX86.Link.decodeE_proj_inv hd; exact ⟨_, hv, h2⟩

theorem idx_rdi {s t : MachineData} (hrdi : s.regs.rdi = t.regs.rdi) (h32 : t.regs.rdi.toBitVec.toNat < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = t.regs.rdi.toBitVec.toNat := by
  rw [hrdi, BitVec.toNat_setWidth, BitVec.toNat_setWidth]; lia

theorem memA_rd_r13 {V : Tables2} {x : LPArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {ls : LS V}
    {w0 w1 w2 w3 r B S addr : BitVec 64} (haddr : addr = r + 32#64) :
    MemRd (SepProp.Satisfies (MemA x R ra t r B S ls w0 w1 w2 w3)) addr .W64 t.regs.r13.toBitVec := by
  rw [haddr]
  refine MemRd.of_pts64 (F := ((r + 56#64) ↦₆₄ ra.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.rdi.toBitVec) ∗
    ((r + 40#64) ↦₆₄ slotAddr x t) ∗ ((r + 24#64) ↦₆₄ w3) ∗ ((r + 16#64) ↦₆₄ w2) ∗ ((r + 8#64) ↦₆₄ w1) ∗
    (r ↦₆₄ w0) ∗ StackCells x.lo r ∗ (X86WP.Heap.pointsToWords32 B ls.img.us) ∗ LSRest x S ls ∗ R) ?_
  unfold MemA; xent

theorem memA_rd_ret {V : Tables2} {x : LPArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {ls : LS V}
    {w0 w1 w2 w3 r B S addr : BitVec 64} (haddr : addr = r + 56#64) :
    MemRd (SepProp.Satisfies (MemA x R ra t r B S ls w0 w1 w2 w3)) addr .W64 ra.toBitVec := by
  rw [haddr]
  refine MemRd.of_pts64 (F := ((r + 48#64) ↦₆₄ t.regs.rdi.toBitVec) ∗
    ((r + 40#64) ↦₆₄ slotAddr x t) ∗ ((r + 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 24#64) ↦₆₄ w3) ∗
    ((r + 16#64) ↦₆₄ w2) ∗ ((r + 8#64) ↦₆₄ w1) ∗
    (r ↦₆₄ w0) ∗ StackCells x.lo r ∗ (X86WP.Heap.pointsToWords32 B ls.img.us) ∗ LSRest x S ls ∗ R) ?_
  unfold MemA; xent

/-- The seven frame words are owned regions of 8 bytes. -/
theorem frame7_region (r a1 a2 a3 w3 w2 w1 w0 : BitVec 64) :
    (((r - 8#64) ↦₆₄ a1) ∗ ((r - 16#64) ↦₆₄ a2) ∗ ((r - 24#64) ↦₆₄ a3) ∗ ((r - 32#64) ↦₆₄ w3) ∗
      ((r - 40#64) ↦₆₄ w2) ∗ ((r - 48#64) ↦₆₄ w1) ∗ ((r - 56#64) ↦₆₄ w0)) ⊢
    (memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 32#64) 8 ∗
      memRegion (r - 40#64) 8 ∗ memRegion (r - 48#64) 8 ∗ memRegion (r - 56#64) 8) :=
  sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (pointsTo64_memRegion _ _))))))

/-- **The memory at the leaf return**: the frame given back to the stack area, the entry's memory. -/
theorem memA_ret {V : Tables2} {x : LPArgs V} {R : SepProp} {ra : Int64} {t : MachineData}
    {w0 w1 w2 w3 r B S : BitVec 64} (hr : r = t.regs.rsp.toBitVec - BitVec.ofNat 64 56)
    (hB : B = t.regs.r15.toBitVec) (hS : S = t.regs.r14.toBitVec)
    (h56 : x.lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat) :
    MemA x R ra t r B S (LS.ofArgs x) w0 w1 w2 w3 ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (LPMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.img x.vi x.gen x.ws ∗ R) := by
  refine entails_trans (memA_mem7 hr hB hS) ?_
  rw [mem7_def, pushed_def, frame7_eq]
  refine entails_trans (sepConj_mono_right (sepConj_mono_left (frame7_region _ _ _ _ _ _ _ _))) ?_
  have e1 : t.regs.rsp.toBitVec - 56#64 + 8#64 = t.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 48#64 + 8#64 = t.regs.rsp.toBitVec - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : t.regs.rsp.toBitVec - 40#64 + 8#64 = t.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : t.regs.rsp.toBitVec - 32#64 + 8#64 = t.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : t.regs.rsp.toBitVec - 24#64 + 8#64 = t.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : t.regs.rsp.toBitVec - 16#64 + 8#64 = t.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [lpMem_eq, stackCells_below (n := 56) h56, split8 e1 (k := 48) rfl (by decide),
    split8 e2 (k := 40) rfl (by decide), split8 e3 (k := 32) rfl (by decide), split8 e4 (k := 24) rfl (by decide),
    split8 e5 (k := 16) rfl (by decide), split8 e6 (k := 8) rfl (by decide), lscells_ofArgs]
  xent

theorem tag_of_eq {c : BitVec 8} {n : Nat} (_hn : n < 256) (h : BitVec.setWidth 32 c = BitVec.ofNat 32 n) :
    c.toNat = n := by
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow] at h1
  have := c.isLt
  lia

theorem tag_of_ne {c : BitVec 8} {n : Nat} (hn : n < 256)
    (h : (BitVec.setWidth 32 c == BitVec.ofNat 32 n) = false) : c.toNat ≠ n := by
  intro hc
  have e : BitVec.setWidth 32 c = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow]
    have := c.isLt
    lia
  simp [e] at h

/-! ## The miss region's frame: opened after the guard, the pushes in the arm regions' form -/

/-- A `wpS` over a memory whose models all satisfy one of a family of assertions (the frame words opened). -/
theorem wpS_open7 [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M : SepProp} {F : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → SepProp}
    (he : ∀ m : Mem 64, m ⊨ M → ∃ a1 a2 a3 w3 w2 w1 w0, m ⊨ F a1 a2 a3 w3 w2 w1 w0)
    (h : ∀ a1 a2 a3 w3 w2 w1 w0, wpS p Q E s (SepProp.Satisfies (F a1 a2 a3 w3 w2 w1 w0))) :
    wpS p Q E s (SepProp.Satisfies M) :=
  fun m hm => let ⟨a1, a2, a3, w3, w2, w1, w0, hm'⟩ := he m hm; h a1 a2 a3 w3 w2 w1 w0 m hm'

/-- **The memory after the pushes** with the state block at `S` (the memory rewritten to the stepped state's
`r14` for the guard's load of the limit word), in the arm regions' form `MemA`. -/
theorem pushed_memA' {V : Tables2} {x : LPArgs V} {R : SepProp} {ra : Int64} {t : MachineData}
    {r vd vc v13 w0 w1 w2 w3 B S : BitVec 64} (hd : vd = t.regs.rdi.toBitVec) (hc : vc = slotAddr x t)
    (h13 : v13 = t.regs.r13.toBitVec) (hr : r = t.regs.rsp.toBitVec) (hB : B = t.regs.r15.toBitVec)
    (hS : S = t.regs.r14.toBitVec) :
    ((r - 24#64) ↦₆₄ v13 ∗ (r - 16#64) ↦₆₄ vc ∗ (r - 8#64) ↦₆₄ vd ∗ r ↦₆₄ ra.toBitVec ∗
      ((r - 32#64) ↦₆₄ w3 ∗ (r - 40#64) ↦₆₄ w2 ∗ (r - 48#64) ↦₆₄ w1 ∗ (r - 56#64) ↦₆₄ w0) ∗
        StackCells x.lo (r - 56#64) ∗
          (StoreCells2 t.regs.r15.toBitVec S x.img ∗ V.cells S x.vi ∗
            x.L.cells ∗ (S + 56#64) ↦₆₄ x.lim ∗ (S + 532#64) ↦₃₂ x.gen ∗
              (S + 928#64) ↦₆₄ x.wbase ∗ x.wbase ↦₆₄* x.ws) ∗ R) ⊢
      MemA x R ra t (r - 56#64) B S (LS.ofArgs x) w0 w1 w2 w3 := by
  subst hS
  exact pushed_memA hd hc h13 hr hB rfl

/-- The memory at the app arm's cut from the pushed frame: the four words below the three pushed ones given back
to the stack area. -/
theorem memA_mem3 {V : Tables2} {x : LPArgs V} {R : SepProp} {ra : Int64} {t : MachineData}
    {w0 w1 w2 w3 r B S : BitVec 64} (hr : r = t.regs.rsp.toBitVec - BitVec.ofNat 64 56)
    (hB : B = t.regs.r15.toBitVec) (hS : S = t.regs.r14.toBitVec)
    (h56 : x.lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat) :
    MemA x R ra t r B S (LS.ofArgs x) w0 w1 w2 w3 ⊢ Mem3 x R ra t (LS.ofArgs x) :=
  entails_trans (memA_mem7 hr hB hS) (mem7_mem3 h56)

end ConLecheX86.F2.Prove.F5c.ILPGo.Entry

namespace ConLecheX86.F2.Prove.F5c.ILPGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5c ConLecheX86.Prove.F5c.ILPGo

open ConLecheX86.F2.Prove.F5c.ILPGo.Entry
open_if_ns ConLecheX86.F2.Prove.F5c

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_entry {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5c.ILPCode.code k) (H : Hyps V dm N) (x : LPArgs V)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hF⟩ := hpre
  subst hst
  obtain ⟨hdf, ⟨⟨hpre, hmemo, hrbx, hrbp, hr12, hrdi, hdec, hlp, hfit⟩, hN⟩, ⟨hacc, hvacc, hlacc, hwA, hsa⟩, hal⟩ :=
    id hF
  obtain ⟨hok, hvok, hLok, hlen, hwb, hsl⟩ := id hpre
  have hS : WrOK s.regs.r14.toBitVec 4096 := hacc.1
  have hret : RdOK s.regs.rsp.toBitVec 8 := by
    have := (StackArea.guard hsa (slack := 0) (by have := hsa.1; lia)).1
    rwa [BitVec.sub_zero] at this
  have hi := slotOf_lt s.regs.rdi.toBitVec
  rw [kSlots_def] at hi
  have hj : 2 * kslot kILP (slotOf s.regs.rdi.toBitVec) + 1 < x.ws.length := by
    rw [hlen, aWords_def, kslot14]; lia
  have hA := slot_addr14 x.wbase s.regs.rdi.toBitVec hwb
  have hrA : WrOK (x.wbase + ((11400714819323198485#64 * s.regs.rdi.toBitVec) >>> 44 &&&
      18446744073709551600#64) + 14680064#64) 16 := by
    rw [hA]; refine hwA.sub _ _ ?_; rw [aWords_def, kslot14]; lia
  rw [goCb_pre, lpMem_eq]
  have hrA' := RdOK.of_wr hrA
  xrun hk
  have hAs : x.wbase + ((11400714819323198485#64 * s.regs.rdi.toBitVec) >>> 44 &&&
    18446744073709551600#64) = slotAddr x s := by
    rw [slotAddr_eq]; exact slot_addr0 x.wbase s.regs.rdi.toBitVec
  obtain ⟨A0, hA0e⟩ : ∃ A0, x.wbase + ((11400714819323198485#64 * s.regs.rdi.toBitVec) >>> 44 &&&
    18446744073709551600#64) + 14680064#64 = A0 := ⟨_, rfl⟩
  have hX : x.wbase + ((11400714819323198485#64 * s.regs.rdi.toBitVec) >>> 44 &&&
    18446744073709551600#64) = A0 - 14680064#64 := by
    rw [← hA0e, BitVec.add_sub_cancel]
  rw [hA0e] at hrA hrA' hA
  rw [hX] at hAs ⊢
  clear hA0e hX
  rw [slot_cells x.wbase A0 x.ws _ hA hj]
  generalize hjd : kslot kILP (slotOf s.regs.rdi.toBitVec) = j at hA hj ⊢
  xrun hk
  ·
    have hb : (wKey x.ws j == s.regs.rdi.toBitVec) = false := by assumption
    have hmiss : hitM x s = none := hitM_none' hjd (Or.inl (beq_eq_false_iff_ne.mp hb))
    refine exitS_pick (fun m0 hm0 => ?_)
    rw [← slot_cells x.wbase A0 x.ws _ hA hj] at hm0
    xcutK .miss
    · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, hF⟩, ?_, ?_, ?_, hmiss⟩
      all_goals (try xnormt)
      all_goals first | exact hAs | exact hdf | rfl
    · subst hm; rw [lpMem_eq]; exact hm0
    · decide
  ·
    have hb : (wGen x.ws j == x.gen) = false := by assumption
    have hmiss : hitM x s = none := hitM_none' hjd (Or.inr (beq_eq_false_iff_ne.mp hb))
    refine exitS_pick (fun m0 hm0 => ?_)
    rw [← slot_cells x.wbase A0 x.ws _ hA hj] at hm0
    xcutK .miss
    · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, hF⟩, ?_, ?_, ?_, hmiss⟩
      all_goals (try xnormt)
      all_goals first | exact hAs | exact hdf | rfl
    · subst hm; rw [lpMem_eq]; exact hm0
    · decide
  ·
    have hkey : wKey x.ws j = s.regs.rdi.toBitVec := by assumption
    have hgen : wGen x.ws j = x.gen := by assumption
    have hhit := hitM_some (x := x) hjd hkey hgen
    xend
    refine go_ret x.st x.img x.vi x.ws rfl hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
      ⟨?_, hok, hvok, hvacc, StoreStep.refl _ _, hlen, hsl, hmemo, LiveFrom.refl _ _ _⟩ ?_
    · rw [toNat_setWidth32]; exact go_hit hhit
    · rw [lpMem_eq, slot_cells x.wbase A0 x.ws _ hA hj]; exact hm

set_option maxHeartbeats 8000000 in
theorem r_miss {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5c.ILPCode.code k) (H : Hyps V dm N) (x : LPArgs V)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) .miss := by
  xenter hk
  obtain ⟨hF, hrdi, hrcx, hr13, hmiss⟩ := hpre
  obtain ⟨hsp0, hrbx, hrbp, hr12, h14, h15, hdf, hkept, hfa⟩ := hF
  obtain ⟨hdf0, ⟨⟨hpx, htab, -, -, -, hrdi32, hdec, hlp, hfit⟩, hN⟩, ⟨hacc, hvacc, hlacc, hwA, hsa⟩, hal⟩ := id hfa
  have hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := congrArg UInt64.toBitVec hsp0
  have hS14 : s.regs.r14.toBitVec = t.regs.r14.toBitVec := congrArg UInt64.toBitVec h14
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [hS14]; exact hacc.1
  by_cases hlim : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat
  case neg =>
    rw [lpMem_eq, ← hS14, ← hsp]
    xrun hk
    · xend
      rw [← sepConj_assoc] at hm
      exact go_exh GiveUp.exhausted h14 h15 hdf hkept (any_frame hm)
    · have hg := ult_eq (by assumption : s.regs.rsp.toBitVec.ult x.lim = false)
      simp only [decide_eq_false_iff_not, Nat.not_lt] at hg
      exact absurd (hsp ▸ hg) hlim
  case pos =>
  have h56 : x.lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat := by
    have := hfit.1; rw [cStackSlack_def] at this; lia
  refine wpS_open7 (fun m hm => open_frame7 (ra := ra) (R := R) h56 hm) (fun a1 a2 a3 w3 w2 w1 w0 => ?_)
  have k8 := stack_acc hsa h56 8 (by lia)
  have k16 := stack_acc hsa h56 16 (by lia)
  have k24 := stack_acc hsa h56 24 (by lia)
  have k0 := stack_acc hsa h56 0 (by lia)
  rw [BitVec.sub_zero, ← hsp] at k0
  rw [← hsp] at k8 k16 k24
  obtain ⟨k8w, k8r⟩ := k8
  obtain ⟨k16w, k16r⟩ := k16
  obtain ⟨k24w, k24r⟩ := k24
  obtain ⟨k0w, k0r⟩ := k0
  obtain ⟨E, hE⟩ := hdec
  obtain ⟨v, hv, hkids⟩ := view_kids hE
  obtain ⟨⟨res, hhdr⟩, -, hspan, hh32⟩ := ConLecheX86.F2.Prove.Walk.LiftGo.node_words hpx.1 hv
  have hwp := Node.units_pos (.e v)
  have hspan' : hOf t + (Node.e v).units ≤ x.img.us.length := hspan
  have htag : (BitVec.setWidth 8 (x.img.us.getD (hOf t) 0#32)).toNat = tagOf (.e v) := by
    rw [tag8_unit]; exact hhdr.tag
  have r0 := memA_rd (x := x) (R := R) (ra := ra) (t := t) (ls := LS.ofArgs x) (w0 := w0) (w1 := w1) (w2 := w2)
    (w3 := w3) (r := s.regs.rsp.toBitVec - 56#64) (B := s.regs.r15.toBitVec) (S := s.regs.r14.toBitVec) (hOf t)
    .W8 (by rw [ofArgs_img]; lia) (by decide)
    (addr := s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) * 4#64)
    (by rw [ix_addr0 _ _ _ (idx_rdi hrdi hrdi32)]) (v := (x.img.us.getD (hOf t) 0#32).setWidth 8) rfl
  have a0 : RdOK (s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) * 4#64) 1 := by
    rw [ix_addr0 _ _ _ (idx_rdi hrdi hrdi32), h15]
    exact hacc.2.1.sub (4 * hOf t) 1 (by lia)
  have hL : RdOK (s.regs.r14.toBitVec + 56#64) 8 := by
    rw [hS14]; exact (RdOK.of_wr hacc.1).sub 56 8 (by lia)
  rw [frame7_eq, lscells_ofArgs, ← hS14, ← hsp]
  xrun hk
  ·
    have hg := ult_eq (by assumption : s.regs.rsp.toBitVec.ult x.lim = true)
    simp only [decide_eq_true_eq] at hg
    exact absurd hlim (by rw [← hsp]; lia)
  refine wpS_ent (pushed_memA' (congrArg UInt64.toBitVec hrdi) hrcx (congrArg UInt64.toBitVec hr13) hsp
    (congrArg UInt64.toBitVec h15) hS14) ?_
  have hr56 : s.regs.rsp.toBitVec - 56#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 56 := by rw [hsp]
  have hB := congrArg UInt64.toBitVec h15
  obtain ⟨k1, k2, k3, k4⟩ := hkept
  obtain ⟨hok, hvok, hLok, hlen, hwb, hsl⟩ := id hpx
  have rA := memA_rd_r13 (x := x) (R := R) (ra := ra) (t := t) (ls := LS.ofArgs x) (w0 := w0) (w1 := w1)
    (w2 := w2) (w3 := w3) (B := s.regs.r15.toBitVec) (S := s.regs.r14.toBitVec)
    (addr := s.regs.rsp.toBitVec - 24#64) (r := s.regs.rsp.toBitVec - 56#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have rR := memA_rd_ret (x := x) (R := R) (ra := ra) (t := t) (ls := LS.ofArgs x) (w0 := w0) (w1 := w1)
    (w2 := w2) (w3 := w3) (B := s.regs.r15.toBitVec) (S := s.regs.r14.toBitVec)
    (addr := s.regs.rsp.toBitVec) (r := s.regs.rsp.toBitVec - 56#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  xrun hk
  ·
    rename_i hz
    have ht : tagOf (.e v) = 5 := by
      first
        | exact htag.symm.trans (tag_of_eq (by decide) hz)
        | exact htag.symm.trans (tag_of_eq' (by decide) hz)
        | exact htag.symm.trans (tag_of_eq (by decide) (of_not_not hz))
    obtain ⟨f, a, rfl⟩ : ∃ f a, v = .app f a := by
      cases v <;> first | exact ⟨_, _, rfl⟩ | exact absurd ht (by simp [tagOf])
    xcutK (.app f a)
    · refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, hfa, hlim⟩, ?_, hmiss⟩, ?view⟩
      case view => exact ⟨hv, hkids.1, hkids.2⟩
      all_goals (try xnormt)
      all_goals first | assumption | (rw [hsp]) | (apply BitVec.eq_of_toNat_eq; exact idx_rdi hrdi hrdi32)
    · exact SepProp.Satisfies.mono (memA_mem3 hr56 hB hS14 h56) hm
    · decide
  ·
    rename_i hz
    have ht : tagOf (.e v) = 4 := htag.symm.trans (tag_of_eq (by decide) hz)
    obtain ⟨n, vs, rfl⟩ : ∃ n vs, v = .const n vs := by
      cases v <;> first | exact ⟨_, _, rfl⟩ | exact absurd ht (by simp [tagOf])
    xcutK (.const n vs w0 w1 w2 w3)
    · refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, hfa, hlim⟩, ?_, hmiss⟩, ?view⟩
      case view => exact hv
      all_goals (try xnormt)
      all_goals first | assumption | (rw [hsp]) | (apply BitVec.eq_of_toNat_eq; exact idx_rdi hrdi hrdi32)
    · exact SepProp.Satisfies.mono (memA_mem7 hr56 hB hS14) hm
    · decide
  ·
    rename_i hz
    have ht : tagOf (.e v) = 3 := htag.symm.trans (tag_of_eq (by decide) hz)
    obtain ⟨u, rfl⟩ : ∃ u, v = .sort u := by
      cases v <;> first | exact ⟨_, rfl⟩ | exact absurd ht (by simp [tagOf])
    xcutK (.sort u w0 w1 w2 w3)
    · refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, hfa, hlim⟩, ?_, hmiss⟩, ?view⟩
      case view => exact hv
      all_goals (try xnormt)
      all_goals first | assumption | (rw [hsp]) | (apply BitVec.eq_of_toNat_eq; exact idx_rdi hrdi hrdi32)
    · exact SepProp.Satisfies.mono (memA_mem7 hr56 hB hS14) hm
    · decide
  ·
    rename_i hz
    have ht : tagOf (.e v) = 7 := htag.symm.trans (tag_of_eq (by decide) hz)
    obtain ⟨ty, b, rfl⟩ : ∃ ty b, v = .forallE ty b := by
      cases v <;> first | exact ⟨_, _, rfl⟩ | exact absurd ht (by simp [tagOf])
    xcutK (.bin ty b w0 w1 w2 w3)
    · refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, hfa, hlim⟩, ?_, hmiss⟩, ?view⟩
      case view => exact ⟨.inr hv, hkids.1, hkids.2⟩
      all_goals (try xnormt)
      all_goals first | assumption | (rw [hsp]) | (apply BitVec.eq_of_toNat_eq; exact idx_rdi hrdi hrdi32)
    · exact SepProp.Satisfies.mono (memA_mem7 hr56 hB hS14) hm
    · decide
  ·
    rename_i hz
    have ht : tagOf (.e v) = 6 := htag.symm.trans (tag_of_eq (by decide) hz)
    obtain ⟨ty, b, rfl⟩ : ∃ ty b, v = .lam ty b := by
      cases v <;> first | exact ⟨_, _, rfl⟩ | exact absurd ht (by simp [tagOf])
    xcutK (.bin ty b w0 w1 w2 w3)
    · refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, hfa, hlim⟩, ?_, hmiss⟩, ?view⟩
      case view => exact ⟨.inl hv, hkids.1, hkids.2⟩
      all_goals (try xnormt)
      all_goals first | assumption | (rw [hsp]) | (apply BitVec.eq_of_toNat_eq; exact idx_rdi hrdi hrdi32)
    · exact SepProp.Satisfies.mono (memA_mem7 hr56 hB hS14) hm
    · decide
  ·
    rename_i hz
    have ht : tagOf (.e v) = 2 := htag.symm.trans (tag_of_eq (by decide) hz)
    obtain ⟨idx, ty, rfl⟩ : ∃ idx ty, v = .fvar idx ty := by
      cases v <;> first | exact ⟨_, _, rfl⟩ | exact absurd ht (by simp [tagOf])
    xcutK (.fvar idx ty w0 w1 w2 w3)
    · refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, hfa, hlim⟩, ?_, hmiss⟩, ?view⟩
      case view => exact ⟨hv, hkids⟩
      all_goals (try xnormt)
      all_goals first | assumption | (rw [hsp]) | (apply BitVec.eq_of_toNat_eq; exact idx_rdi hrdi hrdi32)
    · exact SepProp.Satisfies.mono (memA_mem7 hr56 hB hS14) hm
    · decide
  ·
    rename_i hz
    have ht : tagOf (.e v) = 8 := htag.symm.trans (tag_of_eq (by decide) hz)
    obtain ⟨ty, vv, b, rfl⟩ : ∃ ty vv b, v = .letE ty vv b := by
      cases v <;> first | exact ⟨_, _, _, rfl⟩ | exact absurd ht (by simp [tagOf])
    xcutK (.lett ty vv b w0 w1 w2 w3)
    · refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, hfa, hlim⟩, ?_, hmiss⟩, ?view⟩
      case view => exact ⟨hv, hkids.1, hkids.2.1, hkids.2.2⟩
      all_goals (try xnormt)
      all_goals first | assumption | (rw [hsp]) | (apply BitVec.eq_of_toNat_eq; exact idx_rdi hrdi hrdi32)
    · exact SepProp.Satisfies.mono (memA_mem7 hr56 hB hS14) hm
    · decide
  ·
    rename_i hz
    have ht : tagOf (.e v) = 11 := htag.symm.trans (tag_of_eq (by decide) hz)
    obtain ⟨sn, i, e, rfl⟩ : ∃ sn i e, v = .proj sn i e := by
      cases v <;> first | exact ⟨_, _, _, rfl⟩ | exact absurd ht (by simp [tagOf])
    xcutK (.proj sn i e w0 w1 w2 w3)
    · refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, hfa, hlim⟩, ?_, hmiss⟩, ?view⟩
      case view => exact ⟨hv, hkids⟩
      all_goals (try xnormt)
      all_goals first | assumption | (rw [hsp]) | (apply BitVec.eq_of_toNat_eq; exact idx_rdi hrdi hrdi32)
    · exact SepProp.Satisfies.mono (memA_mem7 hr56 hB hS14) hm
    · decide
  ·
    rename_i n5 n4 n3 n7 n6 n2 n8 n11
    have hleaf : instLPGoTF2 x.L.ksL x.L.vsL (hOf t) { st := x.st, tab := lpTabOf x.gen x.ws } =
        some (hOf t, { st := x.st, tab := lpTabOf x.gen x.ws }) := by
      have m5 : tagOf (.e v) ≠ 5 := fun h => by
        first
          | exact tag_of_ne (by decide) n5 (htag.trans h)
          | exact tag_of_ne' (by decide) n5 (htag.trans h)
          | exact tag_of_ne (by decide) (by simpa using n5) (htag.trans h)
      have m4 : tagOf (.e v) ≠ 4 := fun h => tag_of_ne (by decide) n4 (htag.trans h)
      have m3 : tagOf (.e v) ≠ 3 := fun h => tag_of_ne (by decide) n3 (htag.trans h)
      have m7 : tagOf (.e v) ≠ 7 := fun h => tag_of_ne (by decide) n7 (htag.trans h)
      have m6 : tagOf (.e v) ≠ 6 := fun h => tag_of_ne (by decide) n6 (htag.trans h)
      have m2 : tagOf (.e v) ≠ 2 := fun h => tag_of_ne (by decide) n2 (htag.trans h)
      have m8 : tagOf (.e v) ≠ 8 := fun h => tag_of_ne (by decide) n8 (htag.trans h)
      have m11 : tagOf (.e v) ≠ 11 := fun h => tag_of_ne (by decide) n11 (htag.trans h)
      cases v
      case bvar i => exact go_bvar hmiss hv
      case natLit n => exact go_lit hmiss hv (.inl ⟨_, rfl⟩)
      case strLit z => exact go_lit hmiss hv (.inr ⟨_, rfl⟩)
      all_goals first | exact absurd rfl m5 | exact absurd rfl m4 | exact absurd rfl m3 | exact absurd rfl m7 |
        exact absurd rfl m6 | exact absurd rfl m2 | exact absurd rfl m8 | exact absurd rfl m11
    xend
    refine go_ret x.st x.img x.vi x.ws ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
      ⟨?hres, hok, hvok, hvacc, StoreStep.refl _ _, hlen, hsl, htab, LiveFrom.refl _ _ _⟩ ?hm
    case hm => exact SepProp.Satisfies.mono (memA_ret hr56 hB hS14 h56) hm
    case hres =>
      try xnormt
      first | (rw [idx_rdi hrdi hrdi32]; exact hleaf) | exact hleaf
    all_goals (try xnormt)
    all_goals first | assumption | (rw [hsp]) | rfl

end ConLecheX86.F2.Prove.F5c.ILPGo
