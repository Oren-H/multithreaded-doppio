import ConLecheX86.F2.Prove.F11.Iota.RuleReadsCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.RuleReadsForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7 ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F11.Iota.RuleReads
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

theorem area_facts {st : Store} {V : EnvV} {im : StoreImg2} {e : EnvImg} {cb : BitVec 64}
    {ws : List (BitVec 64)} {lim : Nat} (hr : EnvRep st V im e) (ha : Area e cb ws lim) :
    lim ≤ ws.length ∧ cb.toNat + 8 * ws.length ≤ 2 ^ 64 := by
  rcases ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨hr.et_le, hr.eb_geom.2⟩
  · exact ⟨hr.rt_le, Nat.le_of_lt hr.rb_geom.2⟩

theorem area_acc [XHost] {e : EnvImg} {cb : BitVec 64} {ws : List (BitVec 64)} {lim : Nat} (h : EnvAcc e)
    (ha : Area e cb ws lim) : WrOK cb (8 * ws.length) := by
  rcases ha with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
  · exact h.1
  · exact h.2.2.2

theorem take_drop_one (ws : List (BitVec 64)) (j : Nat) (h : j + 1 ≤ ws.length) :
    (ws.drop j).take 1 = [ws.getD j 0#64] := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_singleton]; lia
  · intro k h1 h2
    simp only [List.length_singleton] at h2
    obtain rfl : k = 0 := by lia
    simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, List.getElem_cons_zero,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < ws.length by lia), Option.getD_some]

theorem take_drop_two (ws : List (BitVec 64)) (j : Nat) (h : j + 2 ≤ ws.length) :
    (ws.drop j).take 2 = [ws.getD j 0#64, ws.getD (j + 1) 0#64] := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_cons, List.length_nil]; lia
  · intro k h1 h2
    simp only [List.length_cons, List.length_nil] at h2
    rcases k with _ | _ | k
    · simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, List.getElem_cons_zero,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < ws.length by lia), Option.getD_some]
    · simp only [List.getElem_take, List.getElem_drop, List.getElem_cons_succ, List.getElem_cons_zero,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j + 1 < ws.length by lia), Option.getD_some]
    · lia

theorem words_mid (a : BitVec 64) (ws : List (BitVec 64)) (j n : Nat) (h : j + n ≤ ws.length) :
    ∃ A C, (a ↦₆₄* ws) = A ∗ (((a + BitVec.ofNat 64 (8 * j)) ↦₆₄* ((ws.drop j).take n)) ∗ C) := by
  have e1 : ws = ws.take j ++ ((ws.drop j).take n ++ (ws.drop j).drop n) := by
    rw [List.take_append_drop, List.take_append_drop]
  have hl : (ws.take j).length = j := by simp only [List.length_take]; lia
  have e2 := congrArg (fun l => a ↦₆₄* l) e1
  rw [X86WP.Heap.WordList.words_append, X86WP.Heap.WordList.words_append, hl] at e2
  exact ⟨_, _, e2⟩

theorem bv_off (a : BitVec 64) (o k : Nat) :
    a + BitVec.ofNat 64 (8 * (o + k)) = a + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 (8 * k) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

theorem fld_lt (w : BitVec 64) (lo : Nat) : fld w lo 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)

theorem fld_ex (w : BitVec 64) (lo : Nat) : (w.extractLsb' lo 32).toNat = fld w lo 32 := by
  simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, fld]

theorem zx_ex (w : BitVec 64) (lo : Nat) : (BitVec.setWidth 64 (w.extractLsb' lo 32)).toNat = fld w lo 32 := by
  rw [BitVec.toNat_setWidth, fld_ex, Nat.mod_eq_of_lt (by have := fld_lt w lo; lia)]

/-- The rule's address as the code computes it: `rb + 8 off + (i << 4)`. -/
theorem rla_eq {rcx rsi rb w : BitVec 64} {i : Nat} (hcx : rcx.toNat = i) (hsi : rsi = rb) :
    rcx <<< 4 + (rsi + BitVec.setWidth 64 (w.extractLsb' 32 32) * 8#64) =
      rb + BitVec.ofNat 64 (8 * (fld w 32 32 + 2 * i)) := by
  subst hsi
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, zx_ex, hcx,
    Nat.shiftLeft_eq]
  lia

/-- Two words at `a + 24` as their four 32-bit halves (the CREC reads `24/28/36(%rbx)`). -/
theorem crec_halves (a w3 w4 : BitVec 64) :
    ((a + 24#64) ↦₆₄* [w3, w4]) = (((a + 24#64) ↦₃₂ w3.extractLsb' 0 32) ∗ ((a + 28#64) ↦₃₂ w3.extractLsb' 32 32) ∗
      ((a + 32#64) ↦₃₂ w4.extractLsb' 0 32) ∗ ((a + 36#64) ↦₃₂ w4.extractLsb' 32 32)) := by
  simp only [pointsToWords64, pointsTo64_halves, sepConj_emp, sepConj_assoc]
  rw [show a + 24#64 + 4#64 = a + 28#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show a + 24#64 + 8#64 = a + 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show a + 32#64 + 4#64 = a + 36#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-- A 4-byte read inside a 16-byte readable span at `a + 24`. -/
theorem rd4 [XHost] {a : BitVec 64} (h : RdOK (a + 24#64) 16) (k : Nat) (hk : k + 4 ≤ 16) :
    RdOK (a + 24#64 + BitVec.ofNat 64 k) 4 := by
  refine RdOK.within h ?_
  rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
  lia

section K
variable [XHost] (T : TierI) (L : F2.Prove.F11.Leaf.EnvLink T.V)

/-- **`n` words of an environment area, out of `KCells`.** -/
theorem kcells_words {S B : BitVec 64} {x : KImg T.V} {cb : BitVec 64} {ws : List (BitVec 64)} {lim : Nat}
    (ha : Area (L.img x.env) cb ws lim) (j n : Nat) (h : j + n ≤ ws.length) :
    ∃ G, KCells T.V S B x = ((cb + BitVec.ofNat 64 (8 * j)) ↦₆₄* ((ws.drop j).take n)) ∗ G := by
  obtain ⟨G1, hG1⟩ := envCells_area ha S
  obtain ⟨A, C, hs⟩ := words_mid cb ws j n h
  refine ⟨StoreCells2 B S x.img ∗ T.V.T.cells S x.tv ∗ ((A ∗ C) ∗ G1) ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    T.V.keptCells S B x.kept, ?_⟩
  unfold ConLecheX86.F2.Prove.F7.KCells
  rw [L.cells, hG1, hs]
  simp only [sepConj_assoc, sepConj_comm, sepConj_left_comm]

end K

end ConLecheX86.F2.Prove.F11.Iota.RuleReads
