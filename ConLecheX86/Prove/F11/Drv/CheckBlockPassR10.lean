import ConLecheX86.Prove.F11.Drv.CheckBlockPass
import ConLecheX86.Prove.F11.Drv.PassFreeze
import ConLecheX86.Prove.F11.Drv.PassFreezeModel
import ConLecheX86.Prove.F11.Drv.PassFreezeMs
import ConLecheX86.Prove.F11.G4.P4BlockModel
import ConLecheX86.Prove.F11.G4.CbcOutFill

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv.Pass

open ConLecheX86.Prove.F11.Drv
open ConLecheX86.Prove.F11.Drv.CheckBlockPassCode

variable [XHost] (T : TierI)
variable {L : Leaf.EnvLink T.V}

omit [XHost] in
theorem mem56 (P : BitVec 64) :
    memRegion P 56 = memRegion P 8 ∗ (memRegion (P + 8#64) 8 ∗ (memRegion (P + 16#64) 8 ∗
      (memRegion (P + 24#64) 8 ∗ (memRegion (P + 32#64) 8 ∗ (memRegion (P + 40#64) 8 ∗
        memRegion (P + 48#64) 8))))) := by
  rw [show (56 : Nat) = 8 + 48 from rfl, memRegion_split _ 8 48 (by decide),
    show (48 : Nat) = 8 + 40 from rfl, memRegion_split _ 8 40 (by decide),
    show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e2 : P + BitVec.ofNat 64 8 = P + 8#64 := rfl
  have e3 : P + 8#64 + BitVec.ofNat 64 8 = P + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : P + 16#64 + BitVec.ofNat 64 8 = P + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : P + 24#64 + BitVec.ofNat 64 8 = P + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : P + 32#64 + BitVec.ofNat 64 8 = P + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : P + 40#64 + BitVec.ofNat 64 8 = P + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e2, e3, e4, e5, e6, e7]

omit [XHost] in
theorem words7 (P w0 w1 w2 w3 w4 w5 w6 : BitVec 64) :
    (P ↦₆₄* [w0, w1, w2, w3, w4, w5, w6]) = ((P ↦₆₄ w0) ∗ ((P + 8#64) ↦₆₄ w1) ∗ ((P + 16#64) ↦₆₄ w2) ∗
      ((P + 24#64) ↦₆₄ w3) ∗ ((P + 32#64) ↦₆₄ w4) ∗ ((P + 40#64) ↦₆₄ w5) ∗ ((P + 48#64) ↦₆₄ w6)) := by
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
  have e3 : P + 8#64 + 8#64 = P + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : P + 8#64 + 8#64 + 8#64 = P + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : P + 8#64 + 8#64 + 8#64 + 8#64 = P + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : P + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 = P + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : P + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 = P + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e7, e6, e5, e4, e3]

/-- **The pass's answer**: the environment of the formers, the new
SHAPE, the positivity check's field kinds, the parameters, the classes' reading and the classes, the table. -/
def passQ (fe1 : EnvV) (p1 : BlockShape) (outs : List (List (List NestFieldKind × Handle))) (ctx : NestCtx)
    (rd : ClassRead) (ms : List TargetMajor) (ns' : NestState) : BlockPass :=
  { env1 := fe1, p := p1, kinds := nestOutKinds outs, params := ctx.params, rd := rd, cls := ms,
    tbl := ns'.ctorNfs.toList }

/-! ## The PASS record frozen -/

omit [XHost] in
theorem sat_pure_front' {φ : Prop} {X : SepProp} {m : Mem 64} (h : m ⊨ ⌜φ⌝ ∗ X) : φ ∧ m ⊨ X := by
  obtain ⟨h, hh, hm⟩ := h
  rw [pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hm⟩

theorem rdok_room {lo hi a : BitVec 64} {n : Nat} (hwr : WrOK lo (hi.toNat - lo.toNat))
    (h1 : lo.toNat ≤ a.toNat) (h2 : a.toNat + n ≤ hi.toNat) : RdOK a n := by
  refine RdOK.within_wr hwr ?_
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h1)]
  lia

omit [XHost] in
/-- One owned word is the span of its 8 bytes. -/
theorem word_span {a b v : BitVec 64} (hb : b.toNat = a.toNat + 8) :
    (a ↦₆₄ v) ⊢ RoomBytes a (b.toNat - a.toNat) := by
  rw [show b.toNat - a.toNat = 8 by lia]
  exact entails_trans (pointsTo64_memRegion a v) (memRegion_entails_roomBytes a 8)

omit [XHost] in
theorem regroup4 (A B C D E : SepProp) : A ∗ (B ∗ (C ∗ (D ∗ E))) ⊢ (A ∗ (B ∗ (C ∗ D))) ∗ E :=
  Entails.of_eq (by ac_rfl)

/-- **The NestState's four words fill `[C + 88, C + 120)`** (`NC_KEYS`, `NC_ACTIVE`, `NC_NFS`, `NC_NNFS`, owned); the
chains they head are read-only copies, given up. -/
theorem nsWords_fill (C : BitVec 64) (ns : NestState) (hC : C.toNat + 120 < 2 ^ 64) :
    Nest.NsCells C ns ⊢ RoomBytes (C + 88#64) ((C + 120#64).toNat - (C + 88#64).toNat) ∗ anyHeap := by
  have e88 : (C + 88#64).toNat = C.toNat + 88 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e96 : (C + 96#64).toNat = C.toNat + 96 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e104 : (C + 104#64).toNat = C.toNat + 104 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e112 : (C + 112#64).toNat = C.toNat + 112 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e120 : (C + 120#64).toNat = C.toNat + 120 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  unfold Nest.NsCells
  refine sepExists_elim fun kh => sepExists_elim fun ah => sepExists_elim fun nh => sepExists_elim fun nn =>
    pure_elim fun _ => ?_
  refine entails_trans (sepConj_mono (word_span (b := C + 96#64) (by lia))
    (sepConj_mono (word_span (b := C + 104#64) (by lia))
      (sepConj_mono (word_span (b := C + 112#64) (by lia))
        (sepConj_mono (word_span (b := C + 120#64) (by lia)) (entails_anyHeap _))))) ?_
  refine entails_trans (regroup4 _ _ _ _ _) (sepConj_mono_left ?_)
  exact roomBytes_seq4 (by lia) (by lia) (by lia) (by lia)

omit [XHost] in
theorem pull_any3 (A B C D E : SepProp) :
    A ∗ (B ∗ ((C ∗ anyHeap) ∗ (D ∗ E))) ⊢ anyHeap ∗ (A ∗ (B ∗ (C ∗ (D ∗ E)))) :=
  Entails.of_eq (by ac_rfl)

omit [XHost] in
theorem any_merge (X : SepProp) : (anyHeap ∗ X) ∗ anyHeap ⊢ anyHeap ∗ X := by
  have e : ((anyHeap ∗ X) ∗ anyHeap) = ((anyHeap ∗ anyHeap) ∗ X) := by ac_rfl
  rw [e]; exact sepConj_mono_left (sepConj_anyHeap _)

omit [XHost] in
/-- The frozen pieces regrouped: the chunks, the given-up bytes, the two spans of the frozen parts. -/
theorem regroupF (H P Tb Rd Ms RT RA : SepProp) :
    H ∗ (P ∗ ((Tb ∗ RT) ∗ (((Rd ∗ anyHeap) ∗ ((Ms ∗ anyHeap) ∗ anyHeap)) ∗ RA))) ⊢
      ((H ∗ (P ∗ (Tb ∗ (Rd ∗ Ms)))) ∗ anyHeap) ∗ (RT ∗ RA) := by
  have e : (H ∗ (P ∗ ((Tb ∗ RT) ∗ (((Rd ∗ anyHeap) ∗ ((Ms ∗ anyHeap) ∗ anyHeap)) ∗ RA)))) =
      ((H ∗ (P ∗ (Tb ∗ (Rd ∗ Ms)))) ∗ (anyHeap ∗ (anyHeap ∗ anyHeap))) ∗ (RT ∗ RA) := by ac_rfl
  rw [e]; exact sepConj_mono_left (sepConj_mono_right (entails_anyHeap _))

omit [XHost] in
theorem sat_pure_intro_mid {φ : Prop} {A X F : SepProp} {m : Mem 64} (hφ : φ) (h : m ⊨ A ∗ (X ∗ F)) :
    m ⊨ A ∗ ((⌜φ⌝ ∗ X) ∗ F) :=
  Satisfies.mono (sepConj_mono_right (sepConj_mono_left (pure_intro hφ))) h

end ConLecheX86.Prove.F11.Drv.Pass
