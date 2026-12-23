import ConLecheX86.Prove.F11.G4T.FSpec
import X86WP.Heap.Store
import ConLecheX86.Prove.F7.KFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4T.FSpec

namespace ConLecheX86.Prove.F11.G4T.CtorAt

section Model

variable (T : TierI)

end Model

/-! ## A level-list node in the arena: its word 1 and its place -/

section Records

variable [XHost]

/-- TMAJ's inner lists (handed through unchanged). -/
def tmRest (M : TargetMajor) (tm : List (BitVec 64)) : SepProp :=
  HsRO (tmDs tm) M.ds ∗ HsRO (tmPfvs tm) M.pfvs ∗ CsRO (tmCtors tm) M.ctors ∗ NfsTblRO (tmNfs tm) M.nfs

theorem tmajRO_eq (aM : BitVec 64) (M : TargetMajor) :
    TmajRO aM M = ∃∗ tm, ⌜TmOK M tm ∧ RdOK aM 64⌝ ∗ ((aM ↦₆₄ᵣ* tm) ∗ tmRest M tm) := rfl

end Records

/-! ## Register values -/

theorem zx32_toNat (w : BitVec 32) : (BitVec.setWidth 64 w).toNat = w.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]

theorem cnt_toNat {n : Nat} (h : n < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 n)).toNat = n := by
  rw [zx32_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem len_toNat {n : Nat} (h : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n >>> 0))).toNat = n := by
  rw [zx32_toNat]; simp only [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem min_ult_false {a b : BitVec 64} {x y : Nat} (ha : a.toNat = x) (hb : b.toNat = y) (h : a.ult b = false) :
    b.toNat = min y x := by
  have : ¬ a.toNat < b.toNat := by simpa [BitVec.ult] using h
  omega

theorem min_ult_true {a b : BitVec 64} {x y : Nat} (ha : a.toNat = x) (hb : b.toNat = y) (h : a.ult b = true) :
    a.toNat = min y x := by
  have : a.toNat < b.toNat := by simpa [BitVec.ult] using h
  omega

theorem member_of_ne {M : TargetMajor} {tm : List (BitVec 64)} (hm : TmMember M tm)
    (h : (BitVec.setWidth 32 (tm.getD 2 0#64 >>> 0) == 4294967295#32) = false) : ∃ i, M.member = some i := by
  unfold TmMember at hm
  cases hmm : M.member with
  | some i => exact ⟨i, rfl⟩
  | none =>
    rw [hmm] at hm
    simp only [lo32] at hm
    exact absurd (by rw [BitVec.ushiftRight_zero]; exact hm) (beq_eq_false_iff_ne.1 h)

theorem none_of_eq {M : TargetMajor} {tm : List (BitVec 64)} (hm : TmMember M tm)
    (h : BitVec.setWidth 32 (tm.getD 2 0#64 >>> 0) = 4294967295#32) : M.member = none := by
  unfold TmMember at hm
  cases hmm : M.member with
  | none => rfl
  | some i =>
    rw [hmm] at hm
    simp only [lo32, BitVec.ushiftRight_zero] at hm h
    exact absurd h hm.1

end ConLecheX86.Prove.F11.G4T.CtorAt
