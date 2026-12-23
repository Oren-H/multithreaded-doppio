import ConLecheX86.Prove.F11.G4T.FieldsAgreeERun

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.Prove.F11.G4T.FieldsAgree

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4T.ACallees

namespace LoopE

/-- The low half of a recursive field's KIND word: `t + 1`. -/
theorem kind_lo_rec {t n : Nat} (h1 : t + 1 < 2 ^ 32) (h2 : n < 2 ^ 32) :
    (BitVec.setWidth 32 (kindWord (.recursive t n) >>> 0)).toNat = t + 1 := by
  simp only [kindWord, BitVec.ushiftRight_zero, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The high half of a recursive field's KIND word: its telescope `n`. -/
theorem kind_hi {t n : Nat} (h1 : t + 1 < 2 ^ 32) (h2 : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (kindWord (.recursive t n) >>> 32))).toNat = n := by
  simp only [kindWord, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  omega

/-- The class of a recursive field's KIND word: its low half less one. -/
theorem kind_cls {t n : Nat} (h1 : t + 1 < 2 ^ 32) (h2 : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (kindWord (.recursive t n) >>> 0) - 1#32)).toNat = t := by
  have h := kind_lo_rec h1 h2
  generalize BitVec.setWidth 32 (kindWord (.recursive t n) >>> 0) = x at h ⊢
  have e1 : (1#32).toNat = 1 := rfl
  rw [BitVec.toNat_setWidth, BitVec.toNat_sub, e1, h]
  omega

/-- A KIND word with low half `0` is an ordinary field's. -/
theorem kind_ord_of {ks : List ClassField} (hok : KindsOK ks) {c : ClassField} (hc : c ∈ ks)
    (hz : BitVec.setWidth 32 (kindWord c >>> 0) = 0#32) : c = .ordinary := by
  cases c with
  | ordinary => rfl
  | recursive t n =>
    exfalso
    obtain ⟨h1, h2⟩ := hok _ hc
    have := kind_lo_rec h1 h2
    rw [hz] at this
    simp at this

/-- A KIND word with a nonzero low half is a recursive field's. -/
theorem kind_rec_of {c : ClassField} (hz : (BitVec.setWidth 32 (kindWord c >>> 0) == 0#32) = false) :
    ∃ t n, c = .recursive t n := by
  cases c with
  | ordinary => exact absurd hz (by decide)
  | recursive t n => exact ⟨t, n, rfl⟩

end LoopE

open LoopE

variable (T : TierI) [XHost]

end ConLecheX86.Prove.F11.G4T.FieldsAgree
