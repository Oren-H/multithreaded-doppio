import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.Node1
import ConLecheX86.Prove.Store.GenView
import ConLecheX86.Prove.Store.Acc
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.Pilot.Words
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86 ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Nat.View

/-! ## The limbs of a big literal (T_GEN's key words) in numbers -/

theorem limbList_length (k v : Nat) : (limbList k v).length = k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simp only [limbList, List.length_cons, ih]

theorem natOfWords_limbList (k v : Nat) : natOfWords (limbList k v) = v % 2 ^ (64 * k) := by
  induction k generalizing v with
  | zero => simp [limbList, Nat.mod_one]
  | succ k ih =>
    simp only [limbList, natOfWords, ih, BitVec.toNat_ofNat]
    rw [show 64 * (k + 1) = 64 + 64 * k by omega, Nat.pow_add, Nat.mod_mul]

theorem lt_limbs (v : Nat) : v < 2 ^ (64 * limbs v) := by
  unfold limbs
  split
  · omega
  · have h1 := @Nat.lt_log2_self v
    have h2 : 2 ^ (v.log2 + 1) ≤ 2 ^ (64 * (v.log2 / 64 + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem limbs_ge (v : Nat) (hv : v ≠ 0) : 2 ^ (64 * (limbs v - 1)) ≤ v := by
  unfold limbs
  simp only [hv, ↓reduceIte, Nat.add_sub_cancel]
  have h1 := Nat.log2_self_le hv
  have h2 : 2 ^ (64 * (v.log2 / 64)) ≤ 2 ^ v.log2 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem natOfWords_limbs (v : Nat) : natOfWords (limbList (limbs v) v) = v := by
  rw [natOfWords_limbList, Nat.mod_eq_of_lt (lt_limbs v)]

theorem canonical_limbs (v : Nat) : Canonical (limbList (limbs v) v) := by
  apply canonical_of_ge
  by_cases hv : v = 0
  · left; subst hv; simp [limbs, limbList]
  · right; rw [natOfWords_limbs, limbList_length]; exact limbs_ge v hv

/-! ## The header bit and the word indices in the forms the stepper leaves -/

theorem and_two_pow (a k : Nat) : a &&& 2 ^ k = if a.testBit k then 2 ^ k else 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases hik : k = i
  · subst hik; split <;> simp_all
  · split <;> simp [hik]

/-- `testl $2048` on the low half of a header word reads its F_BIGNAT bit (`fld w 11 1`). -/
theorem bit11_val (w : BitVec 64) :
    (BitVec.setWidth 32 w &&& 2048#32).toNat = if fld w 11 1 = 1 then 2048 else 0 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, show (2048#32).toNat = 2 ^ 11 by rfl, and_two_pow,
    Nat.testBit_mod_two_pow, Nat.testBit_eq_decide_div_mod_eq]
  simp only [fld, Nat.pow_one, show decide (11 < 32) = true from rfl, Bool.true_and, decide_eq_true_eq]

theorem bit11_set {w : BitVec 64} (h : (BitVec.setWidth 32 w &&& 2048#32 == 0#32) = false) :
    fld w 11 1 = 1 := by
  by_cases hc : fld w 11 1 = 1
  · exact hc
  have e := bit11_val w
  simp only [hc, ↓reduceIte] at e
  have : BitVec.setWidth 32 w &&& 2048#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [e]; rfl)
  simp [this] at h

theorem bit11_clr {w : BitVec 64} (h : BitVec.setWidth 32 w &&& 2048#32 = 0#32) : fld w 11 1 ≠ 1 := by
  intro hc
  have e := bit11_val w
  rw [h] at e
  simp only [hc, ↓reduceIte] at e
  exact absurd e (by decide)

/-! ## The contract -/

variable [XHost]

end ConLecheX86.Prove.Nat.View
