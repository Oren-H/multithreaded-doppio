import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.Prove.F0.LayoutSpec

open Kraken.X64

open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F0.Layout (nb)

namespace ConLecheX86.Hand.Prove.F0.XlimWord

/-- The state word. -/
def S_XMLIM : Nat := 4048

/-- The bound where the id maps have `2 ^ 29` places, by the file's length. -/
def xlimS (inl : Nat) : Nat := if 16777216 ≤ inl ∧ inl < 8606711808 then 134217200 else 0

/-- The bound at a map. -/
def xlimM (M : LMap) (inl : Nat) : Nat := if M.cIdmap = 536870912 then xlimS inl else 0

/-- The word that every id stays below while a file of `inl` bytes is read. -/
def capM (M : LMap) (inl : Nat) : Nat := M.cIdmap - xlimM M inl

/-- What a number of masks is: none, or `134217200` in maps of `2 ^ 29` places. -/
def XlOK (M : LMap) (xl : Nat) : Prop := xl = 0 ∨ (xl = 134217200 ∧ M.cIdmap = 2 ^ 29)

theorem xlimM_ok (M : LMap) (inl : Nat) : XlOK M (xlimM M inl) := by
  unfold xlimM
  split
  · rename_i h
    unfold xlimS
    split
    · exact .inr ⟨rfl, h⟩
    · exact .inl rfl
  · exact .inl rfl

theorem XlOK.le {M : LMap} {xl : Nat} (h : XlOK M xl) : xl ≤ 134217200 ∧ xl ≤ M.cIdmap := by rcases h with rfl | ⟨rfl, h⟩ <;> omega

/-- The word that `entry_layout` writes. -/
def xlWordsM (M : LMap) (inl : Nat) : List (Nat × BitVec 64) := [(S_XMLIM, nb (xlimM M inl))]

/-- The test for both ends: the length less `2 ^ 24`, shifted right by 33, is 0 exactly between them (a shorter file's difference wraps, so its top bits are 1). -/
theorem test_eq {inl : Nat} (h : inl < 2 ^ 64) : (nb inl - 16777216#64) >>> 33 = 0#64 ↔ 16777216 ≤ inl ∧ inl < 8606711808 := by
  have e : ((nb inl - 16777216#64) >>> 33).toNat = (2 ^ 64 - 16777216 + inl) % 2 ^ 64 / 2 ^ 33 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_sub]
    simp only [nb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  constructor
  · intro h0
    rw [h0] at e
    have e' : (2 ^ 64 - 16777216 + inl) % 2 ^ 64 / 2 ^ 33 = 0 := e.symm
    omega
  · intro hc
    apply BitVec.eq_of_toNat_eq
    rw [e]
    show _ = 0
    omega

/-- The bound as the text computes it, `c` the places of an id map: bit 29 of `c` times the number, where the length is between the two ends. -/
theorem xlim_text {c inl : Nat} (h : inl < 2 ^ 64) (hc : c = 536870912 ∨ c = 134217728) :
    (if ((nb inl - 16777216#64) >>> 33 == 0#64) = false then 0#64 else BitVec.setWidth 64 (BitVec.setWidth 32 (nb c) >>> 29 * 134217200#32)) =
      nb (if c = 536870912 then xlimS inl else 0) := by
  unfold xlimS
  by_cases ht : 16777216 ≤ inl ∧ inl < 8606711808
  · rw [(test_eq h).2 ht, ite_eq_left ht]
    rcases hc with rfl | rfl <;> decide
  · rw [beq_eq_false_iff_ne.2 (fun h0 => ht ((test_eq h).1 h0)), ite_eq_left rfl, ite_eq_right ht]
    rcases hc with rfl | rfl <;> decide

/-- The id maps' word less the bound. -/
theorem cap_text {c inl : Nat} (hc : c = 536870912 ∨ c = 134217728) :
    nb c - nb (if c = 536870912 then xlimS inl else 0) = nb (c - (if c = 536870912 then xlimS inl else 0)) := by
  unfold xlimS
  by_cases ht : 16777216 ≤ inl ∧ inl < 8606711808
  · rw [ite_eq_left ht]
    rcases hc with rfl | rfl <;> decide
  · rw [ite_eq_right ht]
    rcases hc with rfl | rfl <;> decide

end ConLecheX86.Hand.Prove.F0.XlimWord
