import ConLecheX86.Prove.Walk.AbsGoEnds
import ConLecheX86.Prove.Walk.AbsGoModel
import ConLecheX86.Prove.Store.WordsSub

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.Walk.AbsGo
open ConLecheX86.Prove.Walk

variable [XHost]

omit [XHost] in
theorem absApp_sat_openE {α : Type} {A B F : SepProp} {P : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, P a) ∗ F)) : ∃ a, m ⊨ A ∗ B ∗ (P a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepExists_sepConj P F, sepConj_sepExists B, sepConj_sepExists A] at hh
  obtain ⟨a, hh⟩ := hh
  exact ⟨a, h, hh, hk⟩

theorem absApp_openE {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {P : α → SepProp}
    (h : ∀ a, wpS p Q E s (Satisfies (A ∗ B ∗ (P a ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, P a) ∗ F))) :=
  fun m hm => let ⟨a, hm'⟩ := absApp_sat_openE hm; h a m hm'

omit [XHost] in
theorem absApp_sat_pure {φ : Prop} {A B C F : SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F)) : φ ∧ m ⊨ A ∗ B ∗ (C ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

theorem absApp_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (C ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F))) :=
  fun m hm => let ⟨hφ, hm'⟩ := absApp_sat_pure hm; h hφ m hm'

omit [XHost] in
/-- The text's F_FVAR test (`testl $256` on the low half of a header word) is bit 8 of the word. -/
theorem absApp_bit (w : BitVec 64) : (BitVec.setWidth 32 w &&& 256#32 = 0#32) ↔ fld w 8 1 = 0 := by
  have hb : fld w 8 1 = if w.getLsbD 8 then 1 else 0 := by
    rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    simp only [fld, Nat.pow_one]
    rcases Nat.mod_two_eq_zero_or_one (w.toNat / 2 ^ 8) with h | h <;> simp [h]
  have e : (256#32 : BitVec 32) = BitVec.twoPow 32 8 := by decide
  rw [hb, e]
  constructor
  · intro h
    have := congrArg (fun v => v.getLsbD 8) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_twoPow, BitVec.getLsbD_zero] at this
    simp at this
    simp [this]
  · intro h
    have h8 : w.getLsbD 8 = false := by
      cases hw : w.getLsbD 8 <;> simp_all
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_twoPow, BitVec.getLsbD_zero]
    by_cases hi8 : 8 = i
    · subst hi8; rw [h8]; simp
    · simp [hi8]

end ConLecheX86.Prove.Walk.AbsGo
