import ConLecheX86.Hand.LlqReplay

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.Hand.LlqReplay (LvInv LvAbove LvL.ext bind_ok simplify_rep leqSplit_above isEquivList_above)

namespace ConLecheX86.Hand.LvlAbove

/-- **`leqLHF2` goes up**: a successful run from a state with the start condition ends in a state with the start
condition, above the start. -/
theorem leqLHF2_above {u v : Nat} {s s' : RState} {r : Option Bool} (hinv : LvInv s)
    (h : leqLHF2 u v s = .ok (r, s')) : LvInv s' ∧ LvAbove s s' := by
  unfold leqLHF2 at h
  obtain ⟨u', s₁, h1, h⟩ := bind_ok h
  obtain ⟨i1, q1, a1, -⟩ := simplify_rep u s hinv _ _ h1
  obtain ⟨v', s₂, h2, h⟩ := bind_ok h
  obtain ⟨i2, q2, a2, -⟩ := simplify_rep v s₁ i1 _ _ h2
  rw [ConLecheX86.F2.Prove.Lvl.LeqModel.rm_get_bind] at h
  split at h
  · rw [ConLecheX86.F2.Prove.Lvl.LeqModel.rm_pure] at h
    cases h
    exact ⟨i2, a1.trans a2⟩
  · obtain ⟨i3, a3⟩ := leqSplit_above _ i2 (q1.ext a2.ext) q2 h
    exact ⟨i3, a1.trans (a2.trans a3)⟩

/-- **`M3c.isEquivLsHF2` goes up**: the same for the compare of two level lists given by their handles. -/
theorem isEquivLsHF2_above {us vs : Nat} {s s' : RState} {r : Option Bool} (hinv : LvInv s)
    (h : M3c.isEquivLsHF2 us vs s = .ok (r, s')) : LvInv s' ∧ LvAbove s s' := by
  cases h₁ : s.store.viewLs? us with
  | none =>
    unfold M3c.isEquivLsHF2 at h
    obtain ⟨a, s₁, ha, -⟩ := bind_ok h
    rw [M3c.levelsH, ConLecheX86.F2.Prove.Lvl.LeqModel.rm_get_bind] at ha
    simp only [h₁] at ha
    cases ha
  | some l₁ =>
    cases h₂ : s.store.viewLs? vs with
    | none =>
      unfold M3c.isEquivLsHF2 at h
      obtain ⟨a, s₁, ha, h⟩ := bind_ok h
      rw [ConLecheX86.F2.Prove.Lvl.EquivRun.levelsH_ok h₁] at ha
      cases ha
      obtain ⟨b, s₂, hb, -⟩ := bind_ok h
      rw [M3c.levelsH, ConLecheX86.F2.Prove.Lvl.LeqModel.rm_get_bind] at hb
      simp only [h₂] at hb
      cases hb
    | some l₂ =>
      rw [ConLecheX86.F2.Prove.Lvl.EquivRun.eqvLs_eq h₁ h₂] at h
      exact isEquivList_above l₁ l₂ hinv h

end ConLecheX86.Hand.LvlAbove
