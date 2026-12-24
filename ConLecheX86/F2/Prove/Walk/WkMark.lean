import ConLecheX86.F2.Prove.Walk.WkLaw

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Hand.Kept.WkTab

namespace ConLecheX86.F2.Prove.Walk.Wn

theorem numCells_mark2 (S : BitVec 64) (c : NumSt) : ∃ Z, NumCells S c = ((S + 3640#64) ↦₃₂ numW c.num) ∗ ((S + 96#64) ↦₆₄ c.wk.mark) ∗ Z := by
  refine ⟨((S + 3644#64) ↦₃₂ numW c.old) ∗ ((S + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep) ∗ ((S + oWn) ↦₆₄* c.wn) ∗
    ((S + 3896#64) ↦₃₂ c.wk.tree) ∗ ((S + 3900#64) ↦₃₂ c.wk.turn) ∗ ((S + 3936#64) ↦₆₄ c.wk.acct) ∗ ((S + 3944#64) ↦₆₄ c.wk.took) ∗ ((S + 3912#64) ↦₃₂ c.wk.kept) ∗ ((S + 3904#64) ↦₃₂ c.wk.ser) ∗
    ((S + 3908#64) ↦₃₂ c.wk.ents) ∗ ((S + oNd) ↦₆₄* c.wk.nodes) ∗ ((S + oWk1) ↦₆₄* c.wk.tab.take (2 * wkFront)) ∗ ((S + oWk) ↦₆₄* c.wk.tab.drop (2 * wkFront)), ?_⟩
  simp only [NumCells, WkCells, wkHints]
  ac_rfl

theorem mark_rd {P F : SepProp} {S : BitVec 64} {c : NumSt} (hP : P ⊢ NumCells S c ∗ F) : MemRd (Satisfies P) (S + 96#64) .W64 c.wk.mark := by
  obtain ⟨Z, e⟩ := numCells_mark2 S c
  exact MemRd.of_pts64 (entails_trans hP (Entails.of_eq (by rw [e, sepConj_left_comm, sepConj_assoc, sepConj_assoc])))

end ConLecheX86.F2.Prove.Walk.Wn
