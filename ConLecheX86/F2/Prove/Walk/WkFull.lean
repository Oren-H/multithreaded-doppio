import ConLecheX86.F2.Prove.Walk.WkLaw
import ConLecheX86.Hand.Memo.WkLookCode
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Hand.Kept.WkTab
open ConLecheX86.F2.Prove.Walk.Wn.Look (setWk)

namespace ConLecheX86.F2.Prove.Walk.Wn

abbrev setEnts (c : NumSt) (v : BitVec 32) : NumSt := setWk c { c.wk with ents := v }

theorem numCells_ents (S : BitVec 64) (c : NumSt) : ∃ Z, NumCells S c = ((S + 3908#64) ↦₃₂ c.wk.ents) ∗ Z ∧ ∀ v, NumCells S (setEnts c v) = ((S + 3908#64) ↦₃₂ v) ∗ Z := by
  refine ⟨((S + 3640#64) ↦₃₂ numW c.num) ∗ ((S + 3644#64) ↦₃₂ numW c.old) ∗ ((S + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep) ∗ ((S + oWn) ↦₆₄* c.wn) ∗
    ((S + 3896#64) ↦₃₂ c.wk.tree) ∗ ((S + 3900#64) ↦₃₂ c.wk.turn) ∗ ((S + 96#64) ↦₆₄ c.wk.mark) ∗ ((S + 3936#64) ↦₆₄ c.wk.acct) ∗ ((S + 3944#64) ↦₆₄ c.wk.took) ∗ ((S + 3912#64) ↦₃₂ c.wk.kept) ∗ ((S + 3904#64) ↦₃₂ c.wk.ser) ∗
    ((S + oNd) ↦₆₄* c.wk.nodes) ∗ ((S + oWk1) ↦₆₄* c.wk.tab.take (2 * wkFront)) ∗ ((S + oWk) ↦₆₄* c.wk.tab.drop (2 * wkFront)), ?_, fun v => ?_⟩ <;>
  · simp only [NumCells, WkCells, wkHints]
    ac_rfl

theorem ents_rd {P F : SepProp} {S : BitVec 64} {c : NumSt} (hP : P ⊢ NumCells S c ∗ F) : MemRd (Satisfies P) (S + 3908#64) .W32 c.wk.ents := by
  obtain ⟨Z, e, -⟩ := numCells_ents S c
  exact MemRd.of_pts32 (entails_trans hP (Entails.of_eq (by rw [e, sepConj_assoc])))

theorem ents_wr {P F : SepProp} {S : BitVec 64} {c : NumSt} {v : BitVec 32} (hP : P ⊢ NumCells S c ∗ F) :
    MemWr (Satisfies P) (S + 3908#64) .W32 v (Satisfies (NumCells S (setEnts c v) ∗ F)) := by
  obtain ⟨Z, e, e'⟩ := numCells_ents S c
  rw [e', sepConj_assoc]
  exact MemWr.of_pts32 (entails_trans hP (Entails.of_eq (by rw [e, sepConj_assoc])))

theorem behind_look {m : DataMem} {A F B : SepProp} {S : BitVec 64} {c : NumSt} (hm : m ⊨ A ∗ (NumCells S c ∗ F)) (he : A ∗ (NumCells S c ∗ F) = B) :
    (m ⊨ B) ∧ MemRd (Satisfies B) (S + 3908#64) .W32 c.wk.ents := by
  subst he
  exact ⟨hm, ents_rd (Entails.of_eq (sepConj_left_comm _ _ _))⟩

theorem setEnts_ok {c : NumSt} (h : NumOK c) (v : BitVec 32) : NumOK (setEnts c v) := ⟨h.num, h.old, h.len, h.fresh, h.wk.hint _ _ _ h.wk.nlen _ _ _ _⟩

end ConLecheX86.F2.Prove.Walk.Wn
