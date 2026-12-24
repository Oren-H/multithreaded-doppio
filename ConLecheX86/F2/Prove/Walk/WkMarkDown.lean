import ConLecheX86.F2.Prove.Walk.WkZero
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Loop SepProp
open X86WP (XHost)
open ConLecheX86.Hand.Kept.WkTab
open ConLecheX86.F2.Prove.Walk.Wn.Look (setWk)

namespace ConLecheX86.F2.Prove.Walk.Wn

abbrev setMark (c : NumSt) (v : BitVec 64) : NumSt := setWk c { c.wk with mark := v }

theorem setMark_ok {c : NumSt} (h : NumOK c) (v : BitVec 64) : NumOK (setMark c v) := ⟨h.num, h.old, h.len, h.fresh, h.wk.setMark v⟩

theorem numCells_setMark (S : BitVec 64) (c : NumSt) : ∃ Z, NumCells S c = ((S + 96#64) ↦₆₄ c.wk.mark) ∗ Z ∧ ∀ v, NumCells S (setMark c v) = ((S + 96#64) ↦₆₄ v) ∗ Z := by
  refine ⟨((S + 3640#64) ↦₃₂ numW c.num) ∗ ((S + 3644#64) ↦₃₂ numW c.old) ∗ ((S + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep) ∗ ((S + oWn) ↦₆₄* c.wn) ∗
    ((S + 3896#64) ↦₃₂ c.wk.tree) ∗ ((S + 3900#64) ↦₃₂ c.wk.turn) ∗ ((S + 3936#64) ↦₆₄ c.wk.acct) ∗ ((S + 3944#64) ↦₆₄ c.wk.took) ∗ ((S + 3912#64) ↦₃₂ c.wk.kept) ∗ ((S + 3904#64) ↦₃₂ c.wk.ser) ∗
    ((S + 3908#64) ↦₃₂ c.wk.ents) ∗ ((S + oNd) ↦₆₄* c.wk.nodes) ∗ ((S + oWk1) ↦₆₄* c.wk.tab.take (2 * wkFront)) ∗
    ((S + oWk) ↦₆₄* c.wk.tab.drop (2 * wkFront)), ?_, fun v => ?_⟩ <;>
  · simp only [NumCells, WkCells, wkHints]
    ac_rfl

variable [XHost]

theorem wpS_markDown {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {S : BitVec 64} {c : NumSt} (h14 : s.regs.r14.toBitVec = S)
    (hS : WrOK S 4096) (hP : P ⊢ NumCells S c ∗ F) (h : ∀ f, wpS rest Q E { s with status := f } (Satisfies (NumCells S (setMark c (c.wk.mark - 1#64)) ∗ F))) :
    wpS (⸨prog| subq $1, 96(%r14)⸩ ++ rest) Q E s (Satisfies P) := by
  subst h14
  obtain ⟨Z, e, e'⟩ := numCells_setMark s.regs.r14.toBitVec c
  have hok : WrOK (s.regs.r14.toBitVec + 96#64) 8 := hS.sub 96 8 (by decide)
  have hrd : RdOK (s.regs.r14.toBitVec + 96#64) 8 := RdOK.of_wr hok
  simp only [e'] at h
  rw [e] at hP
  simp only [List.cons_append, List.nil_append]
  refine ConLecheX86.F2.Prove.Kept.TagByte.wpS_front (A := ((s.regs.r14.toBitVec + 96#64) ↦₆₄ c.wk.mark)) (F := Z ∗ F) (entails_trans hP (Entails.of_eq (by rw [sepConj_assoc]))) ?_
  xstep 1
  refine wpS_conseq (fun m hm => ?_) (h _)
  xsep hm

end ConLecheX86.F2.Prove.Walk.Wn
