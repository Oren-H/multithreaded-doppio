import ConLecheX86.F2.Prove.Walk.WkFull
import ConLecheX86.F2.Prove.Walk.KeyMemo
import ConLecheX86.F2.Prove.Walk.WnRule

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Hand.Kept.WkTab
open ConLecheX86.F2.Prove.Walk.Wn.Look (setWk)

namespace ConLecheX86.F2.Prove.Walk.Wn

abbrev setKept (c : NumSt) (v : BitVec 32) : NumSt := setWk c { c.wk with kept := v }

theorem numCells_kept (S : BitVec 64) (c : NumSt) : ∃ Z, NumCells S c = ((S + 3912#64) ↦₃₂ c.wk.kept) ∗ Z ∧ ∀ v, NumCells S (setKept c v) = ((S + 3912#64) ↦₃₂ v) ∗ Z := by
  refine ⟨((S + 3640#64) ↦₃₂ numW c.num) ∗ ((S + 3644#64) ↦₃₂ numW c.old) ∗ ((S + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep) ∗ ((S + oWn) ↦₆₄* c.wn) ∗
    ((S + 3896#64) ↦₃₂ c.wk.tree) ∗ ((S + 3900#64) ↦₃₂ c.wk.turn) ∗ ((S + 96#64) ↦₆₄ c.wk.mark) ∗ ((S + 3936#64) ↦₆₄ c.wk.acct) ∗ ((S + 3944#64) ↦₆₄ c.wk.took) ∗ ((S + 3904#64) ↦₃₂ c.wk.ser) ∗
    ((S + 3908#64) ↦₃₂ c.wk.ents) ∗ ((S + oNd) ↦₆₄* c.wk.nodes) ∗ ((S + oWk1) ↦₆₄* c.wk.tab.take (2 * wkFront)) ∗ ((S + oWk) ↦₆₄* c.wk.tab.drop (2 * wkFront)), ?_, fun v => ?_⟩ <;>
  · simp only [NumCells, WkCells, wkHints]
    ac_rfl

theorem kept_rd {P F : SepProp} {S : BitVec 64} {c : NumSt} (hP : P ⊢ NumCells S c ∗ F) : MemRd (Satisfies P) (S + 3912#64) .W32 c.wk.kept := by
  obtain ⟨Z, e, -⟩ := numCells_kept S c
  exact MemRd.of_pts32 (entails_trans hP (Entails.of_eq (by rw [e, sepConj_assoc])))

theorem kept_wr {P F : SepProp} {S : BitVec 64} {c : NumSt} {v : BitVec 32} (hP : P ⊢ NumCells S c ∗ F) :
    MemWr (Satisfies P) (S + 3912#64) .W32 v (Satisfies (NumCells S (setKept c v) ∗ F)) := by
  obtain ⟨Z, e, e'⟩ := numCells_kept S c
  rw [e', sepConj_assoc]
  exact MemWr.of_pts32 (entails_trans hP (Entails.of_eq (by rw [e, sepConj_assoc])))

theorem wkOK_kept {N : Nat} {w : WkSt} (h : WkOK N w) (v : BitVec 32) : WkOK N { w with kept := v } := ⟨h.len, h.nlen, h.turns, h.fresh⟩

theorem setKept_ok {c : NumSt} (h : NumOK c) (v : BitVec 32) : NumOK (setKept c v) := ⟨h.num, h.old, h.len, h.fresh, wkOK_kept h.wk v⟩

theorem Key.Memo.kept {Q : BitVec 64 → BitVec 32 → Prop} {N : Nat} {c : NumSt} (h : Key.Memo Q N c) (v : BitVec 32) : Key.Memo Q N (setKept c v) :=
  ⟨setKept_ok h.ok v, h.num, h.pos, h.first, h.second⟩

variable [XHost] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {S : BitVec 64} {c : NumSt}

theorem wpS_save (h14 : s.regs.r14.toBitVec = S) (hS : WrOK S 4096) (hP : P ⊢ NumCells S c ∗ F)
    (h : wpS rest Q E { s with regs := { s.regs with rax := ⟨c.wk.ents.setWidth 64⟩ } } (Satisfies (NumCells S (setKept c c.wk.ents) ∗ F))) :
    wpS (⸨prog|
      movl 3908(%r14), %eax
      movl %eax, 3912(%r14)⸩ ++ rest) Q E s (Satisfies P) := by
  subst h14
  simp only [List.cons_append, List.nil_append]
  refine X86WP.wpS_mov (X86WP.OpRdM.rm (X86WP.RdM.mem X86WP.AddrEq.base_disp (ents_rd hP) (RdOK.of_wr (hS.sub 3908 4 (by decide))))) X86WP.WrM.reg32 ?_
  xnorm
  refine X86WP.wpS_mov (X86WP.OpRdM.rm X86WP.RdM.reg32) (X86WP.WrM.mem X86WP.AddrEq.base_disp (kept_wr hP) (hS.sub 3912 4 (by decide))) ?_
  xnorm
  exact h

theorem wpS_giveBack (h14 : s.regs.r14.toBitVec = S) (hS : WrOK S 4096) (hP : P ⊢ NumCells S c ∗ F)
    (h : wpS rest Q E { s with regs := { s.regs with rcx := ⟨c.wk.kept.setWidth 64⟩ } } (Satisfies (NumCells S (setEnts c c.wk.kept) ∗ F))) :
    wpS (⸨prog|
      movl 3912(%r14), %ecx
      movl %ecx, 3908(%r14)⸩ ++ rest) Q E s (Satisfies P) := by
  subst h14
  simp only [List.cons_append, List.nil_append]
  refine X86WP.wpS_mov (X86WP.OpRdM.rm (X86WP.RdM.mem X86WP.AddrEq.base_disp (kept_rd hP) (RdOK.of_wr (hS.sub 3912 4 (by decide))))) X86WP.WrM.reg32 ?_
  xnorm
  refine X86WP.wpS_mov (X86WP.OpRdM.rm X86WP.RdM.reg32) (X86WP.WrM.mem X86WP.AddrEq.base_disp (ents_wr hP) (hS.sub 3908 4 (by decide))) ?_
  xnorm
  exact h

end ConLecheX86.F2.Prove.Walk.Wn
