import ConLecheX86.F2.Prove.Walk.WkFull
import ConLecheX86.F2.Prove.Walk.WnRule

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap SepProp
open X86WP (XHost)

namespace ConLecheX86.F2.Prove.Walk.Wn

variable [XHost] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {S : BitVec 64} {c : NumSt}

theorem wpS_entsKeep (h14 : s.regs.r14.toBitVec = S) (hS : WrOK S 4096) (hP : P ⊢ NumCells S c ∗ F)
    (h : wpS rest Q E { s with regs := { s.regs with rax := ⟨c.wk.ents.setWidth 64⟩ } } (Satisfies P)) :
    wpS (⸨prog| movl 3908(%r14), %eax⸩ ++ rest) Q E s (Satisfies P) := by
  subst h14
  have hrd := ents_rd hP
  have hok : RdOK (s.regs.r14.toBitVec + 3908#64) 4 := RdOK.of_wr (hS.sub 3908 4 (by decide))
  simp only [List.cons_append, List.nil_append]
  xstep 1
  exact h

theorem wpS_entsBack (h14 : s.regs.r14.toBitVec = S) (hS : WrOK S 4096) (hP : P ⊢ NumCells S c ∗ F)
    (h : wpS rest Q E s (Satisfies (NumCells S (setEnts c (s.regs.rcx.toBitVec.setWidth 32)) ∗ F))) :
    wpS (⸨prog| movl %ecx, 3908(%r14)⸩ ++ rest) Q E s (Satisfies P) := by
  subst h14
  obtain ⟨Z, e, e'⟩ := numCells_ents s.regs.r14.toBitVec c
  have hok : WrOK (s.regs.r14.toBitVec + 3908#64) 4 := hS.sub 3908 4 (by decide)
  rw [e'] at h
  rw [e] at hP
  simp only [List.cons_append, List.nil_append]
  refine ConLecheX86.F2.Prove.Kept.TagByte.wpS_front (A := ((s.regs.r14.toBitVec + 3908#64) ↦₃₂ c.wk.ents)) (F := Z ∗ F) (entails_trans hP (Entails.of_eq (by rw [sepConj_assoc]))) ?_
  xstep 1
  refine wpS_conseq (fun m hm => ?_) h
  xsep hm

end ConLecheX86.F2.Prove.Walk.Wn
