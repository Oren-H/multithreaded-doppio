import ConLecheX86.F2.Prove.Walk.WkFullAsk
import ConLecheX86.F2.Prove.Walk.KeyMemo

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap SepProp
open X86WP (XHost)

namespace ConLecheX86.F2.Prove.Walk.Wn

theorem Key.Memo.ents {Q : BitVec 64 → BitVec 32 → Prop} {N : Nat} {c : NumSt} (h : Key.Memo Q N c) (v : BitVec 32) : Key.Memo Q N (setEnts c v) :=
  ⟨setEnts_ok h.ok v, h.num, h.pos, h.first, h.second⟩

variable [XHost] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {S : BitVec 64} {c : NumSt}

theorem wpS_entsZero (h14 : s.regs.r14.toBitVec = S) (hS : WrOK S 4096) (hP : P ⊢ NumCells S c ∗ F)
    (h : wpS rest Q E s (Satisfies (NumCells S (setEnts c 0#32) ∗ F))) :
    wpS (⸨prog| movl $0, 3908(%r14)⸩ ++ rest) Q E s (Satisfies P) := by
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
