import ConLecheX86.F2.Prove.Walk.WkFullAsk

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Loop SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Walk.Wn

variable [XHost] {rest : Program} {Q : MachineData → Prop} {s : MachineData} {P F : SepProp} {S : BitVec 64} {c : NumSt}

theorem wpS_fullAt {T : MachineState → Prop} (h14 : s.regs.r14.toBitVec = S) (hS : WrOK S 4096) (hP : P ⊢ NumCells S c ∗ F)
    (hfull : ∀ f, ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "wk_own_full") { s with status := f } (Satisfies P))
    (h : ∀ f, wpS rest Q (fun a s' => Runs a s' T) { s with status := f } (Satisfies P)) :
    wpS (⸨prog|
      cmpl $-1, 3908(%r14)
      jae wk_own_full⸩ ++ rest) Q (fun a s' => Runs a s' T) s (Satisfies P) := by
  subst h14
  have hrd := ents_rd hP
  have hok : RdOK (s.regs.r14.toBitVec + 3908#64) 4 := RdOK.of_wr (hS.sub 3908 4 (by decide))
  simp only [List.cons_append, List.nil_append]
  xstep 2
  · exact hfull _
  · exact h _

end ConLecheX86.F2.Prove.Walk.Wn
