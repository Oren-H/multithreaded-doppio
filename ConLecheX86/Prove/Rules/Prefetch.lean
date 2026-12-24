import X86WP.Loop.Cuts
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace ConLecheX86.Prove.Rules

variable [XHost]

/-- **A prefetch is a step that changes nothing**, at any address. -/
@[xrule] theorem wpS_prefetch {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M : DataMem → Prop} {asz w : Width} {hint : PrefetchLevel} {src : AddrExpr}
    (h : wpS rest Q E s M) : wpS (.instr (.regular asz w (.prefetch hint src)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  exact Or.inl ⟨trivial, h m hm⟩

/-- The stepper takes the forms the texts would use, between two other steps, and leaves no goal about the address. -/
example (s : MachineData) (M : DataMem → Prop) (E : Int64 → MachineData → Prop) :
    wpS ⸨prog|
      movq %rdi, %rax
      prefetcht0 (%r15,%rax,4)
      prefetchnta 64(%rsi)
      movq %rax, %rcx⸩ (fun s' => s'.regs.rcx = s.regs.rdi) E s M := by
  xstep
  xstep
  xstep
  xstep
  exact wpS_nil (fun _ _ => rfl)

end ConLecheX86.Prove.Rules
