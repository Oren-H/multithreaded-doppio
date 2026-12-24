import ConLecheX86.Prove.F0.GiveUp

open Kraken.X64

open X86WP X86WP.Mech

namespace ConLecheX86.Prove.Exit

variable [XHost]

/-- **A run stands at `cl_leave`**, `r14` and `r15` as at the call `t`, DF clear, `Kept t`. -/
def LeaveAt (t : MachineData) (a : Int64) (s : MachineData) : Prop :=
  a = Kraken.Labels.label! "cl_leave" ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

end ConLecheX86.Prove.Exit
