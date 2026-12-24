import ConLecheX86.Plain.F2.Prove.F1.PsLines6Close
import ConLecheX86.Plain.F2.Prove.F1.PsLines6KlAll
import ConLecheX86.Plain.F2.Prove.F1.PsLines6KpAll
import ConLecheX86.Plain.F2.Prove.F1.PsLines6QlAll
import ConLecheX86.Plain.F2.Prove.F1.PsLines6QpAll

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.Canon

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- **THE LOOPS STAND**: from every way in every run reaches what the ways out reach. -/
theorem loop_stands {k : Nat} (hk : XInfixAt lcode k) : LoopStatement V W :=
  loops_of_lines hk (kl_line hk) (kp_line hk) (ql_line hk) (qp_line hk)

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
