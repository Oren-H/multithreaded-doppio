import ConLecheX86.Prove.F5.InstLiftGoRBvar

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F5.InstLift.Go

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift

/-! ## Helpers -/

macro "binR_af" : tactic => `(tactic| (repeat (first | exact il_af_base _ | refine il_af_cons ?_)))

variable [XHost]

/-! ## The regions -/

end ConLecheX86.Prove.F5.InstLift.Go
