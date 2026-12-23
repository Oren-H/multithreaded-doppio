import ConLecheX86.Prove.Walk.LiftGoEnds
import ConLecheX86.Prove.Walk.LiftGoModel

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.Walk.LiftGo
open ConLecheX86.Prove.Walk

/-- Every remainder of the memory gives way to `anyHeap ∗ R`. -/
macro "xaf2" : tactic => `(tactic| ((repeat refine af_cons ?_); exact af_base _))

variable [XHost]

end ConLecheX86.Prove.Walk.LiftGo
