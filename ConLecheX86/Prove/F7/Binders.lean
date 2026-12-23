import ConLecheX86.Prove.F7.QuickDefeq
import ConLecheX86.Prove.F7.KWalk
import AsmRead

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLeche

syntax "xcallB " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallB $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F7.wpS_callK _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

namespace ConLecheX86.Prove.F7.Binders

open ConLecheX86.Prove.F7.Arm

/-! ## The code (the text's blocks, in order) -/

/-! ## The model: the binder kind, `binderPairH?` on two nodes, the levels left -/

/-! ## Store facts -/

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-! ## The memory -/

/-! ## The ghost of the binder kind and the two bodies -/

/-! ## The cut table -/

/-! ## Helpers of the regions -/

macro "xany " h:ident : tactic => `(tactic| (have h0 := any_frame $h; repeat (first | exact h0 | replace h0 := any_absorb h0)))

/-! ## The regions -/

end ConLecheX86.Prove.F7.Binders
