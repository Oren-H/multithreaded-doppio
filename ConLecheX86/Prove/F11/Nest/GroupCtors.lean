import ConLecheX86.Prove.F11.Nest.Contracts
import ConLecheX86.Prove.F11.NestState
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Pilot.WordArrays
import X86WP.Heap.Region
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.F11.Nest.Contracts2
import ConLecheX86.Prove.F11.Nest.Code.IbNestGroup
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Nest.GroupCtorsP

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest
open ConLecheX86.Prove.F11.Nest.Code.IbNestGroup (code_ib_nest_group_ctors)

/-! ## Small facts -/

section
variable [XHost]

end

syntax "xcallIE " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallIE $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F11.wpS_callIE _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-! ## The cuts -/

variable [XHost] (T : TierI)

end ConLecheX86.Prove.F11.Nest.GroupCtorsP

namespace ConLecheX86.Prove.F11.Nest.Proof

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

variable [XHost]

end ConLecheX86.Prove.F11.Nest.Proof
