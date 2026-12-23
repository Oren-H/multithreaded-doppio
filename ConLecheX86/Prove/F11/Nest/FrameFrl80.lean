import ConLecheX86.Prove.F11.NestC
import ConLecheX86.Prove.F11.Nest.Contracts2
import ConLecheX86.Prove.F11.Nest.PosFileCode
import ConLecheX86.Prove.F11.FamForm
import ConLecheX86.Prove.F11.LeafForm
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.Leaf.CloseTele
import ConLecheX86.Prove.F11.Nest.FrameForms
import ConLecheX86.Prove.F11.Nest.NestLemmas
import X86WP.Loop.Tactic
import X86WP.Heap.LendContract
import ConLecheX86.Prove.F11.RoomTile
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F11.TierLend
import ConLecheX86.Prove.F11.NestN.NctxRoom
import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F7.EnvKView
import ConLecheX86.Prove.F11.G0.PiBinders

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.Prove.F11.Nest.Frame

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest
open ConLecheX86.Prove.F11.Nest.PosFileCode (fnIbNestFrame)

section Helpers80

variable [XHost]

end Helpers80

section Model80

variable [XHost] (T : TierI)

end Model80

section Seg80

variable [XHost]

end Seg80

syntax "xcallIE80 " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallIE80 $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F11.wpS_callIE _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

section Regions80

variable [XHost] (T : TierI) (c : Nat)

variable (nd f : Nat)

end Regions80

end ConLecheX86.Prove.F11.Nest.Frame
