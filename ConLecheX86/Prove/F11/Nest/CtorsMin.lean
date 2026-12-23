import ConLecheX86.Prove.F11.NestC
import ConLecheX86.Prove.F11.Nest.PosFileCode
import ConLecheX86.Prove.F11.Nest.FrameForms
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.NestState.CtorNfC
import ConLecheX86.Prove.F11.TierKeepW
import ConLecheX86.Prove.F11.FamForm
import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.Prove.F11.LeafForm
import ConLecheX86.Prove.F11.G2.Forms
import ConLecheX86.Prove.F5.SpineC
import ConLecheX86.Prove.F11.TierCall
import X86WP.Loop.Tactic
import ConLecheX86.Prove.F11.LeafCall
import ConLecheX86.Prove.F7.KArm
import ConLecheX86.Prove.F11.Leaf.FamKeyModel
import ConLecheX86.Prove.F11.RfvPolicy
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.Nest.NestLemmas

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.Prove.F11.Nest.CtorsRoot

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest
open ConLecheX86.Prove.F11.Nest.PosFileCode (fnIbNestCtors)

/-- `xcallIEm hc with y (frame := f)`: a call to an `ibEC` function (`wpS_callIE`; GroupCtors' `xcallIE`, the same
text). -/
local syntax "xcallIEm " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallIEm $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F11.wpS_callIE _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-- `xcallX hc with y (frame := f)`: a call to a function in the form `xa (rmC ..) p` (`Leaf.wpS_callKX`; FamKey's
local macro, the same text). -/
local syntax "xcallX " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallX $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F11.Leaf.wpS_callKX _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15
      ?hregs ?hxa ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

variable [XHost] (T : TierI)

namespace MinParts

/-! ## The LPS place of the call -/

/-! ## Small facts -/

/-! ## The model: the entry's steps up to the fuel's choice -/

section Model

variable {σ : Type} [IndCtx σ]

end Model

end MinParts

namespace Regions

open MinParts

end Regions

end ConLecheX86.Prove.F11.Nest.CtorsRoot
