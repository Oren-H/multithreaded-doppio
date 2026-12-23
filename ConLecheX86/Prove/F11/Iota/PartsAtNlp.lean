import ConLecheX86.Prove.F11.Iota.PartsAtCuts
import ConLecheX86.Prove.F7.ReduceProj
import ConLecheX86.Prove.F11.KCallO

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvRep EnvAcc CRecAt CRecOK)

namespace ConLecheX86.Prove.F11.Iota.PA

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Leaf (EnvLink LiveLs u32s instLPXK ILA KsLoc ilpSig)

variable [XHost] (T : TierI) (L : EnvLink T.V)

/-- `xcallKXa hc with y (frame := f)`: a call to a callee in the form `Leaf.xa (rmC ..) p`; the extra goal `?hxa` is the entry condition. -/
local syntax "xcallKXa " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallKXa $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F11.Leaf.wpS_callKX _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxa ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

end ConLecheX86.Prove.F11.Iota.PA
