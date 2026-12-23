import ConLecheX86.Prove.F11.Iota.PartsAtCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvRep EnvAcc ListAt)

namespace ConLecheX86.Prove.F11.Iota.PA243

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Iota.PA
open ConLecheX86.Prove.F11.Leaf (EnvLink LiveL LiveLs LiveNm u32s mkLParamK)
open ConLecheX86.Prove.F11.Leaf.ParamLevels (restRun restRun_step restRun_nil paramLevels_ok)

variable [XHost] (T : TierI) (L : EnvLink T.V)

local syntax "xcallKXp " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallKXp $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F11.Leaf.wpS_callKX _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxa ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

end ConLecheX86.Prove.F11.Iota.PA243
