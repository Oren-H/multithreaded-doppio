import ConLecheX86.Prove.F11.DmatchRecords
import ConLecheX86.Prove.F11.DmatchLvls
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DmatchSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

namespace TargetParamsDefeq

open_if_ns ConLecheX86.Prove.F11.TargetParamsDefeq
variable [XHost]

/-- The model: M4b's `targetParamsDefEq` at `T.I`, at its one caller's arguments. -/
noncomputable def model (T : TierI) (a : ConLecheX86.Prove.F11.TargetParamsDefeq.Args) (fe : EnvV) : RM Bool :=
  @targetParamsDefEqF2 RState T.I a.mode fe (a.M.pfvs.length + a.p.k) a.p.memberNames a.lv (IbList.hs a.hv)
    a.M.pfvs a.M.ds a.eds

noncomputable def tpdC (T : TierI) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.TargetParamsDefeq.Args) := ibC T (ConLecheX86.Prove.F11.TargetParamsDefeq.sig nd) (model T)

end TargetParamsDefeq

namespace TargetClassMatch

open_if_ns ConLecheX86.Prove.F11.TargetClassMatch

variable [XHost]

noncomputable def model (T : TierI) (a : ConLecheX86.Prove.F11.TargetClassMatch.Args) (fe : EnvV) : RM Bool :=
  @targetClassMatchF2 RState T.I a.mode fe a.p a.fts a.M.pfvs a.M.lvls a.M.ds a.lvls a.eds

noncomputable def tcmC (T : TierI) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.TargetClassMatch.Args) :=
  ibC T (ConLecheX86.Prove.F11.TargetClassMatch.sig nd) (model T)

end TargetClassMatch

end ConLecheX86.F2.Prove.F11
