import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.F9.UcBridge
import ConLecheX86.F2.Prove.F11.StreamPre
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G2.IsRec
import ConLecheX86.F2.Prove.F11.Nest.ContKeyMeets
import ConLecheX86.F2.Prove.F11.Nest.InstTypeK
import ConLecheX86.F2.Prove.F11.MentionsAny
import ConLecheX86.F2.Compose.Bridge.MentAnyK
import ConLecheX86.F2.Prove.F11.Leaf.CtorResid
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevels
import ConLecheX86.F2.Compose.Bridge.MakerLeaf
import ConLecheX86.F2.Compose.Bridge.LeafMakersA
import ConLecheX86.F2.Compose.Bridge.MkProjK
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Compose.Bridge.B21
import ConLecheX86.F2.Compose.Bridge.B22
import ConLecheX86.F2.Prove.Store.MkLParam2
import ConLecheX86.F2.Prove.Store.MkLListMeets2
import ConLecheX86.F2.Prove.Store.GenMkFull2
import ConLecheX86.F2.Prove.F5.SpineText2
import ConLecheX86.F2.Prove.F11.StreamClosedK
import ConLecheX86.F2.Prove.F5.HasLooseBVar2
import ConLecheX86.F2.Compose.Bridge.B14
import ConLecheX86.F2.Prove.F9.LpLift
import ConLecheX86.Hand.Compose.LpuKept
import ConLecheX86.Hand.Prove.Lpu2.TopMeets
import ConLecheX86.F2.Compose.Bridge.B15
import ConLecheX86.F2.Prove.F9.CrHrunR
import ConLecheX86.Compose.Bridge.WalkFuelK
import ConLecheX86.F2.Compose.Bridge.KeptWholeView
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestN.Seeds
import ConLecheX86.F2.Prove.F11.NestState.KeyIn
import ConLecheX86.F2.Prove.F11.NestState.DsClosedKeep
import ConLecheX86.F2.Prove.F11.G0.FvarRange
import ConLecheX86.F2.Prove.F11.DepthTop
import ConLecheX86.F2.Compose.Bridge.KWofRm
import ConLecheX86.F2.Compose.Bridge.WalkFuelK
import ConLecheX86.F2.Compose.Bridge.EnvLinkW
import ConLecheX86.F2.Prove.F11.StreamPreText

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Prove.F11 (TierI)

namespace ConLecheX86.F2.Compose.Supply.StepStream

theorem supply_ib_rule_agree [XHost] (T : TierI)
    (hP : ∀ np : Nat, 128 ≤ np →
      (ConLecheX86.F2.Prove.F11.streamPreIC T np).Meets 0 (Kraken.Labels.label! "ib_stream_pre"))
    (hI : (ConLecheX86.F2.Prove.F7.inferC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
      (Kraken.Labels.label! "infer"))
    (hD : (ConLecheX86.F2.Prove.F7.defeqC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
      (Kraken.Labels.label! "defeq"))
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_stream_rules_check k) (nd : Nat)
    (hnd : 160 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.ruleAgreeIC T nd).Meets 0 (Kraken.Labels.label! "ib_rule_agree") :=
  ConLecheX86.F2.Prove.F11.StreamPre.ib_rule_agree_meets T hk nd 128 (hP 128 (Nat.le_refl 128)) hI hD (by omega)

end ConLecheX86.F2.Compose.Supply.StepStream
