import ConLecheX86.F2.Prove.F11.Iota.PartsAt
import ConLecheX86.F2.Prove.F11.Iota.PartsAtPlp243
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F10.B3Read
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Lemmas
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFormerTy
import ConLecheX86.F2.Prove.F11.G4T.Common
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.PartsAtCode
import ConLecheX86.F2.Prove.F11.Iota.PartsAtCuts
import ConLecheX86.F2.Prove.F11.Iota.PartsAtDd
import ConLecheX86.F2.Prove.F11.Iota.PartsAtDdLemmas
import ConLecheX86.F2.Prove.F11.Iota.PartsAtForms
import ConLecheX86.F2.Prove.F11.Iota.PartsAtModel
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevels
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsCode
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.ProjLit
import ConLecheX86.F2.Prove.F7.ReduceProjC
import ConLecheX86.F2.Prove.F9.LpCuts
import ConLecheX86.F2.Prove.F9.LpShape
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.Iota.PartsAtText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.PA
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.PA

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink)

variable [XHost] (T : TierI) (L : EnvLink T.V)

/-- **`ib_iota_parts_at`** meets `iotaPartsAtL`. -/
theorem ib_iota_parts_at_meets_r2 {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_iota_parts_at k)
    (n0 n1 n2 n3 n4 n5 n6 n7 n8 : Nat)
    (hal : (allocKW T n0).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hll : (mkLListXK T L n1).Meets 0 (Kraken.Labels.label! "st_mk_llist"))
    (hlp : (ConLecheX86.F2.Prove.F11.Leaf.mkLParamK T n2).Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (hbv : (mkBVarK T n3).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (hilp : (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L n4).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hsp : (stripPisKW T n5).Meets 0 (Kraken.Labels.label! "ib_strip_pis"))
    (hil : (instLiftXK T L n6).Meets 0 (Kraken.Labels.label! "inst_lift"))
    (hsl : (spineLenK T n7).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (ConLecheX86.F2.Prove.F11.G2.spineFillG T n8).Meets 0 (Kraken.Labels.label! "spine_fill")) :
    (iotaPartsAtL T L (112 + max n0 (max n1 (max n2 (max n3 (max n4 (max n5 (max n6 (max n7 n8))))))))).Meets 0
      (Kraken.Labels.label! "ib_iota_parts_at") :=
  ib_iota_parts_at_meets_of T L hk n0 n3 n1 n2 n4 n5 n6 n7 n8 hal hll hbv hilp hsp hil hsl hsf
    (fun a R ra t g us A =>
      PA243.at_plp T L (F2.Prove.F11.Iota.IotaPartsAtB.code_eq_text ▸ hk) _ n1 n2
        (by omega) (by omega) hll hlp a R ra t g us A)

end ConLecheX86.F2.Prove.F11.Iota.PA
