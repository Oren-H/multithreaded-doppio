import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Closed.FkcC3M
import ConLecheX86.F2.Compose.Closed.env_find
import ConLecheX86.F2.Compose.Closed.st_mk_let
import ConLecheX86.F2.Compose.Closed.st_mk_proj
import ConLecheX86.F2.Compose.Closed.st_mk_bvar
import ConLecheX86.F2.Compose.Closed.walk_wrap
import ConLecheX86.F2.Compose.Closed.st_mk_sort
import ConLecheX86.F2.Compose.Bridge.SFitWholeM
import ConLecheX86.F2.Prove.F5c.LiftIlpXPlain
import ConLecheX86.F2.Prove.F5c.IlpXM
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Compose.Bridge.SFitWholeMText

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model (knotFuel Lim2)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F11 (TierI)

namespace ConLecheX86.F2.Compose.Closed.FkcC3MDis

theorem fkc_c3M_tier_dis (M : LMap) {Lb : Nat} (hM : M.Is Lb) {ro : Program}
    (ib_family_key_checks_field : ∀ [XHost] (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {k : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.ib_family_key_checks k → ∀ (c : Nat),
      (∀ (fe : ConLecheX86.Model.EnvV) (st : ConLecheX86.Model.Store) img (e : T.V.Env),
          T.V.envOK fe st img e →
            ∀ (n : ConLecheX86.Model.Handle) (ci : ConLecheX86.Model.CInfoH),
              ConLecheX86.Model.EnvV.findV st fe n = Option.some ci → (st.decodeE ci.cv.type).isSome = Bool.true) →
      ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find") →
      (∀ (mode : ConLeche.CheckMode),
          (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK T mode L c).Meets 0 (Kraken.Labels.label! "ib_family_telescope")) →
      (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L c).Meets 0 (Kraken.Labels.label! "inst_lparams") →
      (ConLecheX86.F2.Prove.F7.inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer") →
      (ConLecheX86.F2.Prove.F7.defeqC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "defeq") →
      (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T c).Meets 0 (Kraken.Labels.label! "inst1_m") →
      ∀ (nd : Nat), 96 + c ≤ nd →
        (ConLecheX86.F2.Prove.F11.Leaf.fkcC T nd).Meets 0 (Kraken.Labels.label! "ib_family_key_checks"))
    (found_types_of_withEnv : ∀ [XHost] (W : ConLecheX86.F2.Prove.F7.KView) {fe : ConLecheX86.Model.EnvV}
      {st : ConLecheX86.Model.Store} {img} {e : W.withEnv.Env},
      W.withEnv.envOK fe st img e →
        ∀ (n : ConLecheX86.Model.Handle) (ci : ConLecheX86.Model.CInfoH),
          ConLecheX86.Model.EnvV.findV st fe n = Option.some ci → (st.decodeE ci.cv.type).isSome = Bool.true)
    (st_mk_app_closed : ∀ [XHost] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k →
      ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (st_mk_fvar_closed : ∀ [XHost] {code ro : Program} [HostOf code ro],
      ConLecheX86.Text.Version37.fn.st_gen_fix <:+: code → ∀ {k : Nat},
        XInfixAt ConLecheX86.Text.Version37.fn.st_mk_fvar k →
          ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (famTele_c3M : ∀ (M : LMap) (V : Views) [XHost] [HostOf ConLecheX86.Text.Version37.code ro]
      (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) (nd : Nat),
      112 ≤ nd →
      (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K knotFuel).Meets 0 (Kraken.Labels.label! "whnf") →
      (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) (80 - 48)).Meets 0
        (Kraken.Labels.label! "st_mk_fvar") →
      (ConLecheX86.F2.Prove.F11.Leaf.inst1IK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) (80 - 48)).Meets 0
        (Kraken.Labels.label! "inst1_m") →
      (ConLecheX86.F2.Prove.F11.Leaf.mkSortK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 80).Meets 0
        (Kraken.Labels.label! "st_mk_sort") →
      (ConLecheX86.F2.Prove.F11.Leaf.mkPiK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 112).Meets 0
        (Kraken.Labels.label! "st_mk_pi") →
      (ConLecheX86.F2.Prove.F11.Leaf.absRangeK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 112).Meets 0
        (Kraken.Labels.label! "abs_range") →
      ∀ (mode : ConLeche.CheckMode),
        (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) mode L nd).Meets 0
          (Kraken.Labels.label! "ib_family_telescope"))
    (leafMkFVarIK_of_mkFVarCM : ∀ [XHost] (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
      (T : TierI), T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ {entry : Int64},
        ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 entry →
          ∀ (nd : Nat), (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T nd).Meets 0 entry)
    (PartC3_callees : ConLecheX86.F2.Compose.Closed.PartC3.Callees)
    [XHost] [HostOf ConLecheX86.Text.Version37.code ro]
    (V : Views) (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V)
    (hwh : (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K knotFuel).Meets 0 (Kraken.Labels.label! "whnf"))
    (hin : (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hdq : (ConLecheX86.F2.Prove.F7.defeqC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K knotFuel).Meets 0 (Kraken.Labels.label! "defeq")) :
    ∀ nd : Nat, 208 ≤ nd →
      (ConLecheX86.F2.Prove.F11.Leaf.fkcC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "ib_family_key_checks") :=
  ConLecheX86.F2.Compose.Closed.FkcC3M.fkc_c3M_tier M hM ib_family_key_checks_field found_types_of_withEnv
    ConLecheX86.F2.Compose.Closed.env_find_closed st_mk_app_closed
    ConLecheX86.F2.Compose.Closed.st_mk_let_closed ConLecheX86.F2.Compose.Closed.st_mk_proj_closed
    ConLecheX86.F2.Compose.Closed.st_mk_bvar_closed ConLecheX86.F2.Compose.Closed.walk_wrap_closed
    (by intro _ code ro _ hfix k hk
        exact st_mk_fvar_closed (code := code) (ro := ro) hfix hk)
    (by intro _ code ro _ hfix k hk
        exact ConLecheX86.F2.Compose.Closed.st_mk_sort_closed (code := code) (ro := ro) hfix hk)
    ConLecheX86.F2.Compose.Bridge.L38.inst1C_plainM_of_callees
    (by intro _ M _ Lw T hTV L _ hnd hn
        exact ConLecheX86.F2.Prove.F5c.Lift.IlpX.instLPXK_of_lpsFit
          (ConLecheX86.F2.Prove.F5c.Lift.IlpXM.instLPXK_of_native_dw M Lw T hTV L hnd hn))
    famTele_c3M leafMkFVarIK_of_mkFVarCM PartC3_callees V EL hwh hin hdq

end ConLecheX86.F2.Compose.Closed.FkcC3MDis
