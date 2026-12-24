import ConLecheX86.F2.Compose.FieldsF7
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.DefeqListBridge
import ConLecheX86.F2.Prove.F7.InstSpine
import ConLecheX86.F2.Prove.F7.PiResidual
import ConLecheX86.F2.Prove.F7.IotaIndexOk
import ConLecheX86.F2.Prove.F7.Offset
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.IotaCaseAt
import ConLecheX86.F2.Prove.F7.FormerSortLoop
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.Lvl.ZeronessMeets
import ConLecheX86.F2.Compose.Bridge.MakerKnotM
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.Compose.Supply.PartFields
import ConLecheX86.F2.Compose.Bridge.MkLParamRKM
import ConLecheX86.F2.Compose.Bridge.LvlSubstKM
import ConLecheX86.F2.Compose.Bridge.B11Lvl
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.F2.Prove.F7.KnotRefl
import ConLecheX86.F2.Prove.F7.CtxK
import ConLecheX86.F2.Prove.F7.FnzWalk
import ConLecheX86.F2.Prove.F7.FnzArms
import ConLecheX86.F2.Prove.Store.MkFVarFix2
import ConLecheX86.F2.Prove.Store.MkConstFix2
import ConLecheX86.F2.Prove.Store.GenFixCuts2
import ConLecheX86.F2.Prove.Store.GenMkLit2
import ConLecheX86.F2.Prove.Store.MkLSucc2
import ConLecheX86.F2.Prove.Store.MkLMax2
import ConLecheX86.F2.Prove.Store.MkLIMax2
import ConLecheX86.F2.Prove.Store.MkLParam2
import ConLecheX86.F2.Prove.Store.MkNStr2
import ConLecheX86.F2.Prove.Store.MkNNum2
import ConLecheX86.F2.Prove.Lvl.SubstGo
import ConLecheX86.F2.Prove.Lvl.SubstGoBin
import ConLecheX86.F2.Prove.Lvl.SubstWrap

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Compose
open_if_ns ConLecheX86.Compose

open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)

variable [XHost] (M : LMap) (V : Views)

def IotaRecOutM : Prop :=
  ∃ nd : Nat, nd ≤ 65536 ∧
    (F2.Prove.F5c.constTyAtK (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))).Meets 0 (Kraken.Labels.label! "const_ty_at") ∧
    (instLPK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) nd).Meets 0 (Kraken.Labels.label! "inst_lparams") ∧
    (instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nd).Meets 0 (Kraken.Labels.label! "inst_rev_range_m") ∧
    (ConLecheX86.F2.Prove.F7.IotaB.instSpineK (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nd).Meets 0 (Kraken.Labels.label! "inst_spine") ∧
    (lvlSubstK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) nd).Meets 0 (Kraken.Labels.label! "lvl_subst") ∧
    (ruleBodyAtK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) nd).Meets 0 (Kraken.Labels.label! "rule_body_at") ∧
    (mkLParamRK (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nd).Meets 0 (Kraken.Labels.label! "st_mk_lparam") ∧
    (∀ n, KnotBelow (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) V.Knot (n + 1) →
      (ConLecheX86.F2.Prove.F7.IotaB.defeqListK (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) V.Knot n).Meets 0 (Kraken.Labels.label! "defeq_list")) ∧
    (∀ n, KnotBelow (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) V.Knot (n + 1) →
      (ConLecheX86.F2.Prove.F7.IotaB.asksCaseAtK (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) V.Knot n).Meets 0 (Kraken.Labels.label! "asks_case_at")) ∧
    (∀ n, KnotBelow (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) V.Knot (n + 1) →
      (ConLecheX86.F2.Prove.F7.IotaB.iotaCertsFullK (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) V.Knot n).Meets 0 (Kraken.Labels.label! "iota_certs_full")) ∧
    (∀ n, KnotBelow (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) V.Knot (n + 1) →
      (ConLecheX86.F2.Prove.F7.IotaB.iotaIndexOkK (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) V.Knot n).Meets 0 (Kraken.Labels.label! "iota_index_ok")) ∧
    (∀ n, (lvlEquivC (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) n).Meets 0 (Kraken.Labels.label! "lvl_equiv"))

end ConLecheX86.F2.Compose
