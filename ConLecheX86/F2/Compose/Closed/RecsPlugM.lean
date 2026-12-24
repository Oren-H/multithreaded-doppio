import ConLecheX86Text.Version26
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Closed.PartRecsM
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamRecTy
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.G4.RecsIC32283
import ConLecheX86.F2.Compose.Bridge.B13
import ConLecheX86.F2.Compose.Closed.PartESort
import ConLecheX86.F2.Compose.Bridge.KeptLbvM
import ConLecheX86.F2.Compose.Bridge.KeptWholeViewM
import ConLecheX86.F2.Compose.Closed.AllLpM
import ConLecheX86.F2.Prove.F9.F9ResolveM
import ConLecheX86.Hand.F2.Prove.F9.UnresK
import ConLecheX86.Hand.F2.Prove.F9.UcCodeRText
import ConLecheX86.F2.Compose.Supply.LitFlagsAt
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Compose.Bridge.KnotTieM
import ConLecheX86.Hand.Compose.PlacedLpu
import ConLecheX86.Hand.Compose.PlacedLpu2
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.F11.StreamRecTyText
import ConLecheX86.F2.Prove.F9.F9ResolveMText
import ConLecheX86.Hand.Compose.NamesFirstClosed

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model (Lim2)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Prove.View (WholeLaws)
open ConLecheX86.F2.Compose.TierM (tierOfMR theTierM_V_wholeR)
open ConLecheX86.F2.Prove.F11 (TierI streamPreIC ruleAgreeIC recTyIC rulesCheckIC openPisIC
  nestedOkIC32 recsCheckIC32)
open ConLecheX86.F2.Compose.Bridge.Kept (KeptKRel KeptLbv)
open ConLecheX86.F2.Prove.F9.Resolve (allLPDN constsResolveDC unresDC)

namespace ConLecheX86.F2.Compose.Closed.RecsPlugM

variable [XHost]

/-- **`hT` at the map**: `ib_rec_ty_check` meets `recTyIC (tierOfM M V) nd`, with `ib_stream_pre` from
`h_Part136` and `ib_open_pis` named. -/
theorem ib_rec_ty_check_tierOfM {ro : Program} [HostOf ConLecheX86.Text.Version26.code ro]
    (M : LMap) (V : Views)
    (h_Part136 : ∀ (M' : LMap) (V' : Views) (nd' : Nat), 128 ≤ nd' →
      ∀ {LK : Lim2} {K' : KeptKRel LK (tierOfMR M' V').V}, KeptLbv LK (tierOfMR M' V').V K' →
      (allLPDN (tierOfMR M' V') 96).Meets 0 (Kraken.Labels.label! "all_lparams_defined") →
      (constsResolveDC (tierOfMR M' V') 32).Meets 0 (Kraken.Labels.label! "consts_resolve") →
      (unresDC (tierOfMR M' V') 96).Meets 0 (Kraken.Labels.label! "unres_class") →
      (streamPreIC (tierOfMR M' V') nd').Meets 0 (Kraken.Labels.label! "ib_stream_pre"))
    {LK : Lim2} {K : KeptKRel LK (tierOfMR M V).V}
    (KL : KeptLbv LK (tierOfMR M V).V K)
    (hLP : (allLPDN (tierOfMR M V) 96).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hCR : (constsResolveDC (tierOfMR M V) 32).Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hUR : (unresDC (tierOfMR M V) 96).Meets 0 (Kraken.Labels.label! "unres_class"))
    (hOP : (openPisIC (tierOfMR M V) 80).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hW : (ConLecheX86.F2.Prove.F7.whnfC (tierOfMR M V).V (tierOfMR M V).K
      ConLecheX86.Prove.F7.fuelTop).Meets 0 (Kraken.Labels.label! "whnf"))
    (hI : (ConLecheX86.F2.Prove.F7.inferC (tierOfMR M V).V (tierOfMR M V).K
      ConLecheX86.Model.knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hD : (ConLecheX86.F2.Prove.F7.defeqC (tierOfMR M V).V (tierOfMR M V).K
      ConLecheX86.Model.knotFuel).Meets 0 (Kraken.Labels.label! "defeq"))
    (nd : Nat) (hnd : 192 ≤ nd) :
    (recTyIC (tierOfMR M V) nd).Meets 0 (Kraken.Labels.label! "ib_rec_ty_check") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Stream1_ib_rec_ty_check
  exact ConLecheX86.F2.Prove.F11.StreamRecTy.ib_rec_ty_check_meets (tierOfMR M V) hk 128 16 80 nd
    (h_Part136 M V 128 (Nat.le_refl 128) KL hLP hCR hUR)
    hI
    (ConLecheX86.F2.Compose.Bridge.B13.ensureSortKC_of_ensureSortC (Nat.le_refl 16)
      (ConLecheX86.F2.Compose.Closed.PartESort.ensure_sort_closed_c3 (ro := ro)
        (tierOfMR M V).V (tierOfMR M V).K ConLecheX86.Prove.F7.fuelTop hW))
    hOP hD ⟨by omega, by omega, by omega⟩

/-- **`hR` at the map**: `ib_stream_rules_check` meets `rulesCheckIC (tierOfM M V) nd`, through `h_Part280` over `h_Part250` with `hP` from `h_Part136`. -/
theorem ib_stream_rules_check_tierOfM {ro : Program} [HostOf ConLecheX86.Text.Version26.code ro]
    (M : LMap) (V : Views)
    (h_Part136 : ∀ (M' : LMap) (V' : Views) (nd' : Nat), 128 ≤ nd' →
      ∀ {LK : Lim2} {K' : KeptKRel LK (tierOfMR M' V').V}, KeptLbv LK (tierOfMR M' V').V K' →
      (allLPDN (tierOfMR M' V') 96).Meets 0 (Kraken.Labels.label! "all_lparams_defined") →
      (constsResolveDC (tierOfMR M' V') 32).Meets 0 (Kraken.Labels.label! "consts_resolve") →
      (unresDC (tierOfMR M' V') 96).Meets 0 (Kraken.Labels.label! "unres_class") →
      (streamPreIC (tierOfMR M' V') nd').Meets 0 (Kraken.Labels.label! "ib_stream_pre"))
    (h_Part280 : ∀ (T : TierI) (na nd' : Nat),
      (ruleAgreeIC T na).Meets 0 (Kraken.Labels.label! "ib_rule_agree") →
      (80 ≤ nd' ∧ na + 64 ≤ nd') →
      (rulesCheckIC T nd').Meets 0 (Kraken.Labels.label! "ib_stream_rules_check"))
    (h_Part250 : ∀ (T : TierI),
      (∀ np : Nat, 128 ≤ np → (streamPreIC T np).Meets 0 (Kraken.Labels.label! "ib_stream_pre")) →
      (ConLecheX86.F2.Prove.F7.inferC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "infer") →
      (ConLecheX86.F2.Prove.F7.defeqC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "defeq") →
      ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_stream_rules_check k → ∀ (nd' : Nat), 160 ≤ nd' →
      (ruleAgreeIC T nd').Meets 0 (Kraken.Labels.label! "ib_rule_agree"))
    {LK : Lim2} {K : KeptKRel LK (tierOfMR M V).V}
    (KL : KeptLbv LK (tierOfMR M V).V K)
    (hLP : (allLPDN (tierOfMR M V) 96).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hCR : (constsResolveDC (tierOfMR M V) 32).Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hUR : (unresDC (tierOfMR M V) 96).Meets 0 (Kraken.Labels.label! "unres_class"))
    (hI : (ConLecheX86.F2.Prove.F7.inferC (tierOfMR M V).V (tierOfMR M V).K
      ConLecheX86.Model.knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hD : (ConLecheX86.F2.Prove.F7.defeqC (tierOfMR M V).V (tierOfMR M V).K
      ConLecheX86.Model.knotFuel).Meets 0 (Kraken.Labels.label! "defeq"))
    (nd : Nat) (hnd : 224 ≤ nd) :
    (rulesCheckIC (tierOfMR M V) nd).Meets 0 (Kraken.Labels.label! "ib_stream_rules_check") := by
  obtain ⟨_, h_rc⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Stream1_ib_stream_rules_check
  have hA : (ruleAgreeIC (tierOfMR M V) 160).Meets 0 (Kraken.Labels.label! "ib_rule_agree") :=
    h_Part250 (tierOfMR M V) (fun np hnp => h_Part136 M V np hnp KL hLP hCR hUR) hI hD h_rc 160 (Nat.le_refl 160)
  exact h_Part280 (tierOfMR M V) 160 nd hA ⟨by omega, by omega⟩

theorem ib_stream_recs_check32_plugM {ro : Program} [HostOf ConLecheX86.Text.Version26.code ro]
    (M : LMap) (V : Views)
    (h_Part136 : ∀ (M' : LMap) (V' : Views) (nd' : Nat), 128 ≤ nd' →
      ∀ {LK : Lim2} {K' : KeptKRel LK (tierOfMR M' V').V}, KeptLbv LK (tierOfMR M' V').V K' →
      (allLPDN (tierOfMR M' V') 96).Meets 0 (Kraken.Labels.label! "all_lparams_defined") →
      (constsResolveDC (tierOfMR M' V') 32).Meets 0 (Kraken.Labels.label! "consts_resolve") →
      (unresDC (tierOfMR M' V') 96).Meets 0 (Kraken.Labels.label! "unres_class") →
      (streamPreIC (tierOfMR M' V') nd').Meets 0 (Kraken.Labels.label! "ib_stream_pre"))
    (h_PartNested : ∀ (M' : LMap) (V' : Views),
      (ConLecheX86.F2.Prove.F11.Leaf.absRangeK (tierOfMR M' V') 16).Meets 0 (Kraken.Labels.label! "abs_range") →
      ∀ (nd' : Nat), 128 ≤ nd' →
      (nestedOkIC32 (tierOfMR M' V') ConLecheX86.Prove.F11.fireFR32 nd').Meets 0
        (Kraken.Labels.label! "ib_stream_nested_ok"))
    (h_Part280 : ∀ (T : TierI) (na nd' : Nat),
      (ruleAgreeIC T na).Meets 0 (Kraken.Labels.label! "ib_rule_agree") →
      (80 ≤ nd' ∧ na + 64 ≤ nd') →
      (rulesCheckIC T nd').Meets 0 (Kraken.Labels.label! "ib_stream_rules_check"))
    (h_Part250 : ∀ (T : TierI),
      (∀ np : Nat, 128 ≤ np → (streamPreIC T np).Meets 0 (Kraken.Labels.label! "ib_stream_pre")) →
      (ConLecheX86.F2.Prove.F7.inferC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "infer") →
      (ConLecheX86.F2.Prove.F7.defeqC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "defeq") →
      ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_stream_rules_check k → ∀ (nd' : Nat), 160 ≤ nd' →
      (ruleAgreeIC T nd').Meets 0 (Kraken.Labels.label! "ib_rule_agree"))
    (har : (ConLecheX86.F2.Prove.F11.Leaf.absRangeK (tierOfMR M V) 16).Meets 0 (Kraken.Labels.label! "abs_range"))
    {LK : Lim2} {K : KeptKRel LK (tierOfMR M V).V}
    (KL : KeptLbv LK (tierOfMR M V).V K)
    (hLP : (allLPDN (tierOfMR M V) 96).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hCR : (constsResolveDC (tierOfMR M V) 32).Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hUR : (unresDC (tierOfMR M V) 96).Meets 0 (Kraken.Labels.label! "unres_class"))
    (hOP : (openPisIC (tierOfMR M V) 80).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hW : (ConLecheX86.F2.Prove.F7.whnfC (tierOfMR M V).V (tierOfMR M V).K
      ConLecheX86.Prove.F7.fuelTop).Meets 0 (Kraken.Labels.label! "whnf"))
    (hI : (ConLecheX86.F2.Prove.F7.inferC (tierOfMR M V).V (tierOfMR M V).K
      ConLecheX86.Model.knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hD : (ConLecheX86.F2.Prove.F7.defeqC (tierOfMR M V).V (tierOfMR M V).K
      ConLecheX86.Model.knotFuel).Meets 0 (Kraken.Labels.label! "defeq"))
    (nd : Nat) (hnd : 288 ≤ nd) :
    (recsCheckIC32 (tierOfMR M V) ConLecheX86.Prove.F11.fireFR32 nd).Meets 0
      (Kraken.Labels.label! "ib_stream_recs_check") :=
  ConLecheX86.F2.Compose.Closed.PartRecsM.ib_stream_recs_check32_atM (ro := ro) M V
    (h_PartNested M V har 128 (Nat.le_refl 128))
    (ib_rec_ty_check_tierOfM (ro := ro) M V h_Part136 KL hLP hCR hUR hOP hW hI hD 192 (Nat.le_refl 192))
    (ib_stream_rules_check_tierOfM (ro := ro) M V h_Part136 h_Part280 h_Part250 KL hLP hCR hUR hI hD 224
      (Nat.le_refl 224))
    nd hnd

theorem ib_stream_recs_check32_closedM {ro : Program} [HostOf ConLecheX86.Text.Version26.code ro]
    (M : LMap) (V : Views)
    (h_Part136 : ∀ (M' : LMap) (V' : Views) (nd' : Nat), 128 ≤ nd' →
      ∀ {LK : Lim2} {K' : KeptKRel LK (tierOfMR M' V').V}, KeptLbv LK (tierOfMR M' V').V K' →
      (allLPDN (tierOfMR M' V') 96).Meets 0 (Kraken.Labels.label! "all_lparams_defined") →
      (constsResolveDC (tierOfMR M' V') 32).Meets 0 (Kraken.Labels.label! "consts_resolve") →
      (unresDC (tierOfMR M' V') 96).Meets 0 (Kraken.Labels.label! "unres_class") →
      (streamPreIC (tierOfMR M' V') nd').Meets 0 (Kraken.Labels.label! "ib_stream_pre"))
    (h_PartNested : ∀ (M' : LMap) (V' : Views),
      (ConLecheX86.F2.Prove.F11.Leaf.absRangeK (tierOfMR M' V') 16).Meets 0 (Kraken.Labels.label! "abs_range") →
      ∀ (nd' : Nat), 128 ≤ nd' →
      (nestedOkIC32 (tierOfMR M' V') ConLecheX86.Prove.F11.fireFR32 nd').Meets 0
        (Kraken.Labels.label! "ib_stream_nested_ok"))
    (h_Part280 : ∀ (T : TierI) (na nd' : Nat),
      (ruleAgreeIC T na).Meets 0 (Kraken.Labels.label! "ib_rule_agree") →
      (80 ≤ nd' ∧ na + 64 ≤ nd') →
      (rulesCheckIC T nd').Meets 0 (Kraken.Labels.label! "ib_stream_rules_check"))
    (h_Part250 : ∀ (T : TierI),
      (∀ np : Nat, 128 ≤ np → (streamPreIC T np).Meets 0 (Kraken.Labels.label! "ib_stream_pre")) →
      (ConLecheX86.F2.Prove.F7.inferC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "infer") →
      (ConLecheX86.F2.Prove.F7.defeqC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "defeq") →
      ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_stream_rules_check k → ∀ (nd' : Nat), 160 ≤ nd' →
      (ruleAgreeIC T nd').Meets 0 (Kraken.Labels.label! "ib_rule_agree"))
    (h_Part185 : ∀ (M' : LMap) {L2 : Lim2} (L : WholeLaws L2) (T : TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M' L → ∀ {nd' : Nat}, 80 ≤ nd' →
      ∀ {k_op k_mf k_il k_rm k_app k_lam k_pi k_bv k_let k_pj k_ww : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_open_pis k_op →
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_fvar k_mf →
      XInfixAt ConLecheX86.Text.F2.fn.inst_list k_il →
      XInfixAt ConLecheX86.Text.Version26.fn.inst_rev_m k_rm →
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_app k_app →
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lam k_lam →
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_pi k_pi →
      XInfixAt ConLecheX86.Text.F2.fn.st_mk_bvar k_bv →
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_let k_let →
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_proj k_pj →
      XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_ww →
      (openPisIC T nd').Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (har : (ConLecheX86.F2.Prove.F11.Leaf.absRangeK (tierOfMR M V) 16).Meets 0 (Kraken.Labels.label! "abs_range"))
    {LK : Lim2} {K : KeptKRel LK (tierOfMR M V).V}
    (KL : KeptLbv LK (tierOfMR M V).V K)
    (hLP : (allLPDN (tierOfMR M V) 96).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hCR : (constsResolveDC (tierOfMR M V) 32).Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hUR : (unresDC (tierOfMR M V) 96).Meets 0 (Kraken.Labels.label! "unres_class"))
    (hW : (ConLecheX86.F2.Prove.F7.whnfC (tierOfMR M V).V (tierOfMR M V).K
      ConLecheX86.Prove.F7.fuelTop).Meets 0 (Kraken.Labels.label! "whnf"))
    (hI : (ConLecheX86.F2.Prove.F7.inferC (tierOfMR M V).V (tierOfMR M V).K
      ConLecheX86.Model.knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hD : (ConLecheX86.F2.Prove.F7.defeqC (tierOfMR M V).V (tierOfMR M V).K
      ConLecheX86.Model.knotFuel).Meets 0 (Kraken.Labels.label! "defeq"))
    (nd : Nat) (hnd : 288 ≤ nd) :
    (recsCheckIC32 (tierOfMR M V) ConLecheX86.Prove.F11.fireFR32 nd).Meets 0
      (Kraken.Labels.label! "ib_stream_recs_check") := by
  obtain ⟨_, h_op⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_open_pis
  obtain ⟨_, h_mf⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_fvar
  obtain ⟨_, h_il⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_inst_list
  obtain ⟨_, h_rm⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_inst_rev_m
  obtain ⟨_, h_app⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_app
  obtain ⟨_, h_lam⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_lam
  obtain ⟨_, h_pi⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_pi
  obtain ⟨_, h_bv⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_bvar
  obtain ⟨_, h_let⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_let
  obtain ⟨_, h_pj⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_proj
  obtain ⟨_, h_ww⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
  exact ib_stream_recs_check32_plugM (ro := ro) M V h_Part136 h_PartNested h_Part280 h_Part250 har KL hLP hCR hUR
    (h_Part185 M V.WL (tierOfMR M V) (theTierM_V_wholeR M V.WL) (nd' := 80) (Nat.le_refl 80)
      h_op h_mf h_il h_rm h_app h_lam h_pi h_bv h_let h_pj h_ww)
    hW hI hD nd hnd

theorem ib_stream_recs_check32_knotM {ro : Program} [HostOf ConLecheX86.Text.Version26.code ro]
    (M : LMap) (V : Views)
    (h_Part136 : ∀ (M' : LMap) (V' : Views) (nd' : Nat), 128 ≤ nd' →
      ∀ {LK : Lim2} {K' : KeptKRel LK (tierOfMR M' V').V}, KeptLbv LK (tierOfMR M' V').V K' →
      (allLPDN (tierOfMR M' V') 96).Meets 0 (Kraken.Labels.label! "all_lparams_defined") →
      (constsResolveDC (tierOfMR M' V') 32).Meets 0 (Kraken.Labels.label! "consts_resolve") →
      (unresDC (tierOfMR M' V') 96).Meets 0 (Kraken.Labels.label! "unres_class") →
      (streamPreIC (tierOfMR M' V') nd').Meets 0 (Kraken.Labels.label! "ib_stream_pre"))
    (h_PartNested : ∀ (M' : LMap) (V' : Views),
      (ConLecheX86.F2.Prove.F11.Leaf.absRangeK (tierOfMR M' V') 16).Meets 0 (Kraken.Labels.label! "abs_range") →
      ∀ (nd' : Nat), 128 ≤ nd' →
      (nestedOkIC32 (tierOfMR M' V') ConLecheX86.Prove.F11.fireFR32 nd').Meets 0
        (Kraken.Labels.label! "ib_stream_nested_ok"))
    (h_Part280 : ∀ (T : TierI) (na nd' : Nat),
      (ruleAgreeIC T na).Meets 0 (Kraken.Labels.label! "ib_rule_agree") →
      (80 ≤ nd' ∧ na + 64 ≤ nd') →
      (rulesCheckIC T nd').Meets 0 (Kraken.Labels.label! "ib_stream_rules_check"))
    (h_Part250 : ∀ (T : TierI),
      (∀ np : Nat, 128 ≤ np → (streamPreIC T np).Meets 0 (Kraken.Labels.label! "ib_stream_pre")) →
      (ConLecheX86.F2.Prove.F7.inferC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "infer") →
      (ConLecheX86.F2.Prove.F7.defeqC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "defeq") →
      ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_stream_rules_check k → ∀ (nd' : Nat), 160 ≤ nd' →
      (ruleAgreeIC T nd').Meets 0 (Kraken.Labels.label! "ib_rule_agree"))
    (h_Part185 : ∀ (M' : LMap) {L2 : Lim2} (L : WholeLaws L2) (T : TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M' L → ∀ {nd' : Nat}, 80 ≤ nd' →
      ∀ {k_op k_mf k_il k_rm k_app k_lam k_pi k_bv k_let k_pj k_ww : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_open_pis k_op →
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_fvar k_mf →
      XInfixAt ConLecheX86.Text.F2.fn.inst_list k_il →
      XInfixAt ConLecheX86.Text.Version26.fn.inst_rev_m k_rm →
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_app k_app →
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lam k_lam →
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_pi k_pi →
      XInfixAt ConLecheX86.Text.F2.fn.st_mk_bvar k_bv →
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_let k_let →
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_proj k_pj →
      XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_ww →
      (openPisIC T nd').Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (har : (ConLecheX86.F2.Prove.F11.Leaf.absRangeK (tierOfMR M V) 16).Meets 0 (Kraken.Labels.label! "abs_range"))
    (hW : (ConLecheX86.F2.Prove.F7.whnfC (tierOfMR M V).V (tierOfMR M V).K
      ConLecheX86.Prove.F7.fuelTop).Meets 0 (Kraken.Labels.label! "whnf"))
    (hI : (ConLecheX86.F2.Prove.F7.inferC (tierOfMR M V).V (tierOfMR M V).K
      ConLecheX86.Model.knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hD : (ConLecheX86.F2.Prove.F7.defeqC (tierOfMR M V).V (tierOfMR M V).K
      ConLecheX86.Model.knotFuel).Meets 0 (Kraken.Labels.label! "defeq"))
    (nd : Nat) (hnd : 288 ≤ nd) :
    (recsCheckIC32 (tierOfMR M V) ConLecheX86.Prove.F11.fireFR32 nd).Meets 0
      (Kraken.Labels.label! "ib_stream_recs_check") := by
  obtain ⟨_, hk_lp⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_G9c1_all_lparams_defined
  obtain ⟨_, hk_cr⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_G9c1_consts_resolve
  obtain ⟨_, hk_ef⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_G6a1_env_find
  obtain ⟨_, hk_ww⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
  obtain ⟨_, hk_uc⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_unres_class
  have hw : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap") :=
    ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_fn hk_ww
  exact ib_stream_recs_check32_closedM (ro := ro) M V h_Part136 h_PartNested h_Part280 h_Part250 h_Part185 har
    (K := ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL)
    (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptLbvM M V.WL)
    (ConLecheX86.F2.Compose.Closed.OfM.all_lparams_defined_closedM (code := ConLecheX86.Text.Version26.code)
      (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap ConLecheX86.Hand.Compose.PlacedLpu.inf3_lpu ConLecheX86.Hand.Compose.PlacedLpu2.inf3_lpu2
      (tierOfMR M V) M 96 (Nat.le_refl 96) V.WL (theTierM_V_wholeR M V.WL) hk_lp
      (ConLecheX86.Hand.Compose.NamesFirstClosed.names_first_at (ro := ro)))
    (ConLecheX86.F2.Prove.F9.CrHrunM.consts_resolve_meets_resKM M (tierOfMR M V)
      (ConLecheX86.F2.Prove.F9.UcM.ucLinkOfWholeM M V.WL) (Nat.le_refl 32) V.WL
      (theTierM_V_wholeR M V.WL) hk_cr hk_ef
      (ConLecheX86.F2.Compose.Supply.LitFlagsAt.lit_stored_at (ro := ro)) hw)
    (ConLecheX86.F2.Prove.F9.Uc.unres_class_meets_viewM (tierOfMR M V) M (Nat.le_refl 96) V.WL
      (theTierM_V_wholeR M V.WL) (by rw [ConLecheX86.F2.Prove.F9.UcCodeR.code_eq_text]; exact hk_uc)
      (ConLecheX86.F2.Compose.Supply.LitFlagsAt.lit_ok_at (ro := ro) 2) hw)
    hW hI hD nd hnd

end ConLecheX86.F2.Compose.Closed.RecsPlugM
