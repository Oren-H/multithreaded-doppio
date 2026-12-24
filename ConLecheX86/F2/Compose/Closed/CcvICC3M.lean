import ConLecheX86.F2.Compose.Supply.UnresAt
import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Supply.CcvICM
import ConLecheX86.F2.Compose.Supply.CcvEM
import ConLecheX86.F2.Compose.Supply.NamesConstsAt
import ConLecheX86.F2.Compose.Supply.LitFlagsAt
import ConLecheX86.F2.Compose.Closed.HmeqWalkM
import ConLecheX86.F2.Compose.Bridge.KeptLbvM
import ConLecheX86.F2.Compose.Bridge.KeptWholeViewM
import ConLecheX86.F2.Compose.Bridge.LbvViewOf
import ConLecheX86.F2.Compose.Bridge.EnvFindKnot
import ConLecheX86.F2.Compose.Bridge.EnvLinkW
import ConLecheX86.F2.Compose.Bridge.CcvEight158b
import ConLecheX86.F2.Compose.Bridge.CcvResolveAt
import ConLecheX86.F2.Compose.Supply.CcvAllCap
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Prove.F9.F9ResolveM
import ConLecheX86.F2.Prove.F9.CrHrunR
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.F5.HasLooseBVarStated2
import ConLecheX86.F2.Prove.View.HView
import ConLecheX86.F2.Prove.F11.CcvEight158
import ConLecheX86.F2.Compose.Bridge.CcvAllLP278M
import ConLecheX86.F2.Compose.Bridge.CcvLitShape107M
import ConLecheX86.F2.Compose.Bridge.LpsTier
import ConLecheX86.F2.Compose.Bridge.WalkFitM
import ConLecheX86.Hand.Prove.Lpu2.TopMeets
import ConLecheX86.Hand.Compose.PlacedLpu
import ConLecheX86.Hand.Compose.PlacedLpu2
import ConLecheX86Text.F2
import ConLecheX86.Hand.F2.Prove.F9.UcLinkWholeR
import ConLecheX86.Hand.F2.Prove.F9.UcCodeRText
import ConLecheX86.Hand.F2.Prove.Kept.ResMarkMeets
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Prove.F11.CcvEight158R
import ConLecheX86.F2.Compose.Bridge.LpsTierText
import ConLecheX86.F2.Compose.Supply.NamesFirstAt
import ConLecheX86.Hand.Compose.NamesFirstClosed
import ConLecheX86.F2.Compose.Supply.ZeroWordsText
import ConLecheX86.F2.Compose.Supply.BlockWalks

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F9.Arms (CcvI ccvNeed calleeNeed)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Closed.CcvICC3M

theorem ccvIC_tierM_c3_ro {ro : Program} [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    {nc : Nat} (hnc : ccvNeed ≤ nc)
    (hLS : ∀ cap, (CcvI.litShapeW (ConLecheX86.F2.Compose.Supply.CcvICM.theCcvM M L cap)).Meets 0
      (Kraken.Labels.label! "lit_shape_ok"))
    (hND : ∀ cap, (CcvI.lpsNodupW (ConLecheX86.F2.Compose.Supply.CcvICM.theCcvM M L cap)).Meets 0
      (Kraken.Labels.label! "lps_nodup"))
    (hFi : ∀ cap, (CcvI.namesFirstWR (ConLecheX86.F2.Compose.Supply.CcvICM.theCcvM M L cap)).Meets 0
      (Kraken.Labels.label! "names_first"))
    (hN : ∀ cap, (CcvI.namesConstsWR (ConLecheX86.F2.Compose.Supply.CcvICM.theCcvM M L cap)).Meets 0
      (Kraken.Labels.label! "names_consts"))
    (hA : ∀ cap, (CcvI.allLPW (ConLecheX86.F2.Compose.Supply.CcvICM.theCcvM M L cap)).Meets 0
      (Kraken.Labels.label! "all_lparams_defined"))
    (c_infer : (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.theTierMR M L).V (ConLecheX86.F2.Compose.TierM.theTierMR M L).K ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "infer"))
    (c_ensure_sort : (ConLecheX86.F2.Prove.F9.ESort.ensureSortC (ConLecheX86.F2.Compose.TierM.theTierMR M L).V (ConLecheX86.F2.Compose.TierM.theTierMR M L).K
      ConLecheX86.Prove.F7.fuelTop).Meets 0 (Kraken.Labels.label! "ensure_sort")) :
    (ConLecheX86.F2.Prove.F11.ccvIC (ConLecheX86.F2.Compose.TierM.theTierMR M L) nc).Meets 0
      (Kraken.Labels.label! "check_constant_val") := by
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_G9a1_check_constant_val
  obtain ⟨_, p_ef⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_G6a1_env_find
  obtain ⟨_, p_hl⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_has_loose_bvar
  obtain ⟨_, p_cr⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_G9c1_consts_resolve
  obtain ⟨_, p_uc⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_G9c1_unres_class
  obtain ⟨_, p_ww⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
  obtain ⟨_, p_rw⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_res_mark
  exact ConLecheX86.F2.Compose.Supply.CcvICM.ccvIC_tier_of_eightM M L hnc hk
    (fun cap => ConLecheX86.F2.Prove.F11.envFindW_of_envFindKR
      (ConLecheX86.F2.Compose.TierM.theTierMR M L) (ConLecheX86.F2.Compose.Tier.theColdM3 L2) _
      (ConLecheX86.F2.Compose.Supply.CcvEM.ccvFactsM M L) cap
      (Nat.le_refl _)
      (ConLecheX86.F2.Compose.Bridge.EnvFindKnot.g4EnvFindK_of_envFindC
        (ConLecheX86.F2.Compose.TierM.theTierMR M L)
        (ConLecheX86.F2.Compose.Bridge.EnvLinkW.envLinkWithEnv
          (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        calleeNeed (ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets p_ef)))
    hLS hND
    (ConLecheX86.F2.Compose.Supply.CcvAllCap.hlbW_all_cap_getD
      (ConLecheX86.F2.Compose.TierM.theTierMR M L) (ConLecheX86.F2.Compose.Tier.theColdM3 L2)
      (ConLecheX86.F2.Compose.Supply.CcvEM.ccvFactsM M L)
      (ConLecheX86.F2.Compose.Bridge.Kept.lbvViewOf _
        (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M L)
        (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptLbvM M L))
      (ConLecheX86.F2.Prove.F5.HLB.has_loose_bvar_in_meets_f2 p_hl))
    hFi hN hA
    (fun cap => ConLecheX86.F2.Compose.Bridge.CcvResolveAt.resolveW_of_cvResolveDC_at
      (ConLecheX86.F2.Compose.TierM.theTierMR M L) (ConLecheX86.F2.Compose.Tier.theColdM3 L2) _
      (ConLecheX86.F2.Compose.Supply.CcvEM.ccvFactsM M L) cap
      (Nat.le_refl _)
      (fun _ _ _ h => ConLecheX86.F2.Prove.View.sorryLive_of_hOKW h.1 h.2.2.2.1)
      (ConLecheX86.F2.Compose.Closed.HmeqWalkM.hmeqAtM M L)
      (let ⟨_, hb⟩ := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.walksB
      let ⟨_, _, _, _, _, _, _, _, _, _, q⟩ := ConLecheX86.F2.Prove.Walk.WalksBCode.placed hb
      ConLecheX86.F2.Prove.F9.CrHrunM.cv_resolve_meets_viewMR M
        (ConLecheX86.F2.Compose.TierM.theTierMR M L) (by decide) L rfl
        (by rw [ConLecheX86.F2.Prove.F9.UcCodeR.code_eq_text]; exact p_uc) p_cr q.cr p_ef
        (fun h w => ConLecheX86.F2.Compose.Supply.LitFlagsAt.lit_stored_at (ro := ro) h w)
        (ConLecheX86.F2.Compose.Supply.UnresAt.unres_at (ro := ro))
        (ConLecheX86.F2.Prove.Kept.Fresh.X.resMarkX_meets_text p_rw)
        (ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_fn p_ww)
        ConLecheX86.F2.Compose.Supply.ZeroWords.look_ok ConLecheX86.F2.Compose.Supply.ZeroWords.clear_ok ConLecheX86.F2.Compose.Supply.ZeroWords.leaf_ok))
    (fun cap => ConLecheX86.F2.Prove.F11.inferW_of_inferCR
      (ConLecheX86.F2.Compose.TierM.theTierMR M L) (ConLecheX86.F2.Compose.Tier.theColdM3 L2) _
      (ConLecheX86.F2.Compose.Supply.CcvEM.ccvFactsM M L) cap
      c_infer)
    (fun cap => ConLecheX86.F2.Compose.Bridge.CcvEight158b.ensureSortW_of_ensureSortC
      (ConLecheX86.F2.Compose.TierM.theTierMR M L) (ConLecheX86.F2.Compose.Tier.theColdM3 L2) _
      (ConLecheX86.F2.Compose.Supply.CcvEM.ccvFactsM M L) cap
      c_ensure_sort)

theorem ccvIC_tierM_c3_closed_ro {ro : Program} [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    {nc : Nat} (hnc : ccvNeed ≤ nc)
    (c_infer : (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.theTierMR M L).V (ConLecheX86.F2.Compose.TierM.theTierMR M L).K ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "infer"))
    (c_ensure_sort : (ConLecheX86.F2.Prove.F9.ESort.ensureSortC (ConLecheX86.F2.Compose.TierM.theTierMR M L).V (ConLecheX86.F2.Compose.TierM.theTierMR M L).K
      ConLecheX86.Prove.F7.fuelTop).Meets 0 (Kraken.Labels.label! "ensure_sort")) :
    (ConLecheX86.F2.Prove.F11.ccvIC (ConLecheX86.F2.Compose.TierM.theTierMR M L) nc).Meets 0
      (Kraken.Labels.label! "check_constant_val") := by
  obtain ⟨_, p_ls⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F9A2_lit_shape_ok
  obtain ⟨_, p_pe⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F9A2_pin_eq
  obtain ⟨_, p_nd⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F9A2_lps_nodup
  obtain ⟨_, p_lp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_G9c1_all_lparams_defined
  obtain ⟨_, p_ww⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
  obtain ⟨_, p_lpu⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.Hand.Compose.PlacedLpu.inf3_lpu
  obtain ⟨_, p_lpu2⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.Hand.Compose.PlacedLpu2.inf3_lpu2
  exact ccvIC_tierM_c3_ro (ro := ro) M L hnc
    (ConLecheX86.F2.Compose.Bridge.CcvLitShape107M.lit_shape_ok_meetsWM M L
      (ConLecheX86.F2.Compose.TierM.theTierMR M L)
      (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M L) (ConLecheX86.F2.Compose.Tier.theColdM3 L2) _
      (ConLecheX86.F2.Compose.Supply.CcvEM.ccvFactsM M L)
      (fun _ _ _ => rfl) p_ls p_pe)
    (fun cap => ConLecheX86.F2.Prove.F11.LpsTier.lpsNodupW_of_text
      (ConLecheX86.F2.Compose.TierM.theTierMR M L) (ConLecheX86.F2.Compose.Tier.theColdM3 L2) _
      (ConLecheX86.F2.Compose.Supply.CcvEM.ccvFactsM M L) cap p_nd
      (fun _ => rfl))
    (ConLecheX86.F2.Compose.Supply.NamesFirstAt.firstW_atM (ConLecheX86.Hand.Compose.NamesFirstClosed.names_first_at (ro := ro)) M L)
    (ConLecheX86.F2.Compose.Supply.NamesConstsAt.namesW_atM (ro := ro) M L)
    (fun cap => ConLecheX86.F2.Compose.Bridge.CcvAllLP278M.allLPW_of_nativeM M L
      (ConLecheX86.F2.Compose.TierM.theTierMR M L)
      (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M L) (ConLecheX86.F2.Compose.Tier.theColdM3 L2) _
      (ConLecheX86.F2.Compose.Supply.CcvEM.ccvFactsM M L) cap
      (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M L) (fun _ _ _ => rfl)
      (ConLecheX86.Hand.Prove.Lpu2.Top.all_lparams_defined_meets_u2 p_lp p_lpu p_lpu2
        (ConLecheX86.Hand.Compose.NamesFirstClosed.names_first_at (ro := ro))
        (ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_fn p_ww)))
    c_infer c_ensure_sort

/-- **The closed form at `TierM.tierOfM M V`**. -/
theorem ccvIC_tier_c3M_closed_ro {ro : Program} [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    (M : LMap) (V : ConLecheX86.F2.Compose.Views)
    {nc : Nat} (hnc : ccvNeed ≤ nc)
    (c_infer : (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "infer"))
    (c_ensure_sort : (ConLecheX86.F2.Prove.F9.ESort.ensureSortC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K
      ConLecheX86.Prove.F7.fuelTop).Meets 0 (Kraken.Labels.label! "ensure_sort")) :
    (ConLecheX86.F2.Prove.F11.ccvIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nc).Meets 0
      (Kraken.Labels.label! "check_constant_val") :=
  ccvIC_tierM_c3_closed_ro (ro := ro) M V.WL hnc c_infer c_ensure_sort

end ConLecheX86.F2.Compose.Closed.CcvICC3M
