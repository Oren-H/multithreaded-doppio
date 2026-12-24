import ConLecheX86Text.Version29
import ConLecheX86.F2.Compose.Supply.CcvEMFacts
import ConLecheX86.F2.Compose.Supply.NamesConstsAt
import ConLecheX86.F2.Compose.Supply.CcvE
import ConLecheX86.F2.Compose.Supply.PartCcvFacts
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Compose.Bridge.KeptLbvM
import ConLecheX86.F2.Compose.Bridge.KeptWholeViewM
import ConLecheX86.F2.Compose.Bridge.LbvViewOf
import ConLecheX86.F2.Compose.Bridge.CcvAllLpWE191M
import ConLecheX86.F2.Compose.Bridge.WalkFitM
import ConLecheX86.F2.Compose.Closed.HmeqWalkM
import ConLecheX86.F2.Compose.Bridge.LpsTierE
import ConLecheX86.F2.Compose.F11Edges.Ccv
import ConLecheX86.F2.Compose.Bridge.CcvEight158E
import ConLecheX86.F2.Compose.Bridge.EnvFindKnot
import ConLecheX86.F2.Compose.Closed.PartESort
import ConLecheX86.F2.Compose.Bridge.CcvHlbWE278
import ConLecheX86.F2.Compose.Bridge.CcvLitShapeWEM
import ConLecheX86.F2.Compose.Bridge.CcvResolveWEAt
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Prove.F11.StreamRecsEC
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Compose.HostOf
import ConLecheX86.Hand.Prove.Lpu.TopSpec
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Prove.F11.CcvBridgeR
import ConLecheX86.Hand.F2.Prove.F9.CcvTierR
import ConLecheX86.Hand.F2.Prove.F9.ResolveCR
import ConLecheX86.Hand.Model.ResolveMark
import ConLecheX86.F2.Compose.Supply.NamesFirstAt
import ConLecheX86.Hand.Compose.NamesFirstClosed

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F9.Arms (CcvI ccvNeed calleeNeed)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.Supply.CcvE (theHlb)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.CcvEM

variable [XHost]

theorem ccvEC_atM_of_eight {ro : Program} [HostOf ConLecheX86.Text.Version29.code ro]
    (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {nc : Nat} (hnc : ccvNeed ≤ nc)
    (hF : ∀ cap, (CcvI.envFindW (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "env_find"))
    (hLS : ∀ cap, (CcvI.litShapeW (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "lit_shape_ok"))
    (hND : ∀ cap, (CcvI.lpsNodupW (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "lps_nodup"))
    (hH : ∀ cap, (CcvI.hlbW (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hFi : ∀ cap, (CcvI.namesFirstWR (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "names_first"))
    (hN : ∀ cap, (CcvI.namesConstsWR (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "names_consts"))
    (hA : ∀ cap, (CcvI.allLPW (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hR : ∀ cap, (CcvI.resolveWR (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "cv_resolve"))
    (hI : ∀ cap, (CcvI.inferW (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "infer"))
    (hE : ∀ cap, (CcvI.ensureSortW (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "ensure_sort")) :
    (ConLecheX86.F2.Prove.F11.StreamRecs.EC.ccvEC
      (ConLecheX86.F2.Compose.TierM.theTierMR M L) nc).Meets 0
        (Kraken.Labels.label! "check_constant_val") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_G9a1_check_constant_val
  exact ConLecheX86.F2.Compose.F11Edges.Ccv.ccvE_supply
    (ConLecheX86.F2.Compose.TierM.theTierMR M L) (ConLecheX86.F2.Compose.Tier.theColdM3 L2) theHlb
    (ccvFactsM M L) hnc hk hF hLS hND hH hFi hN hA hR hI hE

/-- **The same with `env_find`, `infer` and `ensure_sort` discharged at the map's tier.** `whnf` and `infer` are
named premises at this tier. -/
theorem ccvEC_atM_three {ro : Program} [HostOf ConLecheX86.Text.Version29.code ro]
    (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {nc : Nat} (hnc : ccvNeed ≤ nc)
    (f_env_find : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.env_find k →
      ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hwhnf : (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.theTierMR M L).V
        (ConLecheX86.F2.Compose.TierM.theTierMR M L).K ConLecheX86.Prove.F7.fuelTop).Meets 0
          (Kraken.Labels.label! "whnf"))
    (hinfer : (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.theTierMR M L).V
        (ConLecheX86.F2.Compose.TierM.theTierMR M L).K ConLecheX86.Prove.F7.fuelTop).Meets 0
          (Kraken.Labels.label! "infer"))
    (hLS : ∀ cap, (CcvI.litShapeW (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "lit_shape_ok"))
    (hND : ∀ cap, (CcvI.lpsNodupW (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "lps_nodup"))
    (hH : ∀ cap, (CcvI.hlbW (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hFi : ∀ cap, (CcvI.namesFirstWR (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "names_first"))
    (hN : ∀ cap, (CcvI.namesConstsWR (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "names_consts"))
    (hA : ∀ cap, (CcvI.allLPW (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hR : ∀ cap, (CcvI.resolveWR (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "cv_resolve")) :
    (ConLecheX86.F2.Prove.F11.StreamRecs.EC.ccvEC
      (ConLecheX86.F2.Compose.TierM.theTierMR M L) nc).Meets 0
        (Kraken.Labels.label! "check_constant_val") := by
  refine ccvEC_atM_of_eight (ro := ro) M L hnc ?_ hLS hND hH hFi hN hA hR ?_ ?_
  ·
    intro cap
    obtain ⟨_, h_ef⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_G6a1_env_find
    exact ConLecheX86.F2.Compose.Bridge.CcvEight158E.envFindWE_of_envFindK
      (ConLecheX86.F2.Compose.TierM.theTierMR M L) (ConLecheX86.F2.Compose.Tier.theColdM3 L2) theHlb
      (ccvFactsM M L) cap (Nat.le_refl calleeNeed)
      (ConLecheX86.F2.Compose.Bridge.EnvFindKnot.g4EnvFindK_of_envFindC
        (ConLecheX86.F2.Compose.TierM.theTierMR M L)
        (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        calleeNeed (f_env_find h_ef))
  ·
    intro cap
    exact ConLecheX86.F2.Compose.Bridge.CcvEight158E.inferWE_of_inferC
      (ConLecheX86.F2.Compose.TierM.theTierMR M L) (ConLecheX86.F2.Compose.Tier.theColdM3 L2) theHlb
      (ccvFactsM M L) cap hinfer
  ·
    intro cap
    exact ConLecheX86.F2.Compose.Bridge.CcvEight158E.ensureSortWE_of_ensureSortC
      (ConLecheX86.F2.Compose.TierM.theTierMR M L) (ConLecheX86.F2.Compose.Tier.theColdM3 L2) theHlb
      (ccvFactsM M L) cap
      (ConLecheX86.F2.Compose.Closed.PartESort.ensure_sort_closed_c3 (ro := ro)
        (ConLecheX86.F2.Compose.TierM.theTierMR M L).V (ConLecheX86.F2.Compose.TierM.theTierMR M L).K
        ConLecheX86.Prove.F7.fuelTop hwhnf)

theorem ccvEC_atM_four {ro : Program} [HostOf ConLecheX86.Text.Version29.code ro]
    (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {nc : Nat} (hnc : ccvNeed ≤ nc)
    (f_env_find : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.env_find k →
      ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hwhnf : (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.theTierMR M L).V
        (ConLecheX86.F2.Compose.TierM.theTierMR M L).K ConLecheX86.Prove.F7.fuelTop).Meets 0
          (Kraken.Labels.label! "whnf"))
    (hinfer : (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.theTierMR M L).V
        (ConLecheX86.F2.Compose.TierM.theTierMR M L).K ConLecheX86.Prove.F7.fuelTop).Meets 0
          (Kraken.Labels.label! "infer"))
    (hread : ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC.Meets 0
      (Kraken.Labels.label! "has_loose_bvar_in"))
    (hLS : ∀ cap, (CcvI.litShapeW (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "lit_shape_ok"))
    (hND : ∀ cap, (CcvI.lpsNodupW (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "lps_nodup"))
    (hFi : ∀ cap, (CcvI.namesFirstWR (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "names_first"))
    (hN : ∀ cap, (CcvI.namesConstsWR (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "names_consts"))
    (hA : ∀ cap, (CcvI.allLPW (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hR : ∀ cap, (CcvI.resolveWR (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "cv_resolve")) :
    (ConLecheX86.F2.Prove.F11.StreamRecs.EC.ccvEC
      (ConLecheX86.F2.Compose.TierM.theTierMR M L) nc).Meets 0
        (Kraken.Labels.label! "check_constant_val") := by
  refine ccvEC_atM_three (ro := ro) M L hnc f_env_find hwhnf hinfer hLS hND ?_ hFi hN hA hR
  intro cap
  refine ConLecheX86.F2.Compose.Bridge.CcvHlbWE278.hlbWE_of_readC
    (ConLecheX86.F2.Compose.TierM.theTierMR M L) (ConLecheX86.F2.Compose.Tier.theColdM3 L2) theHlb
    (ccvFactsM M L) cap
    (ConLecheX86.F2.Compose.Bridge.Kept.lbvViewOf _
      (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M L)
      (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptLbvM M L)) ?_ hread
  intro st e b h
  exact congrArg (fun o => Option.getD o true) h

theorem ccvEC_atM_seven {ro : Program} [HostOf ConLecheX86.Text.Version29.code ro]
    (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {nc : Nat} (hnc : ccvNeed ≤ nc)
    (f_env_find : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.env_find k →
      ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hwhnf : (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.theTierMR M L).V
        (ConLecheX86.F2.Compose.TierM.theTierMR M L).K ConLecheX86.Prove.F7.fuelTop).Meets 0
          (Kraken.Labels.label! "whnf"))
    (hinfer : (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.theTierMR M L).V
        (ConLecheX86.F2.Compose.TierM.theTierMR M L).K ConLecheX86.Prove.F7.fuelTop).Meets 0
          (Kraken.Labels.label! "infer"))
    (hread : ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC.Meets 0
      (Kraken.Labels.label! "has_loose_bvar_in"))
    (hnat : ConLecheX86.Hand.Prove.Lpu2.Top.allLPU2.Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    {nd : Nat} (hndle : nd ≤ calleeNeed)
    (hsorry : ∀ (fe : EnvV) (x : KImg (ConLecheX86.F2.Compose.TierM.theTierMR M L).V) (s : RState),
      KRep (ConLecheX86.F2.Compose.TierM.theTierMR M L).V fe x s →
        ConLecheX86.Prove.F9.Uc.SorryLive s.store fe.wk)
    (hcvr : (ConLecheX86.F2.Prove.F9.Resolve.cvResolveDCR
      (ConLecheX86.F2.Compose.TierM.theTierMR M L) nd).Meets 0
        (Kraken.Labels.label! "cv_resolve")) :
    (ConLecheX86.F2.Prove.F11.StreamRecs.EC.ccvEC
      (ConLecheX86.F2.Compose.TierM.theTierMR M L) nc).Meets 0
        (Kraken.Labels.label! "check_constant_val") := by
  obtain ⟨_, hls⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F9A2_lit_shape_ok
  obtain ⟨_, hpe⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F9A2_pin_eq
  refine ccvEC_atM_four (ro := ro) M L hnc f_env_find hwhnf hinfer hread
    (ConLecheX86.F2.Compose.Bridge.CcvLitShapeWEM.lit_shape_ok_meetsWEM M L (ConLecheX86.F2.Compose.TierM.theTierMR M L)
      (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M L) (ConLecheX86.F2.Compose.Tier.theColdM3 L2) theHlb
      (ccvFactsM M L) (fun _ _ _ => rfl) hls hpe)
    (lpsNodupW_atM (ro := ro) M L) (ConLecheX86.F2.Compose.Supply.NamesFirstAt.firstWE_atM
      (ConLecheX86.Hand.Compose.NamesFirstClosed.names_first_at (ro := ro)) M L)
    (ConLecheX86.F2.Compose.Supply.NamesConstsAt.namesWE_atM (ro := ro) M L) ?_ ?_
  ·
    intro cap
    exact ConLecheX86.F2.Compose.Bridge.CcvAllLpWE191M.allLPW_of_nativeEM M L
      (ConLecheX86.F2.Compose.TierM.theTierMR M L)
      (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M L) (ConLecheX86.F2.Compose.Tier.theColdM3 L2) theHlb
      (ccvFactsM M L) cap (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M L)
      (fun _ _ _ => rfl) hnat
  ·
    intro cap
    exact ConLecheX86.F2.Compose.Bridge.CcvResolveWEAt.resolveWE_of_cvResolveDC_at
      (ConLecheX86.F2.Compose.TierM.theTierMR M L) (ConLecheX86.F2.Compose.Tier.theColdM3 L2) theHlb
      (ccvFactsM M L) cap hndle hsorry
      (ConLecheX86.F2.Compose.Closed.HmeqWalkM.hmeqAtM M L) hcvr

/-- **`ccvEC` at `TierM.tierOfM M V` with ALL EIGHT callee facts discharged**: the views form of
`ccvEC_atM_seven`, read at `L := V.WL`. -/
theorem ccvEC_atM_s {ro : Program} [HostOf ConLecheX86.Text.Version29.code ro]
    (M : LMap) (V : ConLecheX86.F2.Compose.Views) {nc : Nat} (hnc : ccvNeed ≤ nc)
    (f_env_find : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.env_find k →
      ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hwhnf : (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Prove.F7.fuelTop).Meets 0
          (Kraken.Labels.label! "whnf"))
    (hinfer : (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Prove.F7.fuelTop).Meets 0
          (Kraken.Labels.label! "infer"))
    (hread : ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC.Meets 0
      (Kraken.Labels.label! "has_loose_bvar_in"))
    (hnat : ConLecheX86.Hand.Prove.Lpu2.Top.allLPU2.Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    {nd : Nat} (hndle : nd ≤ calleeNeed)
    (hsorry : ∀ (fe : EnvV) (x : KImg (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) (s : RState),
      KRep (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V fe x s →
        ConLecheX86.Prove.F9.Uc.SorryLive s.store fe.wk)
    (hcvr : (ConLecheX86.F2.Prove.F9.Resolve.cvResolveDCR
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "cv_resolve")) :
    (ConLecheX86.F2.Prove.F11.StreamRecs.EC.ccvEC
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nc).Meets 0
        (Kraken.Labels.label! "check_constant_val") :=
  ccvEC_atM_seven (ro := ro) M V.WL hnc f_env_find hwhnf hinfer hread hnat hndle hsorry hcvr

end ConLecheX86.F2.Compose.Supply.CcvEM
