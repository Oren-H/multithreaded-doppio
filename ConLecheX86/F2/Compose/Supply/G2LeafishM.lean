import ConLecheX86Text.Version9
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Compose.Bridge.KeptWholeViewM
import ConLecheX86.F2.Compose.Bridge.LbvViewOf
import ConLecheX86.F2.Compose.F11Edges.Part207
import ConLecheX86.F2.Compose.Bridge.NameNodupI
import ConLecheX86.F2.Prove.F11.G0.NameNodup
import ConLecheX86.F2.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Compose.Bridge.EnvFindKnot
import ConLecheX86.F2.Compose.Bridge.B13
import ConLecheX86.F2.Compose.Bridge.B14
import ConLecheX86.F2.Compose.Bridge.B15
import ConLecheX86.F2.Compose.Closed.PartESort
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Compose.Bridge.WalkFitM
import ConLecheX86.F2.Compose.Closed.MentionsC3
import ConLecheX86.F2.Prove.F9.ResolveC
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Prove.F11.MentionsC
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Compose.TierF11R

open X86WP X86WP.Heap SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Supply.G2M

variable [XHost]

/-! ## The three premises that need no map bridge -/

/-- **`hnn` at the map**: `ib_name_nodup` meets `G4.nameNodupIC (tierOfM M V) nc`, from its placement and
`lps_has`'s. -/
theorem nameNodupIC_atM {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version9.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) (nc : Nat)
    (hnc : 16 ≤ nc) :
    (ConLecheX86.F2.Prove.F11.G4.nameNodupIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nc).Meets 0
      (Kraken.Labels.label! "ib_name_nodup") := by
  obtain ⟨_, hknn⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_name_nodup
  obtain ⟨_, hklh⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_Lps_lps_has
  exact ConLecheX86.F2.Compose.Bridge.NameNodupI.nameNodupIC_of_nameNodupC'
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hnc
    (fun _ _ _ h => Nat.lt_trans h.2.2 (by decide))
    (ConLecheX86.F2.Prove.F11.G0.NameNodup.ib_name_nodup_meets hknn
      (ConLecheX86.F2.Prove.F9.LpsHas.lps_has_meets_f2 hklh))

theorem envFindK_atM {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version9.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) (nc : Nat) :
    (ConLecheX86.F2.Prove.F11.G4.envFindK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nc).Meets 0
      (Kraken.Labels.label! "env_find") := by
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_G6a1_env_find
  exact ConLecheX86.F2.Compose.Bridge.EnvFindKnot.g4EnvFindK_of_envFindC
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
    (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nc
    (ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets hk)

/-- **`hes` at the map**: `ensure_sort` meets `ensureSortKC (tierOfM M V) nc`, from `whnf` at the map's tier
(`hwhnf`, NAMED: K1's piece). -/
theorem ensureSortKC_atM {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version9.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (hwhnf : (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Prove.F7.fuelTop).Meets 0
        (Kraken.Labels.label! "whnf"))
    (nc : Nat) (hnc : 16 ≤ nc) :
    (ConLecheX86.F2.Prove.F11.ensureSortKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nc).Meets 0
      (Kraken.Labels.label! "ensure_sort") :=
  ConLecheX86.F2.Compose.Bridge.B13.ensureSortKC_of_ensureSortC hnc
    (ConLecheX86.F2.Compose.Closed.PartESort.ensure_sort_closed_c3 (ro := ro)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K
      ConLecheX86.Prove.F7.fuelTop hwhnf)

/-! ## The five premises that take a map bridge by name -/

/-- **`hlb` at the map**: `has_loose_bvar_in` meets `hasLooseBVarInK (tierOfM M V) nc`. `KL` is R36's
`wholeKeptLbv` at the map; LBV's view of the tier is `lbvViewOf` over `KeptM.wholeKeptKRelM` and `KL`. -/
theorem hasLooseBVarInK_atM {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version9.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (KL : ConLecheX86.F2.Compose.Bridge.Kept.KeptLbv _ (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL))
    (nc : Nat) :
    (ConLecheX86.F2.Prove.F11.hasLooseBVarInK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nc).Meets 0
      (Kraken.Labels.label! "has_loose_bvar_in") := by
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_has_loose_bvar
  have Lb : ConLecheX86.F2.Prove.F5.HasLooseBVar.LbvView (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V := by
    rw [show (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V =
        ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL from rfl]
    exact ConLecheX86.F2.Compose.Bridge.Kept.lbvViewOf _
      (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL) KL
  exact ConLecheX86.F2.Compose.F11Edges.Part207.hasLooseBVarInK_of_text hk
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nc Lb

/-- **`hMH` at the map**: `ib_mentions_any` meets `G4.P7.mentionsAnyHIC (tierOfM M V) nc`. `hMHb` is R24's
`MentAnyH.mentionsAnyHIC_of_mentAnyC` at the map and `T := tierOfM M V`; supplied here: the map's walk fit
(`WalkFitM.hwfit_wholeM`) and the native contract at the cut. -/
theorem mentionsAnyHIC_atM {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version9.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (hMHb : ∀ {nd : Nat}, 32 ≤ nd →
      (∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) σ,
        ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) fe x σ →
        x.kept.wb.toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64) →
      ∀ {entry : Int64}, ConLecheX86.F2.Prove.F11.MentionsGo.mentAnyC.Meets 0 entry →
        (ConLecheX86.F2.Prove.F11.G4.P7.mentionsAnyHIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          entry)
    (nc : Nat) (hnc : 32 ≤ nc) :
    (ConLecheX86.F2.Prove.F11.G4.P7.mentionsAnyHIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nc).Meets 0
      (Kraken.Labels.label! "ib_mentions_any") :=
  hMHb hnc (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M V.WL)
    (ConLecheX86.F2.Compose.Closed.MentionsC3.ib_mentions_any_closed_c3 (ro := ro))

theorem allLPK_atM {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version9.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (hlpb : ∀ {k nd : Nat}, 32 ≤ nd →
      (∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) σ,
        ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) fe x σ →
        x.kept.wb.toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64) →
      XInfixAt ConLecheX86.Text.Version9.fn.all_lparams_defined k →
      ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap") →
      (ConLecheX86.F2.Prove.F9.Resolve.allLPDN (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "all_lparams_defined"))
    (nc : Nat) (hnc : 32 ≤ nc) :
    (ConLecheX86.F2.Prove.F11.allLPK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nc).Meets 0
      (Kraken.Labels.label! "all_lparams_defined") := by
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_G9c1_all_lparams_defined
  obtain ⟨_, hkw⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
  exact ConLecheX86.F2.Compose.Bridge.B14.allLPK_of_allLPDN
    (hlpb hnc (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M V.WL) hk
      (ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_fn hkw))

theorem constsResolveK_atM {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version9.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (hcrb : ∀ {k k' nd : Nat}, 32 ≤ nd →
      XInfixAt ConLecheX86.Text.Version9.fn.consts_resolve k →
      XInfixAt ConLecheX86.Text.F2.fn.env_find k' →
      ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap") →
      (ConLecheX86.F2.Prove.F9.Resolve.constsResolveDC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "consts_resolve"))
    (nc : Nat) (hnc : 32 ≤ nc) :
    (ConLecheX86.F2.Prove.F11.constsResolveK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nc).Meets 0
      (Kraken.Labels.label! "consts_resolve") := by
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_G9c1_consts_resolve
  obtain ⟨_, hke⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_G6a1_env_find
  obtain ⟨_, hkw⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
  exact ConLecheX86.F2.Compose.Bridge.B15.constsResolveK_of_constsResolveDC
    (hcrb hnc hk hke (ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_fn hkw)) (Nat.le_refl nc)

theorem litShapeK_atM {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version9.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (hlsb : ∀ {nd : Nat}, 32 ≤ nd → ∀ {k k' : Nat},
      XInfixAt ConLecheX86.Text.Version9.fn.lit_shape_ok k → XInfixAt ConLecheX86.Text.F2.fn.pin_eq k' →
      (ConLecheX86.F2.Prove.F11.G4.litShapeK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "lit_shape_ok"))
    (nc : Nat) (hnc : 32 ≤ nc) :
    (ConLecheX86.F2.Prove.F11.G4.litShapeK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nc).Meets 0
      (Kraken.Labels.label! "lit_shape_ok") := by
  obtain ⟨_, hkls⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F9A2_lit_shape_ok
  obtain ⟨_, hkpe⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F9A2_pin_eq
  exact hlsb hnc hkls hkpe

end ConLecheX86.F2.Compose.Supply.G2M

/-! Axiom prints. -/
