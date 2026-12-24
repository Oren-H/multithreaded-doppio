import ConLecheX86Text.Version26
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Prove.F11.G2.AbsSortsK
import ConLecheX86.F2.Compose.Bridge.B62
import ConLecheX86.F2.Compose.Closed.AllLpM
import ConLecheX86.F2.Compose.Bridge.OpenPisEC
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Closed.PiDomsEC3
import ConLecheX86.F2.Prove.F11.NestN.UniformK
import ConLecheX86.F2.Prove.F11.NestN.PiDomsOcc
import ConLecheX86.F2.Prove.F11.NestN.Root
import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F9.F9ResolveM
import ConLecheX86.F2.Compose.Bridge.KnotTieM
import ConLecheX86.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.Nest.GrowGroupKC
import ConLecheX86.F2.Prove.F11.Nest.PosStated
import ConLecheX86.F2.Prove.F11.Nest.ContNewEntry
import ConLecheX86.F2.Compose.Closed.PartCallees
import ConLecheX86.F2.Compose.Closed.ESortHesM
import ConLecheX86.F2.Compose.Closed.NestC3PlacedM
import ConLecheX86.F2.Compose.Closed.NestShareHwfM
import ConLecheX86.F2.Compose.Supply.NestSpineC3M
import ConLecheX86.F2.Compose.Closed.NestFsC3M
import ConLecheX86.F2.Compose.Closed.Leg3UpperM
import ConLecheX86.F2.Compose.Closed.G0C3
import ConLecheX86.F2.Compose.Bridge.FvarRangeKM
import ConLecheX86.F2.Compose.Bridge.KeptWholeViewM
import ConLecheX86.F2.Compose.Bridge.KeptLbvM
import ConLecheX86.F2.Compose.Bridge.RfvTopKM
import ConLecheX86.F2.Compose.Bridge.RfvCtorNf
import ConLecheX86.F2.Compose.Bridge.WalkFitM
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Prove.F11.G0.NameNodup
import ConLecheX86.F2.Prove.F11.NestState.CtorNfK
import ConLecheX86.Hand.Compose.PlacedLpu
import ConLecheX86.Hand.Compose.PlacedLpu2
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.F11.NestN.RootText
import ConLecheX86.F2.Prove.F11.NestN.PiDomsOccText
import ConLecheX86.F2.Prove.F11.NestN.UniformKText
import ConLecheX86.F2.Prove.F11.G2.AbsSortsKText
import ConLecheX86.Hand.Compose.NamesFirstClosed

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed.PosM

/-- **`ib_nest_uniform` in its keep form at the map tier**, at any `ro`; relative to `hocc`, `hilp`, `hcc`. -/
theorem uniKC_c3M {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version26.code ro]
    (M : LMap) {Lb : Nat} (_hM : M.Is Lb) (V : ConLecheX86.F2.Compose.Views)
    (hocc : (ConLecheX86.F2.Prove.F11.NestN.nestOccKR (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 48).Meets 0
      (Kraken.Labels.label! "ib_nest_occ"))
    (hilp : (ConLecheX86.F2.Prove.F11.NestN.instLPK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 32).Meets 0
      (Kraken.Labels.label! "inst_lparams"))
    (hcc : (ConLecheX86.F2.Prove.F11.Nest.nccKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 72).Meets 0
      (Kraken.Labels.label! "ib_nest_canon_crest")) :
    (ConLecheX86.F2.Prove.F11.NestN.uniKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
      (Kraken.Labels.label! "ib_nest_uniform") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11Nroot1_ib_nest_uniform
  exact ConLecheX86.F2.Prove.F11.NestN.uni_meetsK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hk 32 72 48
    (by first | omega | (simp only [ConLecheX86.Prove.F7.cStackSlack]; omega))
    (by first | omega | (simp only [ConLecheX86.Prove.F7.cStackSlack]; omega))
    (by first | omega | (simp only [ConLecheX86.Prove.F7.cStackSlack]; omega))
    (ConLecheX86.F2.Prove.F11.NestN.pdK_meets (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hk 48
      (by first | omega | (simp only [ConLecheX86.Prove.F7.cStackSlack]; omega)) hocc) hilp hcc hocc

/-- **`ib_nest_root` at the map tier**, from the cycle's `ib_nest_ctors` at the root frame; relative to `hncs`. -/
theorem rootC_c3M (M : LMap) {Lb : Nat} (_hM : M.Is Lb) (V : ConLecheX86.F2.Compose.Views) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata],
      (ConLecheX86.F2.Prove.F11.Nest.ncsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
        (ConLecheX86.F2.Prove.F9.UcM.envLinkWholeM M V.WL) 4096).Meets 0 (Kraken.Labels.label! "ib_nest_ctors") →
      (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "whnf") →
      (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "infer") →
      (ConLecheX86.F2.Prove.F7.defeqC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "defeq") →
      (ConLecheX86.F2.Prove.F11.NestN.rootC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
        (Kraken.Labels.label! "ib_nest_root") := by
  intro _ _ hncs _ _ _
  obtain ⟨_, hkr⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Nroot1_ib_nest_root
  exact ConLecheX86.F2.Prove.F11.NestN.Root.root_meets _ hkr 4096 (by decide)
    (EL := ConLecheX86.F2.Prove.F9.UcM.envLinkWholeM M V.WL)
    (ConLecheX86.Prove.F11.Nest.Meets.restrict _ hncs)

/-- **`ib_abs_ctor_sorts` in its keep form at the map tier**, room 128, at any `ro`; relative to `hop`, `hfs`. -/
theorem absKC_c3M {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version26.code ro]
    (M : LMap) (V : ConLecheX86.F2.Compose.Views)
    (_hin : (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
      (Kraken.Labels.label! "infer"))
    (_hW : (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "whnf"))
    (hop : (ConLecheX86.F2.Prove.F11.openPisEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 128).Meets 0
      (Kraken.Labels.label! "ib_open_pis"))
    (hfs : (ConLecheX86.F2.Prove.F11.Leaf.fieldSortsG (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 128).Meets 0
      (Kraken.Labels.label! "ib_field_sorts")) :
    (ConLecheX86.F2.Prove.F11.G2.absKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 128).Meets 0
      (Kraken.Labels.label! "ib_abs_ctor_sorts") := by
  have hV : (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V =
      ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL :=
    ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11Abs1_ib_abs_ctor_sorts
  obtain ⟨_, hkal⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_all_lparams_defined
  exact ConLecheX86.F2.Prove.F11.G2.AbsSorts.ib_abs_ctor_sorts_meets_keep
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hk 128
    (ConLecheX86.F2.Compose.Bridge.B62.allLPRG_of_allLPDN
      (ConLecheX86.F2.Compose.Closed.OfM.all_lparams_defined_closedM (ro := ro)
        ConLecheX86.F2.Compose.Closed.PiDomsEC3.f2_walk_wrap_infix ConLecheX86.Hand.Compose.PlacedLpu.inf3_lpu ConLecheX86.Hand.Compose.PlacedLpu2.inf3_lpu2
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V) M 128 (by decide) V.WL hV hkal
        (ConLecheX86.Hand.Compose.NamesFirstClosed.names_first_at (ro := ro))))
    hop hfs

theorem pos_c3M (M : LMap) {Lb : Nat} (hM : M.Is Lb) (V : ConLecheX86.F2.Compose.Views)
    (pos_tierOfM : ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
      (M : LMap) (V : ConLecheX86.F2.Compose.Views),
      (ConLecheX86.F2.Prove.F11.NestN.uniKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
        (Kraken.Labels.label! "ib_nest_uniform") →
      (ConLecheX86.F2.Prove.F11.NestN.rootC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
        (Kraken.Labels.label! "ib_nest_root") →
      (ConLecheX86.F2.Prove.F11.G2.absKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 128).Meets 0
        (Kraken.Labels.label! "ib_abs_ctor_sorts") →
      ∀ (nd : Nat), 192 ≤ nd →
      (ConLecheX86.F2.Prove.F11.NestN.Nctx.posC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "ib_check_positivity")) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata],
      (ConLecheX86.F2.Prove.F11.NestN.nestOccKR (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 48).Meets 0
        (Kraken.Labels.label! "ib_nest_occ") →
      (ConLecheX86.F2.Prove.F11.NestN.instLPK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 32).Meets 0
        (Kraken.Labels.label! "inst_lparams") →
      (ConLecheX86.F2.Prove.F11.Nest.nccKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 72).Meets 0
        (Kraken.Labels.label! "ib_nest_canon_crest") →
      (ConLecheX86.F2.Prove.F11.Nest.ncsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
        (ConLecheX86.F2.Prove.F9.UcM.envLinkWholeM M V.WL) 4096).Meets 0 (Kraken.Labels.label! "ib_nest_ctors") →
      (ConLecheX86.F2.Prove.F11.openPisEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 128).Meets 0
        (Kraken.Labels.label! "ib_open_pis") →
      (ConLecheX86.F2.Prove.F11.Leaf.fieldSortsG (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 128).Meets 0
        (Kraken.Labels.label! "ib_field_sorts") →
      ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL →
      ∀ (T : ConLecheX86.F2.Prove.F11.TierI), T = (ConLecheX86.F2.Compose.TierM.tierOfMR M V) →
      ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_positivity k →
      ∀ nd : Nat, 192 ≤ nd →
      (ConLecheX86.F2.Prove.F11.NestN.Nctx.posC T nd).Meets 0 (Kraken.Labels.label! "ib_check_positivity") := by
  intro _ _ hocc hilp hcc hncs hop hfs F T hT _ _ nd hnd
  subst hT
  have hwh : (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
      (Kraken.Labels.label! "whnf") :=
    ConLecheX86.F2.Compose.KnotM.whnfMeetsM M V.WL F ConLecheX86.Model.knotFuel
  have hin : (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
      (Kraken.Labels.label! "infer") :=
    ConLecheX86.F2.Compose.KnotM.inferMeetsM M V.WL F ConLecheX86.Model.knotFuel
  have hdq : (ConLecheX86.F2.Prove.F7.defeqC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
      (Kraken.Labels.label! "defeq") :=
    ConLecheX86.F2.Compose.KnotM.defeqMeetsM M V.WL F ConLecheX86.Model.knotFuel
  have hW : (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "whnf") :=
    ConLecheX86.F2.Compose.KnotM.whnf_at_fuelTop M V.WL F
  exact pos_tierOfM M V
    (uniKC_c3M (ro := ConLecheX86.Text.Version26.rodata) M hM V hocc hilp hcc) (rootC_c3M M hM V hncs hwh hin hdq)
    (absKC_c3M (ro := ConLecheX86.Text.Version26.rodata) M V hin hW hop hfs) nd hnd

section NestAll

open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.F2.Compose.Bridge.Kept (KeptKRel KeptLbv)

end NestAll

end ConLecheX86.F2.Compose.Closed.PosM
