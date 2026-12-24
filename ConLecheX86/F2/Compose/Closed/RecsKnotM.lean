import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.Prove.F11.G4.RecsIC32283
import ConLecheX86.F2.Prove.F11.G4.RecsIC32283
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Compose.Bridge.KnotTieM
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

namespace ConLecheX86.F2.Compose.Closed.RecsKnotM
open ConLecheX86.Compose (HostOf)

theorem h_recs_knotM [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (ib_stream_recs_check32_knotM : ∀ {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views),
      (ConLecheX86.F2.Prove.F11.Leaf.absRangeK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 112).Meets 0
        (Kraken.Labels.label! "abs_range") →
      (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Prove.F7.fuelTop).Meets 0
        (Kraken.Labels.label! "whnf") →
      (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "infer") →
      (ConLecheX86.F2.Prove.F7.defeqC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "defeq") →
      ∀ (nd : Nat), 288 ≤ nd →
      (ConLecheX86.F2.Prove.F11.recsCheckIC32 (ConLecheX86.F2.Compose.TierM.tierOfMR M V) fireFR32 nd).Meets 0
        (Kraken.Labels.label! "ib_stream_recs_check"))
    (har : (ConLecheX86.F2.Prove.F11.Leaf.absRangeK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 112).Meets 0
      (Kraken.Labels.label! "abs_range"))
    (hW : (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "whnf"))
    (hI : (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
      (Kraken.Labels.label! "infer"))
    (hD : (ConLecheX86.F2.Prove.F7.defeqC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
      (Kraken.Labels.label! "defeq")) :
    ∃ FR32 : Store → RO → Dgen.RO32 → BitVec 64 → TargetMajor → Nat → Prop,
      (∀ (σ : RState) fe x R R32 m M' rP,
        ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V fe x σ →
        Dgen.TmLiveG σ.store M' →
        (∃ tm, InRO R m tm ∧ TmOK M' tm ∧ Dgen.U32In R32 (tmDs tm) M'.ds) → FR32 σ.store R R32 m M' rP) ∧
      ∀ nS : Nat, 288 ≤ nS →
        (ConLecheX86.F2.Prove.F11.recsCheckIC32 (ConLecheX86.F2.Compose.TierM.tierOfMR M V) FR32 nS).Meets 0
          (Kraken.Labels.label! "ib_stream_recs_check") :=
  ⟨fireFR32, fun _ _ _ _ _ _ _ _ _ hl ⟨tm, h1, h2, h3⟩ => ⟨tm, h1, h2, h3, hl.2.1, hl.2.2.2.1⟩,
    fun nS hnS => ib_stream_recs_check32_knotM (ro := ro) M V har hW hI hD nS hnS⟩

theorem h_recs_c3M [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (F : ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL)
    (ib_stream_recs_check32_knotM : ∀ {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views),
      (ConLecheX86.F2.Prove.F11.Leaf.absRangeK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 112).Meets 0
        (Kraken.Labels.label! "abs_range") →
      (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Prove.F7.fuelTop).Meets 0
        (Kraken.Labels.label! "whnf") →
      (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "infer") →
      (ConLecheX86.F2.Prove.F7.defeqC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "defeq") →
      ∀ (nd : Nat), 288 ≤ nd →
      (ConLecheX86.F2.Prove.F11.recsCheckIC32 (ConLecheX86.F2.Compose.TierM.tierOfMR M V) fireFR32 nd).Meets 0
        (Kraken.Labels.label! "ib_stream_recs_check"))
    (leafAbsRangeK_checker2M : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
      (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ {k : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.abs_range k → ∀ (nd : Nat), 112 ≤ nd →
      ∀ {kap kla kpi kbv kle kpr kwr : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app kap →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam kla →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi kpi →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kbv →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let kle →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj kpr →
      XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kwr →
      (ConLecheX86.F2.Prove.F11.Leaf.absRangeK T nd).Meets 0 (Kraken.Labels.label! "abs_range")) :
    ∃ FR32 : Store → RO → Dgen.RO32 → BitVec 64 → TargetMajor → Nat → Prop,
      (∀ (σ : RState) fe x R R32 m M' rP,
        ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V fe x σ →
        Dgen.TmLiveG σ.store M' →
        (∃ tm, InRO R m tm ∧ TmOK M' tm ∧ Dgen.U32In R32 (tmDs tm) M'.ds) → FR32 σ.store R R32 m M' rP) ∧
      ∀ nS : Nat, 288 ≤ nS →
        (ConLecheX86.F2.Prove.F11.recsCheckIC32 (ConLecheX86.F2.Compose.TierM.tierOfMR M V) FR32 nS).Meets 0
          (Kraken.Labels.label! "ib_stream_recs_check") := by
  obtain ⟨_, h_ar⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Checker2_abs_range
  obtain ⟨_, h_app⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_app
  obtain ⟨_, h_lam⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_lam
  obtain ⟨_, h_pi⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_pi
  obtain ⟨_, h_bv⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_bvar
  obtain ⟨_, h_let⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_let
  obtain ⟨_, h_pj⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_proj
  obtain ⟨_, h_ww⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
  exact h_recs_knotM (ro := ro) M V @ib_stream_recs_check32_knotM
    (leafAbsRangeK_checker2M M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
      (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL)
      h_ar 112 (Nat.le_refl 112) h_app h_lam h_pi h_bv h_let h_pj h_ww)
    (ConLecheX86.F2.Compose.KnotM.whnf_at_fuelTop M V.WL F)
    (ConLecheX86.F2.Compose.KnotM.inferMeetsM M V.WL F ConLecheX86.Model.knotFuel)
    (ConLecheX86.F2.Compose.KnotM.defeqMeetsM M V.WL F ConLecheX86.Model.knotFuel)

end ConLecheX86.F2.Compose.Closed.RecsKnotM
