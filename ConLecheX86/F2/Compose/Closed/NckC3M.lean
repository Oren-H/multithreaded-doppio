import ConLecheX86Text.Version29
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.Nest.PosStated
import ConLecheX86.F2.Prove.F11.Nest.Keeps158
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.GrowGroupKC
import ConLecheX86.F2.Prove.F11.Nest.FrameMatesK
import ConLecheX86.F2.Prove.F11.Nest.FrameMatesAtF2
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.NestState.CtorNfC
import ConLecheX86.F2.Prove.F11.NestState.CtorNfKC
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.F11.G0.Alloc
import ConLecheX86.F2.Prove.F11.G0.NameNodup
import ConLecheX86.F2.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.F9.F9ResolveM
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Compose.Bridge.KeptLbvM
import ConLecheX86.F2.Compose.Bridge.KnotArmsM
import ConLecheX86.F2.Compose.Bridge.OpenPisEC
import ConLecheX86.F2.Compose.Bridge.RfvK
import ConLecheX86.F2.Compose.Bridge.RfvCtorNf
import ConLecheX86.F2.Compose.Bridge.RfvTopKM
import ConLecheX86.F2.Compose.Bridge.WalkFitM
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Compose.Bridge.FvarRangeKM
import ConLecheX86.F2.Compose.Closed.PartCallees
import ConLecheX86.F2.Compose.Closed.NestShareHwfM
import ConLecheX86.F2.Compose.Closed.NestC3PlacedM
import ConLecheX86.F2.Compose.Closed.ESortHesM
import ConLecheX86.F2.Compose.Closed.NestFsC3M
import ConLecheX86.F2.Compose.Closed.G0C3
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.Env.EnvFindText

open Kraken.X64

set_option autoImplicit false

open Kraken.X64.Parser
open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.Model (Lim2)

namespace ConLecheX86.F2.Compose.Closed.NckC3M

theorem seedsKC_c3M
    (seeds_c3M : ∀ (M : LMap) (V : Views),
      ∀ [XHost] [HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata] (nK : Nat), nK ≤ 1024 →
      (∀ mode, (ConLecheX86.F2.Prove.F11.Nest.instTypeKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) mode
        1024).Meets 0 (Kraken.Labels.label! "ib_nest_inst_type")) →
      (ConLecheX86.F2.Prove.F11.Nest.nckC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nK).Meets 0
        (Kraken.Labels.label! "ib_nest_cont_key") →
      (ConLecheX86.F2.Prove.F11.Nest.seedsKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
        (Kraken.Labels.label! "ib_nest_seeds"))
    (nest_seven : ∀ (M : LMap) {Lb : Nat} (_hM : M.Is Lb) (V : Views),
      ∀ [XHost] [HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata],
      (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "whnf") →
      (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "infer") →
      (ConLecheX86.F2.Prove.F7.defeqC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "defeq") →
      (ConLecheX86.F2.Prove.F11.Nest.nckC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 256).Meets 0
        (Kraken.Labels.label! "ib_nest_cont_key"))
    (hit_c3M : ∀ [XHost] [HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata] {M : LMap} {Lb : Nat}
      (_hM : M.Is Lb) (V : Views)
      (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V)
      (_hft : ∀ mode : ConLeche.CheckMode,
        (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) mode L 944).Meets 0
          (Kraken.Labels.label! "ib_family_telescope")),
      ∀ mode : ConLeche.CheckMode,
        (ConLecheX86.F2.Prove.F11.Nest.instTypeKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) mode 1024).Meets 0
          (Kraken.Labels.label! "ib_nest_inst_type"))
    (famTele_c3M_closed : ∀ [XHost] {ro : Program} {M : LMap} {Lb : Nat} (_hM : M.Is Lb) {L2 : Lim2}
      (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2) [HostOf ConLecheX86.Text.Version29.code ro]
      (T : ConLecheX86.F2.Prove.F11.TierI), T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw →
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat), 112 ≤ nd →
      (ConLecheX86.F2.Prove.F7.whnfC T.V T.K ConLecheX86.Model.knotFuel).Meets 0 (Kraken.Labels.label! "whnf") →
      ∀ mode : ConLeche.CheckMode,
        (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK T mode L nd).Meets 0 (Kraken.Labels.label! "ib_family_telescope"))
    (M : LMap) {Lb : Nat} (hM : M.Is Lb) (V : Views) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata],
      (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "whnf") →
      (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "infer") →
      (ConLecheX86.F2.Prove.F7.defeqC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "defeq") →
      (ConLecheX86.F2.Prove.F11.Nest.seedsKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
        (Kraken.Labels.label! "ib_nest_seeds") := by
  intro _ _ hwh hin hdq
  have hV : (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL :=
    ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL
  let EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V :=
    ConLecheX86.F2.Prove.F9.UcM.envLinkWholeM M V.WL
  exact seeds_c3M M V 256 (by decide)
    (hit_c3M hM V EL
      (famTele_c3M_closed (ro := ConLecheX86.Text.Version29.rodata) hM V.WL
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV EL 944 (by decide) hwh))
    (nest_seven M hM V hwh hin hdq)

end ConLecheX86.F2.Compose.Closed.NckC3M
