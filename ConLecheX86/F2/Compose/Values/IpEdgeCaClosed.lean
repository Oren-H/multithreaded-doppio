import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.ValueViewsM
import ConLecheX86.F2.Compose.Values.IndOutM
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Compose.Closed.CapsC3
import ConLecheX86.F2.Compose.Closed.PartCapsC3
import ConLecheX86.F2.Compose.Closed.PartDis
import ConLecheX86.F2.Compose.F11Edges.Part156
import ConLecheX86.F2.Compose.Bridge.OvlM
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Compose.ValueViewsMText

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.Values.IndOutM (WM KnM)

namespace ConLecheX86.F2.Compose.Values.IpEdgeCaClosed

theorem ib_caps_at_closedM [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lw : Nat} (hM : M.Is Lw) (n : Nat) :
    (ConLecheX86.F2.Prove.F11.G2.capsC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL) (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO)
          ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView 3904).Meets 0 (Kraken.Labels.label! "ib_caps_at") :=
  ConLecheX86.F2.Compose.Closed.CapsC3.ib_caps_at_c3
    @ConLecheX86.F2.Compose.Closed.PartCapsC3.ib_caps_at_closed_c3
    ConLecheX86.F2.Compose.Closed.Part292.ib_flags_at_closed_dis _ 3904 (by omega)

theorem ib_install_edge_closedM [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lw : Nat} (hM : M.Is Lw) (n : Nat) :
    (∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version26.fn.ovl_push k →
        ConLecheX86.F2.Prove.Env.ovlPushC.Meets 0 (Kraken.Labels.label! "ovl_push")) →
      ∀ {k k_op : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_install k →
      XInfixAt ConLecheX86.Text.Version26.fn.ovl_push k_op →
      (ConLecheX86.F2.Prove.F11.G2.allocIC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL) (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO) 3904).Meets 0
          (Kraken.Labels.label! "ib_alloc") →
      (ConLecheX86.F2.Prove.F11.G2.isRecC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL) (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO)).Meets 0
          (Kraken.Labels.label! "ib_is_rec") →
      (ConLecheX86.F2.Prove.F11.G2.capsC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL) (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO)
          ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView 3904).Meets 0 (Kraken.Labels.label! "ib_caps_at") →
      (ConLecheX86.F2.Prove.F11.Tbl.recFireC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL) (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO) 3904).Meets 0
          (Kraken.Labels.label! "ib_rec_fire") →
      (ConLecheX86.F2.Prove.F11.Blk.crecMakeGIC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL)
        (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO 3904).Meets 0 (Kraken.Labels.label! "ib_crec_make") →
      (ConLecheX86.F2.Prove.F11.Blk.installIC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL) (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO)
          ConLecheX86.Prove.F11.Blk.CR0 ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView 4064).Meets 0
        (Kraken.Labels.label! "ib_install") := by
  intro f_op k k_op hk h_op hA hIR hCA hRF hCM
  exact ConLecheX86.F2.Compose.F11Edges.Part156.edge_ib_install__ovl_push f_op hk _ _ _ _ _
    (ConLecheX86.F2.Compose.Bridge.OvlM.ovlLaws_wholeM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL)
    ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView 4064 3904 (by omega) h_op hA hIR hCA hRF hCM

end ConLecheX86.F2.Compose.Values.IpEdgeCaClosed
