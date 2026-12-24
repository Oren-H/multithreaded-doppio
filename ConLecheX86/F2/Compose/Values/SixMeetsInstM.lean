import ConLecheX86Text.Version29
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Bridge.Alloc
import ConLecheX86.F2.Prove.F11.G0.Alloc
import ConLecheX86.F2.Prove.Env.OvlPush
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.Prove.F11.Iota.FlagsAtForms
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Prove.Env.OvlPushText

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86 ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Values.SixMeetsM

set_option linter.unusedVariables false

theorem inst_meets_cM [XHost] {ro : Program} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}
    (hM : M.Is Lb) (V : ConLecheX86.F2.Compose.Views)
    (Kn : ConLecheX86.Model.EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = ConLecheX86.F2.Prove.F11.indCtxK Kn I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) S B x))
    [HostOf ConLecheX86.Text.Version29.code ro]
    (hEdge : (∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version29.fn.ovl_push k →
        ConLecheX86.F2.Prove.Env.ovlPushC.Meets 0 (Kraken.Labels.label! "ovl_push")) →
      ∀ {k k_op : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_install k →
      XInfixAt ConLecheX86.Text.Version29.fn.ovl_push k_op →
      (ConLecheX86.F2.Prove.F11.G2.allocIC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) Kn I hI hN) 3904).Meets 0
          (Kraken.Labels.label! "ib_alloc") →
      (ConLecheX86.F2.Prove.F11.G2.isRecC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) Kn I hI hN)).Meets 0
          (Kraken.Labels.label! "ib_is_rec") →
      (ConLecheX86.F2.Prove.F11.G2.capsC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) Kn I hI hN)
          ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView 3904).Meets 0 (Kraken.Labels.label! "ib_caps_at") →
      (ConLecheX86.F2.Prove.F11.Tbl.recFireC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) Kn I hI hN) 3904).Meets 0
          (Kraken.Labels.label! "ib_rec_fire") →
      (ConLecheX86.F2.Prove.F11.Blk.crecMakeGIC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        Kn I hI hN 3904).Meets 0 (Kraken.Labels.label! "ib_crec_make") →
      (ConLecheX86.F2.Prove.F11.Blk.installIC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) Kn I hI hN)
          ConLecheX86.Prove.F11.Blk.CR0 ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView 4064).Meets 0
        (Kraken.Labels.label! "ib_install"))
    (hIR : (ConLecheX86.F2.Prove.F11.G2.isRecC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) Kn I hI hN)).Meets 0
          (Kraken.Labels.label! "ib_is_rec"))
    (hCA : (ConLecheX86.F2.Prove.F11.G2.capsC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) Kn I hI hN)
          ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView 3904).Meets 0 (Kraken.Labels.label! "ib_caps_at"))
    (hRF : (ConLecheX86.F2.Prove.F11.Tbl.recFireC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) Kn I hI hN) 3904).Meets 0
          (Kraken.Labels.label! "ib_rec_fire"))
    (hCM : (ConLecheX86.F2.Prove.F11.Blk.crecMakeGIC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        Kn I hI hN 3904).Meets 0 (Kraken.Labels.label! "ib_crec_make")) :
    (ConLecheX86.F2.Prove.F11.Blk.installIC
        (ConLecheX86.F2.Prove.F11.Drv.tierE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) Kn I hI hN)
        ConLecheX86.Prove.F11.Blk.CR0
        ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView 4064).Meets 0
      (Kraken.Labels.label! "ib_install") := by
  obtain ⟨_, h_in⟩ := HostOf.placed (ro := ro)
    (ConLecheX86.F2.Compose.CutTieC3.F11Inst1_ib_install_c3 ▸ ConLecheX86.F2.Compose.Placed3.inf3_ib_install)
  obtain ⟨_, h_al⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_alloc
  obtain ⟨_, h_op⟩ := HostOf.placed (ro := ro)
    (ConLecheX86.F2.Compose.CutTieC3.G6a1_ovl_push_c3 ▸ ConLecheX86.F2.Compose.Placed3.inf3_ovl_push)
  obtain ⟨_, h_xe⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_x2_ends
  exact hEdge (fun hk => ConLecheX86.F2.Prove.Env.OvlPush.ovl_push_meets hk h_xe) h_in h_op
    (ConLecheX86.F2.Compose.Bridge.allocIC_of_ibAllocC
      (ConLecheX86.F2.Prove.F11.Blk.envTier (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) Kn I hI hN) 3904
      (ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 h_al))
    hIR hCA hRF hCM

end ConLecheX86.F2.Compose.Values.SixMeetsM
