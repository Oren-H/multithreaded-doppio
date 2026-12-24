import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.Prove.F11.Blk.GlueCb
import ConLecheX86.Prove.F11.Drv.TailLocal
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.ValueViewsM
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Values.IndOutM
import ConLecheX86.F2.Compose.Values.ArmSplitM
import ConLecheX86.F2.Compose.Closed.ib_params_ok
import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.F2.Prove.F11.Blk.IndDeclForms
import ConLecheX86.F2.Prove.F11.Drv.PassRec
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Compose.Values.ArmSplitWholeR
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F11.Blk.ArmBridgeR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.F2.Compose.Values.ArmSplitMText

open Kraken.X64

set_option autoImplicit false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.Values.IndOutM (WM KnM)

namespace ConLecheX86.F2.Compose.Values.IndAtM

noncomputable abbrev AW [XHost] (M : LMap) (V : ConLecheX86.F2.Compose.Views) :
    ConLecheX86.F2.Prove.F9.Arms.ArmsIR :=
  ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M V.O V.LR

noncomputable abbrev TM [XHost] (M : LMap) (V : ConLecheX86.F2.Compose.Views) :
    ConLecheX86.F2.Prove.F11.TierI :=
  ConLecheX86.F2.Compose.TierM.tierOfMR M V

structure CalleesS : Type 1 where
  ib_check_ind_decl_c3 : ∀ {code ro : Program} [XHost] [HostOf code ro]
    (A : ConLecheX86.F2.Prove.F9.Arms.ArmsIR)
    (W : ConLecheX86.F2.Prove.F7.KView) (Kn : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = ConLecheX86.F2.Prove.F11.indCtxK Kn I.checkConstantVal false)
    (hN : ∀ S B x, X86WP.Heap.SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
    (QV : ConLecheX86.Prove.F11.Drv.TablesView) (BK : ConLecheX86.Prove.F11.Drv.BlockRel)
    (FA : ConLecheX86.Prove.F11.Drv.FlagsView) (PS : ConLecheX86.Prove.F11.Drv.PassShapeB)
    (CR : (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V.Env → BitVec 64 → CInfoH → Prop)
    (CV : ConLecheX86.F2.Prove.F11.Iota.CrecV (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN)),
    ConLecheX86.F2.Prove.F9.Arms.AtDeclR A → ∀ {k : Nat},
    XInfixAt ConLecheX86.Text.F2.fn.ib_check_ind_decl k →
    ConLecheX86.F2.Prove.F11.Blk.IndOut W Kn I hI hN A QV BK FA PS CR CV →
    (ConLecheX86.F2.Prove.F9.Arms.armCR A 6).Meets 0 (Kraken.Labels.label! "ib_check_ind_decl")
  indGlueWholeM_of : ∀ [XHost] (M : LMap) (V : ConLecheX86.F2.Compose.Views),
    ConLecheX86.F2.Prove.F11.Blk.IndGlue (TM M V) ConLecheX86.Prove.F11.Drv.TabsQV
      ConLecheX86.Prove.F11.Blk.GlueCb.bkW ConLecheX86.Prove.F11.Blk.GlueCb.faW
      ConLecheX86.Prove.F11.Blk.GlueCb.psW ConLecheX86.Prove.F11.Blk.CR0
  armBridge_wholeM_of_split : ∀ [XHost] (M : LMap) (V : ConLecheX86.F2.Compose.Views),
    ConLecheX86.F2.Compose.Values.ArmSplit.SplitTR (AW M V) (TM M V)
      (ConLecheX86.F2.Prove.F11.Drv.envLinkE (WM M V)) id (fun _ r => r) →
    ConLecheX86.F2.Prove.F11.Blk.ArmBridgeR (AW M V) (TM M V)
      (ConLecheX86.F2.Prove.F11.Drv.envLinkE (WM M V))
  ib_block_reads_c3M_closed : ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (M : LMap) (V : ConLecheX86.F2.Compose.Views) {ℓ : Nat}, M.Is ℓ →
    ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (TM M V).V) (nd : Nat), 144 ≤ nd →
    (ConLecheX86.F2.Prove.F11.Iota.blockReadsC (TM M V)
        (ConLecheX86.F2.Prove.F11.Iota.crecV (TM M V) L) (240 + nd)).Meets 0
      (Kraken.Labels.label! "ib_block_reads")
  /-- record `Prove.F11.Blk.rbl_wholeM` -/
  rbl_wholeM : ∀ [XHost] (M : LMap) {L2 : Lim2} (O : ConLecheX86.F2.Prove.F9.IfaceWhole.Outer L2)
    {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    (L : ConLecheX86.F2.Prove.F9.IfaceWhole.IfaceWholeLawsR L2 rd room cap preB)
    {T : ConLecheX86.F2.Prove.F11.TierI} {EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V}
    (br : ConLecheX86.F2.Prove.F11.Blk.ArmBridgeR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) T EL)
    (x : ConLecheX86.Prove.F9.Decl.KArgs (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).toIface)
    (b : List CInfoH) (nP : Nat), x.r = .indDecl b nP →
    (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).toIface.Live x.σ x.g x.r →
    (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).toIface.Inv x.σ x.g →
    ConLecheX86.F2.Prove.F11.Blk.RbLive (br.toR x.σ.core).store
      ⟨x.S, ⟨x.d.bb, x.d.bw, x.d.top⟩, (x.d.dw.getD (4 * x.k + 3) 0#64).toNat, b, nP, br.toR x.σ.core⟩
  indOutWholeM_of : ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version26.code ro]
    (M : LMap) (V : ConLecheX86.F2.Compose.Views)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (TM M V).V)
    (_G : ConLecheX86.F2.Prove.F11.Blk.IndGlue (TM M V) ConLecheX86.Prove.F11.Drv.TabsQV
      ConLecheX86.Prove.F11.Blk.GlueCb.bkW ConLecheX86.Prove.F11.Blk.GlueCb.faW
      ConLecheX86.Prove.F11.Blk.GlueCb.psW ConLecheX86.Prove.F11.Blk.CR0)
    (br : ConLecheX86.F2.Prove.F11.Blk.ArmBridgeR (AW M V) (TM M V)
      (ConLecheX86.F2.Prove.F11.Drv.envLinkE (WM M V)))
    (_h_po : (ConLecheX86.F2.Prove.F11.Iota.ParamsOkI.paramsOkIC32
        (ConLecheX86.F2.Prove.F11.Drv.tierE (WM M V) (KnM V.L2) (TM M V).I (TM M V).I_eq
          (TM M V).cells_noRO) 4064).Meets 0
      (Kraken.Labels.label! "ib_params_ok"))
    (_h_rb : (ConLecheX86.F2.Prove.F11.Blk.readBlockIC
        (ConLecheX86.F2.Prove.F11.Drv.tierE (WM M V) (KnM V.L2) (TM M V).I (TM M V).I_eq
          (TM M V).cells_noRO) 3984).Meets 0
      (Kraken.Labels.label! "ib_read_block"))
    (_h_cb : (ConLecheX86.F2.Prove.F11.Drv.cbIC (WM M V) (KnM V.L2) (TM M V).I (TM M V).I_eq
        (TM M V).cells_noRO ConLecheX86.Prove.F11.Drv.TabsQV ConLecheX86.Prove.F11.Blk.GlueCb.bkW
        ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView
        (ConLecheX86.F2.Prove.F11.Drv.PassPS ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView) 4000).Meets 0
      (Kraken.Labels.label! "ib_check_block"))
    (_h_inst : (ConLecheX86.F2.Prove.F11.Blk.installIC
        (ConLecheX86.F2.Prove.F11.Drv.tierE (WM M V) (KnM V.L2) (TM M V).I (TM M V).I_eq
          (TM M V).cells_noRO) ConLecheX86.Prove.F11.Blk.CR0
        ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView 4064).Meets 0
      (Kraken.Labels.label! "ib_install"))
    (_h_brd : (ConLecheX86.F2.Prove.F11.Iota.blockReadsC
        (ConLecheX86.F2.Prove.F11.Drv.tierE (WM M V) (KnM V.L2) (TM M V).I (TM M V).I_eq
          (TM M V).cells_noRO)
        (ConLecheX86.F2.Prove.F11.Iota.crecV
          (ConLecheX86.F2.Prove.F11.Drv.tierE (WM M V) (KnM V.L2) (TM M V).I (TM M V).I_eq
            (TM M V).cells_noRO) L) 4000).Meets 0
      (Kraken.Labels.label! "ib_block_reads"))
    (_h_ip : (ConLecheX86.F2.Prove.F11.Blk.installPrefixIC (WM M V) (KnM V.L2) (TM M V).I
        (TM M V).I_eq (TM M V).cells_noRO 4064).Meets 0
      (Kraken.Labels.label! "ib_install_prefix"))
    (_h_rbl : ∀ (x : ConLecheX86.Prove.F9.Decl.KArgs (AW M V).toIface)
        (b : List CInfoH) (nP : Nat), x.r = .indDecl b nP →
        (AW M V).toIface.Live x.σ x.g x.r →
        (AW M V).toIface.Inv x.σ x.g →
        ConLecheX86.F2.Prove.F11.Blk.RbLive (br.toR x.σ.core).store
          ⟨x.S, ⟨x.d.bb, x.d.bw, x.d.top⟩, (x.d.dw.getD (4 * x.k + 3) 0#64).toNat, b, nP,
            br.toR x.σ.core⟩),
    ConLecheX86.F2.Prove.F11.Blk.IndOut (WM M V) (KnM V.L2) (TM M V).I (TM M V).I_eq
      (TM M V).cells_noRO (AW M V)
      ConLecheX86.Prove.F11.Drv.TabsQV ConLecheX86.Prove.F11.Blk.GlueCb.bkW
      ConLecheX86.Prove.F11.Blk.GlueCb.faW ConLecheX86.Prove.F11.Blk.GlueCb.psW
      ConLecheX86.Prove.F11.Blk.CR0
      (ConLecheX86.F2.Prove.F11.Iota.crecV (TM M V) L)

/-- **The named hypotheses** of this file: `CalleesS` and the split at the composition's views. -/
structure Callees extends CalleesS where
  split_viewsAt : ∀ [XHost] (M : LMap) {Lw : Nat} (hM : M.Is Lw) (n : Nat),
    ConLecheX86.F2.Compose.Values.ArmSplit.SplitTR
      (AW M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n))
      (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n))
      (ConLecheX86.F2.Prove.F11.Drv.envLinkE (WM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)))
      id (fun _ r => r)

theorem ind_ofM [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] (H : Callees)
    (M : LMap) {ℓ : Nat} (hM : M.Is ℓ) (V : ConLecheX86.F2.Compose.Views)
    (hs : ConLecheX86.F2.Compose.Values.ArmSplit.SplitTR (AW M V) (TM M V)
      (ConLecheX86.F2.Prove.F11.Drv.envLinkE (WM M V)) id (fun _ r => r))
    (h_rb : (ConLecheX86.F2.Prove.F11.Blk.readBlockIC
        (ConLecheX86.F2.Prove.F11.Drv.tierE (WM M V) (KnM V.L2) (TM M V).I (TM M V).I_eq
          (TM M V).cells_noRO) 3984).Meets 0
      (Kraken.Labels.label! "ib_read_block"))
    (h_cb : (ConLecheX86.F2.Prove.F11.Drv.cbIC (WM M V) (KnM V.L2) (TM M V).I (TM M V).I_eq
        (TM M V).cells_noRO ConLecheX86.Prove.F11.Drv.TabsQV ConLecheX86.Prove.F11.Blk.GlueCb.bkW
        ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView
        (ConLecheX86.F2.Prove.F11.Drv.PassPS ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView) 4000).Meets 0
      (Kraken.Labels.label! "ib_check_block"))
    (h_inst : (ConLecheX86.F2.Prove.F11.Blk.installIC
        (ConLecheX86.F2.Prove.F11.Drv.tierE (WM M V) (KnM V.L2) (TM M V).I (TM M V).I_eq
          (TM M V).cells_noRO) ConLecheX86.Prove.F11.Blk.CR0
        ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView 4064).Meets 0
      (Kraken.Labels.label! "ib_install"))
    (h_ip : (ConLecheX86.F2.Prove.F11.Blk.installPrefixIC (WM M V) (KnM V.L2) (TM M V).I
        (TM M V).I_eq (TM M V).cells_noRO 4064).Meets 0
      (Kraken.Labels.label! "ib_install_prefix")) :
    (ConLecheX86.Prove.F9.Decl.kindC (AW M V).toIface (some 6)).Meets 0
      (Kraken.Labels.label! "ib_check_ind_decl") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Inst1_ib_check_ind_decl
  obtain ⟨_, h_po⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_IbParams1_ib_params_ok
  let L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (TM M V).V := ConLecheX86.F2.Prove.F11.Drv.envLinkE (WM M V)
  let br := H.armBridge_wholeM_of_split M V hs
  have hio := H.indOutWholeM_of (ro := ConLecheX86.Text.Version26.rodata) M V L
    (H.indGlueWholeM_of M V) br
    (ConLecheX86.F2.Compose.Closed.ib_params_ok_closed (code := ConLecheX86.Text.Version26.code)
      (ro := ConLecheX86.Text.Version26.rodata) _ h_po 4064)
    h_rb h_cb h_inst
    (H.ib_block_reads_c3M_closed M V hM L 3760 (by omega))
    h_ip
    (fun x b nP hr hl hinv => H.rbl_wholeM M V.O V.LR br x b nP hr hl hinv)
  exact H.ib_check_ind_decl_c3 (code := ConLecheX86.Text.Version26.code) (ro := ConLecheX86.Text.Version26.rodata)
    (AW M V) (WM M V) (KnM V.L2) (TM M V).I (TM M V).I_eq (TM M V).cells_noRO
    ConLecheX86.Prove.F11.Drv.TabsQV ConLecheX86.Prove.F11.Blk.GlueCb.bkW
    ConLecheX86.Prove.F11.Blk.GlueCb.faW ConLecheX86.Prove.F11.Blk.GlueCb.psW
    ConLecheX86.Prove.F11.Blk.CR0
    (ConLecheX86.F2.Prove.F11.Iota.crecV (TM M V) L)
    (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole_atDecl M V.O V.LR) hk hio

theorem ind_atM [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] (H : Callees)
    (M : LMap) {Lw : Nat} (hM : M.Is Lw) (n : Nat)
    (h_rb : (ConLecheX86.F2.Prove.F11.Blk.readBlockIC
        (ConLecheX86.F2.Prove.F11.Drv.tierE (WM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n))
          (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2)
          (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I
          (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq
          (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO) 3984).Meets 0
      (Kraken.Labels.label! "ib_read_block"))
    (h_cb : (ConLecheX86.F2.Prove.F11.Drv.cbIC (WM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n))
        (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2)
        (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I
        (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq
        (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO
        ConLecheX86.Prove.F11.Drv.TabsQV ConLecheX86.Prove.F11.Blk.GlueCb.bkW
        ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView
        (ConLecheX86.F2.Prove.F11.Drv.PassPS ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView) 4000).Meets 0
      (Kraken.Labels.label! "ib_check_block"))
    (h_inst : (ConLecheX86.F2.Prove.F11.Blk.installIC
        (ConLecheX86.F2.Prove.F11.Drv.tierE (WM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n))
          (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2)
          (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I
          (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq
          (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO) ConLecheX86.Prove.F11.Blk.CR0
        ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView 4064).Meets 0
      (Kraken.Labels.label! "ib_install"))
    (h_ip : (ConLecheX86.F2.Prove.F11.Blk.installPrefixIC
        (WM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n))
        (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2)
        (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I
        (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq
        (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO 4064).Meets 0
      (Kraken.Labels.label! "ib_install_prefix")) :
    (ConLecheX86.Prove.F9.Decl.kindC
        (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M (ConLecheX86.F2.Compose.ValueM.outerAt (M.lim2 n) M Lw)
          (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).LR).toIface (some 6)).Meets 0
      (Kraken.Labels.label! "ib_check_ind_decl") :=
  ind_ofM H M hM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n) (H.split_viewsAt M hM n)
    h_rb h_cb h_inst h_ip

def CalleesS.withSplit (H : CalleesS) (hcIb : ∀ {M : LMap} {L : Nat}, M.Is L → M.cIb ≤ 2 ^ 30) :
    Callees :=
  { H with
    split_viewsAt := fun (_ : XHost) M {_Lw} hM n =>
      ConLecheX86.F2.Compose.Values.ArmSplitM.split_viewsAt hcIb M hM n }

/-- **`ind_atM` with the split closed** (the knot's closing of this row): the named hypotheses are `CalleesS`
and the split provider's own `hcIb`. -/
theorem ind_atM_c [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] (H : CalleesS)
    (hcIb : ∀ {M : LMap} {L : Nat}, M.Is L → M.cIb ≤ 2 ^ 30)
    (M : LMap) {Lw : Nat} (hM : M.Is Lw) (n : Nat)
    (h_rb : (ConLecheX86.F2.Prove.F11.Blk.readBlockIC
        (ConLecheX86.F2.Prove.F11.Drv.tierE (WM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n))
          (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2)
          (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I
          (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq
          (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO) 3984).Meets 0
      (Kraken.Labels.label! "ib_read_block"))
    (h_cb : (ConLecheX86.F2.Prove.F11.Drv.cbIC (WM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n))
        (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2)
        (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I
        (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq
        (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO
        ConLecheX86.Prove.F11.Drv.TabsQV ConLecheX86.Prove.F11.Blk.GlueCb.bkW
        ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView
        (ConLecheX86.F2.Prove.F11.Drv.PassPS ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView) 4000).Meets 0
      (Kraken.Labels.label! "ib_check_block"))
    (h_inst : (ConLecheX86.F2.Prove.F11.Blk.installIC
        (ConLecheX86.F2.Prove.F11.Drv.tierE (WM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n))
          (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2)
          (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I
          (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq
          (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO) ConLecheX86.Prove.F11.Blk.CR0
        ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView 4064).Meets 0
      (Kraken.Labels.label! "ib_install"))
    (h_ip : (ConLecheX86.F2.Prove.F11.Blk.installPrefixIC
        (WM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n))
        (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2)
        (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I
        (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq
        (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO 4064).Meets 0
      (Kraken.Labels.label! "ib_install_prefix")) :
    (ConLecheX86.Prove.F9.Decl.kindC
        (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M (ConLecheX86.F2.Compose.ValueM.outerAt (M.lim2 n) M Lw)
          (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).LR).toIface (some 6)).Meets 0
      (Kraken.Labels.label! "ib_check_ind_decl") :=
  ind_atM (H.withSplit hcIb) M hM n h_rb h_cb h_inst h_ip

end ConLecheX86.F2.Compose.Values.IndAtM
