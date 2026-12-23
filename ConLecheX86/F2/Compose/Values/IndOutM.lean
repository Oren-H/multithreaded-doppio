import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F11.Blk.IndDeclForms
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.F2.Compose.Values.IndOutOvl
import ConLecheX86.Compose.HostOf
import ConLecheX86.Prove.F11.Drv.TailLocal
import ConLecheX86.Prove.F11.Blk.GlueCb
import ConLecheX86.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F11.Blk.ArmBridgeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86 ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Model (Lim2)

namespace ConLecheX86.F2.Compose.Values.IndOutM

abbrev WM [X86WP.XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) :
    ConLecheX86.F2.Prove.F7.KView :=
  ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL

noncomputable abbrev KnM [X86WP.XHost] (L2 : Lim2) :
    ConLecheX86.Model.EnvV → Nat → Bool → ConLecheX86.Model.KnotH :=
  ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)

noncomputable def indOutWholeM_of {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version14.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V)
    (G : ConLecheX86.F2.Prove.F11.Blk.IndGlue (ConLecheX86.F2.Compose.TierM.tierOfMR M V) ConLecheX86.Prove.F11.Drv.TabsQV ConLecheX86.Prove.F11.Blk.GlueCb.bkW ConLecheX86.Prove.F11.Blk.GlueCb.faW ConLecheX86.Prove.F11.Blk.GlueCb.psW ConLecheX86.Prove.F11.Blk.CR0)
    (br : ConLecheX86.F2.Prove.F11.Blk.ArmBridgeR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M V.O V.LR) (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
      (ConLecheX86.F2.Prove.F11.Drv.envLinkE (WM M V)))
    (h_po : (ConLecheX86.F2.Prove.F11.Iota.ParamsOkI.paramsOkIC32
        (ConLecheX86.F2.Prove.F11.Drv.tierE (WM M V) (KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
          (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO) 4064).Meets 0
      (Kraken.Labels.label! "ib_params_ok"))
    (h_rb : (ConLecheX86.F2.Prove.F11.Blk.readBlockIC
        (ConLecheX86.F2.Prove.F11.Drv.tierE (WM M V) (KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
          (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO) 3984).Meets 0
      (Kraken.Labels.label! "ib_read_block"))
    (h_cb : (ConLecheX86.F2.Prove.F11.Drv.cbIC (WM M V) (KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
          (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO
        ConLecheX86.Prove.F11.Drv.TabsQV ConLecheX86.Prove.F11.Blk.GlueCb.bkW ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView (ConLecheX86.Prove.F11.Drv.PassPS ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView) 4000).Meets 0
      (Kraken.Labels.label! "ib_check_block"))
    (h_inst : (ConLecheX86.F2.Prove.F11.Blk.installIC
        (ConLecheX86.F2.Prove.F11.Drv.tierE (WM M V) (KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
          (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO) ConLecheX86.Prove.F11.Blk.CR0 ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView 4064).Meets 0
      (Kraken.Labels.label! "ib_install"))
    (h_brd : (ConLecheX86.F2.Prove.F11.Iota.blockReadsC
        (ConLecheX86.F2.Prove.F11.Drv.tierE (WM M V) (KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
          (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO)
        (ConLecheX86.F2.Prove.F11.Iota.crecV
          (ConLecheX86.F2.Prove.F11.Drv.tierE (WM M V) (KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
          (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO) L) 4000).Meets 0
      (Kraken.Labels.label! "ib_block_reads"))
    (h_ip : (ConLecheX86.F2.Prove.F11.Blk.installPrefixIC (WM M V) (KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
          (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO 4064).Meets 0
      (Kraken.Labels.label! "ib_install_prefix"))
    (h_rbl : ∀ (x : ConLecheX86.Prove.F9.Decl.KArgs (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M V.O V.LR).toIface)
        (b : List CInfoH) (nP : Nat), x.r = .indDecl b nP →
        (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M V.O V.LR).toIface.Live x.σ x.r →
        (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M V.O V.LR).toIface.Inv x.σ x.g →
        ConLecheX86.F2.Prove.F11.Blk.RbLive (br.toR x.σ.core).store
          ⟨x.S, ⟨x.d.bb, x.d.bw, x.d.top⟩, (x.d.dw.getD (4 * x.k + 3) 0#64).toNat, b, nP,
            br.toR x.σ.core⟩)
    (h_fresh : ConLecheX86.F2.Prove.F11.Drv.FreshPremise
        (ConLecheX86.F2.Prove.F11.Drv.tierE (WM M V) (KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
          (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO))
    (h_ews : ∀ (fe : EnvV) (im : ConLecheX86.F2.Prove.F7.KImg
          (ConLecheX86.F2.Prove.F11.Drv.tierE (WM M V) (KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
          (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO).V) (σ : RState),
        ConLecheX86.F2.Prove.F7.KRep
          (ConLecheX86.F2.Prove.F11.Drv.tierE (WM M V) (KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
          (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO).V fe im σ →
        (im.env : ConLecheX86.Prove.Env.EnvImg).ews.length < 2 ^ 32)
    (h_pal : ∀ (fe : EnvV) (im : ConLecheX86.F2.Prove.F7.KImg
          (ConLecheX86.F2.Prove.F11.Drv.tierE (WM M V) (KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
          (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO).V) (σ : RState) (cc : BitVec 64)
        (cij c : CInfoH) (cs : List CInfoH) (rl : RecRuleH),
        ConLecheX86.F2.Prove.F7.KRep
          (ConLecheX86.F2.Prove.F11.Drv.tierE (WM M V) (KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
          (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO).V fe im σ →
        (∀ c ∈ cs, ConLecheX86.Prove.F11.G2.CInfoLive σ.store c) →
        (∀ c ∈ cs, ∃ n, fe.findV σ.store n = some c) →
        fe.findV σ.store rl.ctor = some cij →
        c ∈ cs → rl ∈ ConLecheX86.Prove.F11.Iota.recRules c →
        (ConLecheX86.F2.Prove.F11.Iota.crecV (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L).crec im.env cc cij →
        ConLecheX86.Prove.F11.Iota.PALive σ.store cij rl) :
    ConLecheX86.F2.Prove.F11.Blk.IndOut (WM M V) (KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
          (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO
      (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M V.O V.LR)
      ConLecheX86.Prove.F11.Drv.TabsQV ConLecheX86.Prove.F11.Blk.GlueCb.bkW ConLecheX86.Prove.F11.Blk.GlueCb.faW ConLecheX86.Prove.F11.Blk.GlueCb.psW ConLecheX86.Prove.F11.Blk.CR0
      (ConLecheX86.F2.Prove.F11.Iota.crecV (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L) :=
  { br := br
    glue := G
    n1 := 4064
    n2 := 3984
    n3 := 4000
    n4 := 4064
    n5 := 4000
    n6 := 4064
    b1 := by omega
    b2 := by omega
    b3 := by omega
    b4 := by omega
    b5 := by omega
    b6 := by omega
    po := h_po
    rb := h_rb
    cb := h_cb
    inst := h_inst
    brd := h_brd
    ip := h_ip
    sw := fun _ _ => rfl
    ww := fun _ _ _ => rfl
    ws := fun _ => rfl
    ovl := ConLecheX86.F2.Compose.Values.IndOutOvl.ovl_tierE (WM M V) (KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
          (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO L
    fresh := h_fresh
    ews := h_ews
    pal := h_pal
    rbl := fun x b nP hr _hds _hda hl hinv => h_rbl x b nP hr hl hinv }

end ConLecheX86.F2.Compose.Values.IndOutM
