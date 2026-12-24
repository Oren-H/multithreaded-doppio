import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Values.IndAtIpM
import ConLecheX86.F2.Compose.Values.IndAtLeavesM
import ConLecheX86.F2.Compose.Values.IndAtCbM
import ConLecheX86.F2.Compose.Values.IndAtM
import ConLecheX86.F2.Compose.Supply.GivenIMc
import ConLecheX86.F2.Compose.Supply.ArmsAtMap
import ConLecheX86.F2.Compose.FrPost.CellsMEntry
import ConLecheX86.F2.Compose.Closed.ib_ctor_groups
import ConLecheX86.F2.Compose.Closed.NestKeepM
import ConLecheX86.F2.Compose.Supply.CbPsPortsMDis
import ConLecheX86.F2.Compose.Values.ParamLevelsM
import ConLecheX86.F2.Compose.Closed.F1194M
import ConLecheX86.F2.Compose.Closed.C3a
import ConLecheX86.F2.Compose.Supply.CbProdMClosed
import ConLecheX86.F2.Compose.Supply.CbFlMClosed
import ConLecheX86.F2.Compose.Values.More3RMClosed
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Closed.CDClosed
import ConLecheX86.F2.Compose.Closed.env_install_block
import ConLecheX86.F2.Compose.Bridge.InstBridgeWholeM
import ConLecheX86.F2.Compose.Supply.OvlPopM
import ConLecheX86.F2.Compose.Values.IndDeclC3
import ConLecheX86.F2.Compose.Values.IndGlueMDis
import ConLecheX86.F2.Compose.Values.ArmBridgeWholeM
import ConLecheX86.F2.Compose.Closed.BrdTopM
import ConLecheX86.F2.Compose.Closed.RrClosed
import ConLecheX86.F2.Prove.F11.Iota.AnnIdent
import ConLecheX86.F2.Prove.F11.Iota.PartsOf
import ConLecheX86.F2.Prove.F11.Iota.RecOfTele
import ConLecheX86.F2.Compose.Bridge.B20CMDis
import ConLecheX86.F2.Prove.F11.Blk.IndOutRblWholeM
import ConLecheX86.F2.Compose.Values.IndOutM
import ConLecheX86.F2.Compose.Values.IndOutMPal
import ConLecheX86.F2.Compose.Values.IndOutMFresh
import ConLecheX86.F2.Prove.F11.Drv.FreshProducer
import ConLecheX86.F2.Compose.Values.MapPiecesM
import ConLecheX86.F2.Compose.Supply.FreshAsm
import ConLecheX86.F2.Compose.Supply.Ews
import ConLecheX86.F2.Prove.F11.Blk.IndDeclMeets160
import ConLecheX86.F2.Compose.Values.IpEdgeCaClosed
import ConLecheX86.F2.Compose.Supply.CbFillMClosed
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.F11.Iota.AnnIdentText
import ConLecheX86.F2.Compose.Values.IndOutMText

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86 ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F11.Drv (BlockRel TabsQV PassRecG TailPL PassPS)
open ConLecheX86.F2.Compose.Values.IndOutM (WM KnM)
open ConLecheX86.F2.Compose.ValueM (MapAt viewsAt)
open ConLecheX86.F2.Compose.Supply.ArmsAtMap (armsAt)
open ConLecheX86.F2.Compose.Supply.GivenIMc (FRmAt HPsAt HTlAt)

namespace ConLecheX86.F2.Compose.Supply.IndAtK

local notation "FAv" => ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView
local notation "TM" => ConLecheX86.F2.Compose.TierM.tierOfMR

theorem hPO_closed [XHost] : ConLecheX86.F2.Compose.Closed.BrdTopM.HPartsOf := by
  intro T _k hk nd hnd hal hsp hll hpt hsl hsf hdv
  exact ConLecheX86.F2.Prove.F11.Iota.PartsOf.ib_iota_parts_of_meets T hk nd hnd hal hsp hll hpt hsl hsf hdv

theorem hPT_closed [XHost] : ConLecheX86.F2.Compose.Closed.BrdTopM.HPiTele := by
  intro T _k hk
  exact ConLecheX86.F2.Prove.F11.Iota.RecOf.Tele.ib_pi_tele_meets T hk

theorem hAI_closed [XHost] : ConLecheX86.F2.Compose.Closed.BrdTopM.HAnnIdent := by
  intro T W hV _k hk nd n hf hb hs hns
  exact ConLecheX86.F2.Prove.F11.Iota.Parts.ib_ann_ident_meets T W hV hk nd n hf hb hs hns

theorem hLL_closed : ConLecheX86.F2.Compose.Closed.BrdTopM.HLiftLoose := by
  intro _ M _L2 L _ _ _ T hV _mk _nd hnd hmk hwfit hD _k hk cal
  exact ConLecheX86.F2.Compose.Bridge.B20CMDis.liftLooseCK_meetsM M L T hV hnd hmk hwfit hD hk cal

noncomputable def calleesK :
    ConLecheX86.F2.Compose.Values.IndAtM.CalleesS where
  ib_check_ind_decl_c3 := @ConLecheX86.F2.Compose.Values.PartInd.ib_check_ind_decl_c3
    ConLecheX86.F2.Prove.F11.Blk.ib_check_ind_decl_meets160
  indGlueWholeM_of := @ConLecheX86.F2.Compose.Values.IndGlueMDis.indGlueWholeM_of_closed
  armBridge_wholeM_of_split := fun M V hs =>
    ConLecheX86.F2.Compose.Values.ArmBridgeWholeM.armBridge_wholeM_of_split M V hs
  ib_block_reads_c3M_closed := by
    intro _ _ M V _ hMap L nd hnd
    exact ConLecheX86.F2.Compose.Closed.BrdTopM.ib_block_reads_c3M_closed
      (ConLecheX86.F2.Compose.Closed.RrClosed.rr_of hAI_closed) ConLecheX86.F2.Compose.Closed.RrClosed.hBR_closed
      hPO_closed hPT_closed hLL_closed
      M V hMap L nd hnd
  rbl_wholeM := ConLecheX86.F2.Prove.F11.Blk.RblWholeMCallee.rbl_wholeM_callee
  indOutWholeM_of := by
    intro ro _ _ M V L G br h_po h_rb h_cb h_inst h_brd h_ip h_rbl
    exact ConLecheX86.F2.Compose.Values.IndOutM.indOutWholeM_of (ro := ro) M V L G br h_po h_rb h_cb h_inst
      h_brd h_ip h_rbl
      (ConLecheX86.F2.Compose.Values.IndOutMFresh.fresh_wholeM M V)
      (ConLecheX86.F2.Compose.Supply.Ews.ews_tierE _ _ _ _)
      (ConLecheX86.F2.Compose.Values.IndOutMPal.pal_wholeM M V L)

theorem ind_atK [XHost]
    :
    ∀ [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] (P : MapAt) (n : Nat),
      FRmAt P n → HPsAt P n → HTlAt P n →
      (ConLecheX86.Prove.F9.Decl.kindC (armsAt P n).toIface (some 6)).Meets 0
        (Kraken.Labels.label! "ib_check_ind_decl") := by
  intro _ P n f_rm h_ps h_tl
  refine ConLecheX86.F2.Compose.Values.IndAtIpM.ind_atCbIpM P.M P.is n
    (fun M _ hM n => ConLecheX86.F2.Compose.Values.IndAtM.ind_atM_c (calleesK)
      ConLecheX86.F2.Compose.FrPost.CellsM.cIb_le M hM n)
    ?hCG ?hLK ?hLT ?hPL ?hEdge ?hIR ?hCA
    (ConLecheX86.F2.Compose.Values.More3RMClosed.ib_rec_fire_closedM P.M P.is n) ?hCM
    f_rm h_ps h_tl ?hisrec ?hfl ?hspb ?hfill
    @ConLecheX86.F2.Compose.Values.IndAtLeavesM.ind_atM'
    @ConLecheX86.F2.Compose.Values.IndAtCbM.cb_atM
    ?hpfx
    @ConLecheX86.F2.Compose.Closed.env_install_block_closed
    ConLecheX86.F2.Compose.Bridge.InstBridgeWholeM.instBridgeWholeM_closed
    @ConLecheX86.F2.Compose.Supply.OvlPopM.ovlPopToN_meets_tierOfM
  case hCG =>
    intros
    apply ConLecheX86.F2.Compose.Closed.ib_ctor_groups_closed (code := ConLecheX86.Text.Version26.code)
      (ro := ConLecheX86.Text.Version26.rodata) <;> assumption
  case hLK => intros; apply ConLecheX86.F2.Compose.Closed.NestKeepM.lvlEquivK_c3_tierM <;> assumption
  case hLT =>
    intro M _L2 L _ke _ks _kl _ksu _kls _klm _kli _klz _kg _kp _kgf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ m
    exact ConLecheX86.F2.Compose.Supply.CbPsPortsMDis.lvl_equiv_whole_of_placements_allM_closed
      (viewsAt P.M P.Lw P.is n) M L h1 h2 h3 h5 h6 h7 h8 h9 h10 h4 m
  case hPL =>
    intros
    apply ConLecheX86.F2.Compose.Values.ParamLevelsM.paramLevels_tierOfM (ro := ConLecheX86.Text.Version26.rodata)
      <;> assumption
  case hIR =>
    obtain ⟨_, hk⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_ib_is_rec
    obtain ⟨_, hma⟩ :=
      HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_ib_mentions_any
    obtain ⟨_, hlh⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_lps_has
    obtain ⟨_, hww⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
    exact ConLecheX86.F2.Compose.Closed.F1194M.ib_is_rec_closedM_tierOfM P.M (viewsAt P.M P.Lw P.is n)
      hk hma hlh hww 32 (by simp only [ConLecheX86.Prove.F7.cStackSlack]; omega) (Nat.le_refl _)
  case hisrec =>
    intros
    apply ConLecheX86.F2.Compose.Closed.F1194M.ib_is_rec_closedM <;> assumption
  case hCM => apply ConLecheX86.F2.Compose.Closed.ib_crec_make_closed_c3 (ro := ConLecheX86.Text.Version26.rodata)
  case hfl =>
    exact ConLecheX86.F2.Compose.Supply.CbFlMClosed.cb_flM_closed (M := P.M) (code := ConLecheX86.Text.Version26.code)
      (ro := ConLecheX86.Text.Version26.rodata) (V := viewsAt P.M P.Lw P.is n) ConLecheX86.F2.Compose.Placed3.inf3_ib_flags_at
  case hspb =>
    exact ConLecheX86.F2.Compose.Supply.CbProdMClosed.cb_spbM (M := P.M) (code := ConLecheX86.Text.Version26.code)
      (ro := ConLecheX86.Text.Version26.rodata) (V := viewsAt P.M P.Lw P.is n)
      ConLecheX86.F2.Compose.Placed3.inf3_ib_alloc ConLecheX86.F2.Compose.Placed3.inf3_ib_strip_pis
      ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
      ConLecheX86.F2.Compose.Placed3.inf3_inst_lift ConLecheX86.F2.Compose.Placed3.inf3_lift_loose
      ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
      ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
      ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap ConLecheX86.F2.Compose.Placed3.inf3_ib_struct_proj_bodies
  case hpfx => exact @ConLecheX86.F2.Compose.Closed.CDClosed.ib_install_prefix_closed
  case hEdge => exact ConLecheX86.F2.Compose.Values.IpEdgeCaClosed.ib_install_edge_closedM P.M P.is n
  case hCA => exact ConLecheX86.F2.Compose.Values.IpEdgeCaClosed.ib_caps_at_closedM P.M P.is n
  case hfill => exact ConLecheX86.F2.Compose.Supply.CbFillMClosed.cb_fillM_closed P.M P.is n
end ConLecheX86.F2.Compose.Supply.IndAtK
