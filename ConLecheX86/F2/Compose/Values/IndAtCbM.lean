import ConLecheX86.F2.Compose.Supply.ZeroWordsText
import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.Prove.F11.Drv.PassPSReduce
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.Prove.F11.Drv.PassRec
import ConLecheX86.Prove.F11.Drv.PassRecG
import ConLecheX86.Prove.F11.Drv.TailLocal
import ConLecheX86.Prove.F11.Blk.GlueCb
import ConLecheX86.Prove.F11.Iota.FlagsAtForms
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Values.IndOutM
import ConLecheX86.F2.Compose.Closed.ib_alloc
import ConLecheX86.F2.Compose.Bridge.PinLawsM
import ConLecheX86.F2.Prove.Env.OvlPopTo
import ConLecheX86.F2.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F11.G0.NameNodup
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.F2.Prove.F11.Drv.PassSpecE
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.PassRec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockDone
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.Env.OvlPopToText

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Compose.Values.IndAtCbM

open ConLecheX86.Compose (HostOf)
open ConLecheX86.Prove.F11.Drv (BlockRel TabsQV PassRecG TailPL)
open ConLecheX86.F2.Compose.Values.IndOutM (WM KnM)

local notation "FAv" => ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView
local notation "TM" => ConLecheX86.F2.Compose.TierM.tierOfMR

theorem cb_atM {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (f_ib_reduce_members : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.ib_reduce_members k → ∀ (nd na nc nw ns np nq : Nat),
      (na ≤ nd ∧ nc ≤ nd ∧ nw ≤ nd ∧ nq ≤ nd ∧ ns ≤ nd ∧ np ≤ nd) → 80 ≤ nw → 40 ≤ nq →
      ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nc →
      ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.PinsLaw (TM M V) →
      (ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.rmIC (TM M V) nd).Meets 0
        (Kraken.Labels.label! "ib_reduce_members"))
    (h_ps : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (W : ConLecheX86.F2.Prove.F7.KView)
      (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
      (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (_hK : K = (TM M V).K) (_hIt : I = (TM M V).I), ∀ np : Nat, 656 ≤ np →
      ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ np →
      (ConLecheX86.F2.Prove.F11.Drv.passICE (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN)
        (ConLecheX86.F2.Prove.F11.Drv.envLinkE W) (PassRecG FAv) TailPL (ConLecheX86.F2.Prove.F11.Drv.PassPS FAv) np).Meets 0
        (Kraken.Labels.label! "ib_check_block_pass"))
    (h_tl : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (W : ConLecheX86.F2.Prove.F7.KView)
      (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
      (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (_hK : K = (TM M V).K) (_hIt : I = (TM M V).I), ∀ (BK : BlockRel),
      (∀ R0 b pa p block, BK R0 b pa p block →
        ConLecheX86.Prove.F11.G2.ShapeIn R0 b pa p ∧ ConLecheX86.Prove.F11.Tbl.NamesAgree p) → ∀ (nl : Nat),
      ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ nl →
      (ConLecheX86.F2.Prove.F11.Drv.tailEC W K I hI hN (PassRecG FAv) TailPL TabsQV BK nl).Meets 0
        (Kraken.Labels.label! "ib_check_block_tail"))
    (hisrec : ∀ [XHost] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L →
      ∀ {k k_ma k_lh k_ww : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_is_rec k →
      XInfixAt ConLecheX86.Text.Version37.fn.ib_mentions_any k_ma → XInfixAt ConLecheX86.Text.F2.fn.lps_has k_lh →
      XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_ww →
      ∀ (nd : Nat), nd + 8 ≤ ConLecheX86.Prove.F7.cStackSlack → 80 ≤ nd →
      (ConLecheX86.F2.Prove.F11.G2.isRecC T).Meets 0 (Kraken.Labels.label! "ib_is_rec"))
    (hfl : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (W : ConLecheX86.F2.Prove.F7.KView)
      (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
      (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (_hK : K = (TM M V).K) (_hIt : I = (TM M V).I), ∀ ntb : Nat, 608 ≤ ntb →
      (ConLecheX86.F2.Prove.F11.Tbl.flagsProjG (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN) FAv ntb).Meets 0
        (Kraken.Labels.label! "ib_flags_at"))
    (hspb : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (W : ConLecheX86.F2.Prove.F7.KView)
      (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
      (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (_hK : K = (TM M V).K) (_hIt : I = (TM M V).I), ∀ ntb : Nat, 608 ≤ ntb →
      (ConLecheX86.F2.Prove.F11.Tbl.spbKC (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN) ntb).Meets 0
        (Kraken.Labels.label! "ib_struct_proj_bodies"))
    (hfill :
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k →
        ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_name_nodup k →
        ConLecheX86.Prove.F11.G0.nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] {k : Nat},
        XInfixAt ConLecheX86.Text.Version37.fn.ib_reduce_members k → ∀ (nd na nc nw ns np nq : Nat),
        (na ≤ nd ∧ nc ≤ nd ∧ nw ≤ nd ∧ nq ≤ nd ∧ ns ≤ nd ∧ np ≤ nd) → 80 ≤ nw → 40 ≤ nq →
        ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nc →
        ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.PinsLaw (TM M V) →
        (ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.rmIC (TM M V) nd).Meets 0
          (Kraken.Labels.label! "ib_reduce_members")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
        XInfixAt ConLecheX86.Text.F2.fn.ib_is_rec k →
        ∀ {L2 : Lim2} {Lw : ConLecheX86.F2.Prove.View.WholeLaws L2},
        T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw →
        (ConLecheX86.F2.Prove.F11.G2.isRecC T).Meets 0 (Kraken.Labels.label! "ib_is_rec")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.ovl_pop_to k →
        ConLecheX86.F2.Prove.Env.ovlPopToC.Meets 0 (Kraken.Labels.label! "ovl_pop_to")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (W : ConLecheX86.F2.Prove.F7.KView)
        (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
        (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
        (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
        (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (_hK : K = (TM M V).K) (_hIt : I = (TM M V).I), ∀ ntb : Nat, 608 ≤ ntb →
        (ConLecheX86.F2.Prove.F11.Tbl.flagsProjG (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN) FAv ntb).Meets 0
          (Kraken.Labels.label! "ib_flags_at")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (W : ConLecheX86.F2.Prove.F7.KView)
        (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
        (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
        (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
        (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (_hK : K = (TM M V).K) (_hIt : I = (TM M V).I), ∀ ntb : Nat, 608 ≤ ntb →
        (ConLecheX86.F2.Prove.F11.Tbl.spbKC (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN) ntb).Meets 0
          (Kraken.Labels.label! "ib_struct_proj_bodies")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (W : ConLecheX86.F2.Prove.F7.KView)
        (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
        (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
        (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
        (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (_hK : K = (TM M V).K) (_hIt : I = (TM M V).I), ∀ np : Nat, 656 ≤ np →
        ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ np →
        (ConLecheX86.F2.Prove.F11.Drv.passICE (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN)
          (ConLecheX86.F2.Prove.F11.Drv.envLinkE W) (PassRecG FAv) TailPL (ConLecheX86.F2.Prove.F11.Drv.PassPS FAv) np).Meets 0
          (Kraken.Labels.label! "ib_check_block_pass")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (W : ConLecheX86.F2.Prove.F7.KView)
        (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
        (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
        (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
        (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (_hK : K = (TM M V).K) (_hIt : I = (TM M V).I), ∀ (BK : BlockRel),
        (∀ R0 b pa p block, BK R0 b pa p block →
          ConLecheX86.Prove.F11.G2.ShapeIn R0 b pa p ∧ ConLecheX86.Prove.F11.Tbl.NamesAgree p) → ∀ (nl : Nat),
        ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ nl →
        (ConLecheX86.F2.Prove.F11.Drv.tailEC W K I hI hN (PassRecG FAv) TailPL TabsQV BK nl).Meets 0
          (Kraken.Labels.label! "ib_check_block_tail")) →
      ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (W : ConLecheX86.F2.Prove.F7.KView)
        (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
        (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
        (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
        (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (_hK : K = (TM M V).K) (_hIt : I = (TM M V).I) {k : Nat},
        XInfixAt ConLecheX86.Text.F2.fn.ib_check_block k → ∀ (nd na nr np nt nl no : Nat),
        (na ≤ nd ∧ 64 + nr ≤ nd ∧ 64 + np ≤ nd ∧ nt ≤ nd ∧ 48 + nl ≤ nd ∧ no ≤ nd ∧ 32 ≤ nd ∧ 656 ≤ np) →
        (ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ np ∧ ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nr ∧
          ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ nl) →
        ∀ (BK : BlockRel),
        (∀ R0 b pa p block, BK R0 b pa p block →
          ConLecheX86.Prove.F11.G2.ShapeIn R0 b pa p ∧ ConLecheX86.Prove.F11.Tbl.NamesAgree p) →
        ConLecheX86.F2.Prove.F11.Drv.BoolPinsLaw (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN) →
        ConLecheX86.F2.Prove.F11.Drv.CheckBlock.PSTransfer (ConLecheX86.F2.Prove.F11.Drv.PassPS FAv) →
        (ConLecheX86.F2.Prove.F11.Drv.cbIC W K I hI hN TabsQV BK FAv (ConLecheX86.F2.Prove.F11.Drv.PassPS FAv) nd).Meets 0
          (Kraken.Labels.label! "ib_check_block")) :
    (ConLecheX86.F2.Prove.F11.Drv.cbIC (WM M V) (KnM V.L2) (TM M V).I (TM M V).I_eq (TM M V).cells_noRO
        TabsQV ConLecheX86.Prove.F11.Blk.GlueCb.bkW FAv (ConLecheX86.F2.Prove.F11.Drv.PassPS FAv) 4000).Meets 0
      (Kraken.Labels.label! "ib_check_block") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11Drv1_ib_check_block
  exact hfill
    (fun hk => ConLecheX86.F2.Compose.Closed.ib_alloc_closed hk)
    (fun hk => by
      obtain ⟨_, h_lh⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Lps_lps_has
      exact ConLecheX86.F2.Prove.F11.G0.NameNodup.ib_name_nodup_meets hk
        (ConLecheX86.F2.Prove.F9.LpsHas.lps_has_meets_f2 h_lh))
    f_ib_reduce_members
    (by
      intro _ _ T _ hk _ _ hV
      obtain ⟨_, h_ma⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11Walk1_ib_mentions_any
      obtain ⟨_, h_lh⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Lps_lps_has
      obtain ⟨_, h_ww⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
      haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
      exact hisrec _ T hV hk h_ma h_lh h_ww 80 (by decide) (by lia))
    (fun hk => by
      obtain ⟨_, h_xe⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_x2_ends
      exact ConLecheX86.F2.Prove.Env.ovl_pop_to_meets hk h_xe)
    hfl hspb h_ps h_tl
    (WM M V) (KnM V.L2) (TM M V).I (TM M V).I_eq (TM M V).cells_noRO rfl rfl rfl hk
    4000 4000 3936 3936 4000 3952 4000
    (by lia)
    (by simp only [ConLecheX86.F2.Prove.F9.Arms.ccvNeed, ConLecheX86.F2.Prove.F9.Arms.calleeNeed]; lia)
    ConLecheX86.Prove.F11.Blk.GlueCb.bkW (fun _ _ _ _ _ h => h)
    (ConLecheX86.F2.Compose.Bridge.PinLawsM.boolPinsLaw_wholeM M V.WL (KnM V.L2) _ _ _)
    ConLecheX86.Prove.F11.Drv.PSReduce.psTransfer_passPS_faView

end ConLecheX86.F2.Compose.Values.IndAtCbM
