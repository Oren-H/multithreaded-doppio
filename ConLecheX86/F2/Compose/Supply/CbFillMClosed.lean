import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.ValueViewsM
import ConLecheX86.F2.Compose.Values.IndOutM
import ConLecheX86.F2.Compose.Supply.CbFillM
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTopF
import ConLecheX86.F2.Prove.F11.Tbl.BtProof
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.Prove.F11.Drv.CheckBlockDone
import ConLecheX86.Prove.F11.Drv.TailLocal
import ConLecheX86.Prove.F11.Drv.PassRecG
import ConLecheX86.Prove.F11.Drv.PassRec
import ConLecheX86.Prove.F11.Iota.FlagsAtForms
import ConLecheX86.F2.Prove.F11.Drv.PassRec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockDone
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Compose.ValueViewsMText

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86 ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F11.Drv (BlockRel TabsQV PassRecG TailPL)
open ConLecheX86.F2.Compose.Values.IndOutM (WM KnM)

namespace ConLecheX86.F2.Compose.Supply.CbFillMClosed

local notation "FAv" => ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView
local notation "TM" => ConLecheX86.F2.Compose.TierM.tierOfMR

theorem cb_fillM_closed [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (M : LMap) {Lw : Nat} (hM : M.Is Lw) (n : Nat) :
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k →
        ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_name_nodup k →
        ConLecheX86.Prove.F11.G0.nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] {k : Nat},
        XInfixAt ConLecheX86.Text.Version37.fn.ib_reduce_members k → ∀ (nd na nc nw ns np nq : Nat),
        (na ≤ nd ∧ nc ≤ nd ∧ nw ≤ nd ∧ nq ≤ nd ∧ ns ≤ nd ∧ np ≤ nd) → 80 ≤ nw → 40 ≤ nq →
        ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nc →
        ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.PinsLaw (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)) →
        (ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.rmIC (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)) nd).Meets 0
          (Kraken.Labels.label! "ib_reduce_members")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
        XInfixAt ConLecheX86.Text.F2.fn.ib_is_rec k →
        ∀ {L2 : Lim2} {Lw : ConLecheX86.F2.Prove.View.WholeLaws L2},
        T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw →
        (ConLecheX86.F2.Prove.F11.G2.isRecC T).Meets 0 (Kraken.Labels.label! "ib_is_rec")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.ovl_pop_to k →
        ConLecheX86.F2.Prove.Env.ovlPopToC.Meets 0 (Kraken.Labels.label! "ovl_pop_to")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] (W : ConLecheX86.F2.Prove.F7.KView)
        (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
        (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
        (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
        (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL)
        (_hK : K = (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).K) (_hIt : I = (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I), ∀ ntb : Nat, 608 ≤ ntb →
        (ConLecheX86.F2.Prove.F11.Tbl.flagsProjG (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN) FAv ntb).Meets 0
          (Kraken.Labels.label! "ib_flags_at")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] (W : ConLecheX86.F2.Prove.F7.KView)
        (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
        (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
        (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
        (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL)
        (_hK : K = (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).K) (_hIt : I = (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I), ∀ ntb : Nat, 608 ≤ ntb →
        (ConLecheX86.F2.Prove.F11.Tbl.spbKC (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN) ntb).Meets 0
          (Kraken.Labels.label! "ib_struct_proj_bodies")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] (W : ConLecheX86.F2.Prove.F7.KView)
        (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
        (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
        (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
        (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL)
        (_hK : K = (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).K) (_hIt : I = (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I), ∀ np : Nat, 656 ≤ np →
        ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ np →
        (ConLecheX86.F2.Prove.F11.Drv.passICE (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN)
          (ConLecheX86.F2.Prove.F11.Drv.envLinkE W) (PassRecG FAv) TailPL (ConLecheX86.F2.Prove.F11.Drv.PassPS FAv) np).Meets 0
          (Kraken.Labels.label! "ib_check_block_pass")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] (W : ConLecheX86.F2.Prove.F7.KView)
        (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
        (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
        (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
        (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL)
        (_hK : K = (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).K) (_hIt : I = (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I), ∀ (BK : BlockRel),
        (∀ R0 b pa p block, BK R0 b pa p block →
          ConLecheX86.Prove.F11.G2.ShapeIn R0 b pa p ∧ ConLecheX86.Prove.F11.Tbl.NamesAgree p) → ∀ (nl : Nat),
        ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ nl →
        (ConLecheX86.F2.Prove.F11.Drv.tailEC W K I hI hN (PassRecG FAv) TailPL TabsQV BK nl).Meets 0
          (Kraken.Labels.label! "ib_check_block_tail")) →
      ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] (W : ConLecheX86.F2.Prove.F7.KView)
        (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
        (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
        (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
        (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL)
        (_hK : K = (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).K) (_hIt : I = (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I) {k : Nat},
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
          (Kraken.Labels.label! "ib_check_block") := by
  intro f_al f_nn f_rm f_ir f_pt h_fl h_spb h_ps h_tl
  exact ConLecheX86.F2.Compose.Supply.CbFillM.cb_fillM (M := M) (code := ConLecheX86.Text.Version37.code)
    (ro := ConLecheX86.Text.Version37.rodata) (V := ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)
    ConLecheX86.F2.Compose.Placed3.inf3_ib_alloc ConLecheX86.F2.Compose.Placed3.inf3_ib_name_nodup
    ConLecheX86.F2.Compose.Placed3.inf3_ib_reduce_members ConLecheX86.F2.Compose.Placed3.inf3_ib_is_rec
    ConLecheX86.F2.Compose.Placed3.inf3_ovl_pop_to ConLecheX86.F2.Compose.Placed3.inf3_ib_block_tables
    f_al f_nn f_rm (by intro _ _ T k hk Lw' hV; exact f_ir T hk hV) f_pt h_fl h_spb h_ps h_tl

end ConLecheX86.F2.Compose.Supply.CbFillMClosed
