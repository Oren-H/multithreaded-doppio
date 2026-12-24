import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Supply.GivenIMc
import ConLecheX86.F2.Compose.Supply.FrmAt
import ConLecheX86.F2.Compose.Values.WhnfTeleTierM
import ConLecheX86.F2.Compose.Closed.ClassReadM
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembers
import ConLecheX86.F2.Compose.Bridge.Alloc
import ConLecheX86.F2.Compose.Closed.PartCallees
import ConLecheX86.F2.Compose.Bridge.PiResultG
import ConLecheX86.F2.Prove.F11.G0.PiResult
import ConLecheX86.F2.Compose.Closed.CcvICC3M
import ConLecheX86.F2.Compose.Bridge.PartMakerLeafM
import ConLecheX86.F2.Compose.Closed.st_mk_sort
import ConLecheX86.F2.Compose.Closed.NestHctM
import ConLecheX86.F2.Compose.CutTieC3
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.F11.G0.PiResultText

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.ValueM (MapAt mapAtOf viewsAt)

namespace ConLecheX86.F2.Compose.Supply.FrmAtK

/-- The knot's value at a `MapAt` and an input length, at every host, from the top's `hc3`. -/
theorem knotFns_atK
    (hc3 : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] (P : MapAt) (n : Nat),
      ConLecheX86.F2.Compose.KnotM.KnotFnsM P.M (viewsAt P.M P.Lw P.is n).WL :=
  fun P n => hc3 P.M P.is (viewsAt P.M P.Lw P.is n)

/-- **`frm_at` of `g`, relative to the knot `hc3` only.** -/
theorem frm_at_K
    (hc3 : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL) :
    ∀ (P : MapAt) (n : Nat), ConLecheX86.F2.Compose.Supply.GivenIMc.FRmAt P n := by
  intro P n _ _ k hk nd na nc nw ns np nq hle hnw hnq hnc hpins
  obtain ⟨_, h_sp⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    (ConLecheX86.F2.Compose.CutTieC3.F11G0_1_ib_strip_pis_c3 ▸ ConLecheX86.F2.Compose.Placed3.inf3_ib_strip_pis)
  obtain ⟨_, h_so⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    (ConLecheX86.F2.Compose.CutTieC3.F2GenD10_st_mk_sort_c3 ▸ ConLecheX86.F2.Compose.Placed3.inf3_st_mk_sort)
  exact ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.ib_reduce_members_meets
    (ConLecheX86.F2.Compose.TierM.tierOfMR P.M (viewsAt P.M P.Lw P.is n)) hk nd na nc nw ns np nq hle hpins
    (ConLecheX86.F2.Compose.Bridge.allocIC_of_ibAllocC
      (ConLecheX86.F2.Compose.TierM.tierOfMR P.M (viewsAt P.M P.Lw P.is n)) na
      (ConLecheX86.F2.Compose.Closed.PartCallees.ib_alloc_closed_c3 (ro := ConLecheX86.Text.Version37.rodata)))
    (ConLecheX86.F2.Compose.Bridge.PiResultG.piResultG_of_piResultC
      (ConLecheX86.F2.Compose.TierM.tierOfMR P.M (viewsAt P.M P.Lw P.is n)) np
      (@ConLecheX86.F2.Prove.F11.G0.PiResult.ib_pi_result_meets RState
        (ConLecheX86.F2.Compose.TierM.tierOfMR P.M (viewsAt P.M P.Lw P.is n)).I _ _ h_sp))
    (ConLecheX86.F2.Compose.Closed.CcvICC3M.ccvIC_tier_c3M_closed_ro (ro := ConLecheX86.Text.Version37.rodata)
      P.M (viewsAt P.M P.Lw P.is n) hnc
      (ConLecheX86.F2.Compose.Supply.FrmAt.infer_atM P n (knotFns_atK hc3))
      (ConLecheX86.F2.Compose.Supply.FrmAt.ensureSort_atM P n (knotFns_atK hc3)))
    (ConLecheX86.F2.Compose.Supply.FrmAt.whnfTele_atM P n (knotFns_atK hc3)
      ConLecheX86.F2.Compose.Values.WhnfTeleTierM.whnfTele_tierM_atKV
      ConLecheX86.F2.Compose.Bridge.MakerKnot.PartRM.leafMkFVarIK_of_mkFVarCM nw hnw)
    (ConLecheX86.F2.Compose.Bridge.MakerKnot.MLM.leafMkSortK_of_mkSortCM P.M (viewsAt P.M P.Lw P.is n).WL
      (ConLecheX86.F2.Compose.TierM.tierOfMR P.M (viewsAt P.M P.Lw P.is n)) rfl
      (ConLecheX86.F2.Compose.Closed.st_mk_sort_closed (ro := ConLecheX86.Text.Version37.rodata)
        (ConLecheX86.F2.Compose.CutTieC3.F2GenD10_st_gen_fix_c3 ▸ ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix)
        h_so) ns)
    (ConLecheX86.F2.Compose.Closed.NestHctM.close_tele_general_TM (ro := ConLecheX86.Text.Version37.rodata)
      P.M (viewsAt P.M P.Lw P.is n).WL (ConLecheX86.F2.Compose.TierM.tierOfMR P.M (viewsAt P.M P.Lw P.is n)) rfl
      112 nq (by omega) (by unfold ConLecheX86.Prove.F7.cStackSlack; omega) hnq)
    (ConLecheX86.F2.Compose.Supply.FrmAt.defeq_atM P n (knotFns_atK hc3))

end ConLecheX86.F2.Compose.Supply.FrmAtK
