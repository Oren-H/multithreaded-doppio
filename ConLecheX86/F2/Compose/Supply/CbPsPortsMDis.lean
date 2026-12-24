import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Supply.CbPsPortsM
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.F2.Compose.Bridge.B11Lvl
import ConLecheX86.F2.Compose.Bridge.B11Zero
import ConLecheX86.F2.Prove.View.Laws.LKeep
import ConLecheX86.F2.Prove.Lvl.SimpFn
import ConLecheX86.F2.Prove.Lvl.Subst
import ConLecheX86.F2.Prove.Lvl.SubstM
import ConLecheX86.F2.Compose.Bridge.LvlM
import ConLecheX86.F2.Compose.Closed.PartPos
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq
import ConLecheX86.F2.Prove.Lvl.SubstMText
import ConLecheX86.F2.Prove.Kept.LeqvPut
import ConLecheX86.F2.Prove.Kept.LeqvGet

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model (Lim2)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Prove.F11 (TierI)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose (Views)

namespace ConLecheX86.F2.Compose.Supply.CbPsPortsMDis

theorem lvl_equiv_whole_of_placements_allM_closed : ∀ [XHost]
    [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] (_V : Views)
    (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    {k_eqv k_simp k_leq k_succ k_max k_imax k_zero k_get k_put k_subst : Nat},
    XInfixAt ConLecheX86.Text.Version26.fn.lvl_equiv k_eqv → XInfixAt ConLecheX86.Text.F2.fn.lvl_simplify k_simp →
    XInfixAt ConLecheX86.F2.Prove.Lvl.Leq.leqText k_leq → XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lsucc k_succ →
    XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lmax k_max → XInfixAt ConLecheX86.Text.Version26.fn.st_mk_limax k_imax →
    XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lzero k_zero → XInfixAt ConLecheX86.Text.F2.fn.leqv_get k_get →
    XInfixAt ConLecheX86.Text.F2.fn.leqv_put k_put → XInfixAt ConLecheX86.Text.Version26.fn.lvl_subst_m k_subst →
    ∀ (n : Nat), (ConLecheX86.F2.Prove.F7.lvlEquivC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) n).Meets 0
      (Kraken.Labels.label! "lvl_equiv") := by
  intro _ _ _ M L2 L _ _ _ _ _ _ _ _ _ _ p_eqv p_simp p_leq p_ls p_lm p_li p_lz p_get p_put p_su n
  obtain ⟨_, p_gf⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  refine ConLecheX86.F2.Compose.Bridge.LvlM.lvl_equiv_meetsK_closedM M L (fun vi0 => ?_) n
  have hgf := ConLecheX86.F2.Prove.Store.GenFix.st_gen_fix_meets_f2 p_gf
  have hgf0 := ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 p_gf
  have nsucc := ConLecheX86.F2.Prove.Store.MkLSucc.st_mk_lsucc_meets p_ls hgf0
  have nmax := ConLecheX86.F2.Prove.Store.MkLMax.st_mk_lmax_meets p_lm hgf0
  have nimax := ConLecheX86.F2.Prove.Store.MkLIMax.st_mk_limax_meets p_li hgf0
  have G := ConLecheX86.F2.Compose.Bridge.genPartG vi0
  have hsucc := ConLecheX86.F2.Compose.Bridge.B11.mkLSuccVC_of_native G nsucc (d := 0)
  have hmax := ConLecheX86.F2.Compose.Bridge.B11.mkLMaxVC_of_native G nmax (d := 0)
  have himax := ConLecheX86.F2.Compose.Bridge.B11.mkLIMaxVC_of_native G nimax (d := 0)
  have hzero := ConLecheX86.F2.Compose.Bridge.B11.mkLZeroVC2_of_native G
    (ConLecheX86.F2.Prove.F10.Mk0.st_mk_lzero_meets p_lz hgf0) (d := 0)
  have hkeep : ConLecheX86.F2.Prove.Lvl.LvlC.LKeep (ConLecheX86.F2.Compose.Bridge.wTg vi0) :=
    fun hwf hl h => ⟨ConLecheX86.F2.Prove.View.lkeep_storeT hwf hl h.1, h.2⟩
  have hsimp := ConLecheX86.F2.Prove.Lvl.Simp.lvl_simplify_meets p_simp hsucc hmax himax hkeep
  have hsubst := ConLecheX86.F2.Prove.Lvl.SubstM.lvl_subst_m_meets p_su (ConLecheX86.F2.Compose.Bridge.wTg vi0)
    (ConLecheX86.F2.Compose.Bridge.B11.mkLSuccVC_of_native G nsucc)
    (ConLecheX86.F2.Compose.Bridge.B11.mkLMaxVC_of_native G nmax)
    (ConLecheX86.F2.Compose.Bridge.B11.mkLIMaxVC_of_native G nimax)
  have hcore := ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq.split_llq p_leq hsimp hsubst hzero hsucc hmax himax
  exact ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq.equiv_llq p_leq p_eqv
    (ConLecheX86.F2.Prove.Kept.LeqvGet.leqv_get_meets_f2 p_get)
    (ConLecheX86.F2.Prove.Kept.LeqvPut.leqv_put_meets_f2 p_put) hsimp hcore

theorem pos_tierOfM [XHost]
    [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (M : LMap) (V : Views)
    (huni : (ConLecheX86.F2.Prove.F11.NestN.uniKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
      (Kraken.Labels.label! "ib_nest_uniform"))
    (hroot : (ConLecheX86.F2.Prove.F11.NestN.rootC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
      (Kraken.Labels.label! "ib_nest_root"))
    (hab : (ConLecheX86.F2.Prove.F11.G2.absKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 128).Meets 0
      (Kraken.Labels.label! "ib_abs_ctor_sorts"))
    (nd : Nat) (h192 : 192 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.NestN.Nctx.posC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
      (Kraken.Labels.label! "ib_check_positivity") :=
  ConLecheX86.F2.Compose.Supply.CbPsPortsM.pos_tierOfM
    (lvl_equiv_whole_of_placements_allM := lvl_equiv_whole_of_placements_allM_closed)
    (ib_check_positivity_field_of := ConLecheX86.F2.Compose.Closed.PartPos.ib_check_positivity_field_of)
    M V huni hroot hab nd h192

end ConLecheX86.F2.Compose.Supply.CbPsPortsMDis
