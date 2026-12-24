import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Supply.AgreeM
import ConLecheX86.F2.Compose.Supply.WithSortM
import ConLecheX86.F2.Compose.Supply.OpenPisM
import ConLecheX86.F2.Compose.Supply.Part117
import ConLecheX86.F2.Compose.Supply.PartF
import ConLecheX86.F2.Compose.Bridge.InstListWEM
import ConLecheX86.F2.Compose.Closed.ib_check_struct_doms
import ConLecheX86.F2.Compose.Closed.st_mk_lsucc
import ConLecheX86.F2.Compose.Closed.st_mk_lmax
import ConLecheX86.F2.Compose.Closed.st_mk_limax
import ConLecheX86.F2.Compose.Closed.st_mk_lzero
import ConLecheX86.F2.Compose.F4
import ConLecheX86.F2.Compose.F4M
import ConLecheX86.F2.Compose.BridgeF4
import ConLecheX86.F2.Prove.F11.G2.Agree
import ConLecheX86.F2.Prove.Kept.LeqvGet
import ConLecheX86.F2.Prove.Kept.LeqvPut
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq
import ConLecheX86.F2.Prove.F11.G2.AgreeText

open Kraken.X64

set_option autoImplicit false

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.AgreeWsClosed

theorem lvl_equiv_whole_of_placements_noF8 [XHost] {code ro : Program} [HostOf code ro]
    (inf_gf : ConLecheX86.Text.Version37.fn.st_gen_fix <:+: code)
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    {k_eqv k_simp k_leq k_succ k_max k_imax k_zero k_get k_put k_subst : Nat}
    (h_eqv : XInfixAt ConLecheX86.Text.Version37.fn.lvl_equiv k_eqv)
    (h_simp : XInfixAt ConLecheX86.Text.F2.fn.lvl_simplify k_simp)
    (h_leq : XInfixAt ConLecheX86.F2.Prove.Lvl.Leq.leqText k_leq)
    (h_succ : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lsucc k_succ)
    (h_max : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lmax k_max)
    (h_imax : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_limax k_imax)
    (h_zero : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lzero k_zero)
    (h_get : XInfixAt ConLecheX86.Text.F2.fn.leqv_get k_get)
    (h_put : XInfixAt ConLecheX86.Text.F2.fn.leqv_put k_put)
    (h_subst : XInfixAt ConLecheX86.Text.Version37.fn.lvl_subst_m k_subst)
    (n : Nat) :
    (ConLecheX86.F2.Prove.F7.lvlEquivC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) n).Meets 0
      (Kraken.Labels.label! "lvl_equiv") := by
  have hsubst := ConLecheX86.F2.Compose.F4.lvl_subst_whole_of_placements (code := code) (ro := ro)
    (fun hk => ConLecheX86.F2.Compose.Closed.st_mk_lsucc_closed (ro := ro) inf_gf hk)
    (fun hk => ConLecheX86.F2.Compose.Closed.st_mk_lmax_closed (ro := ro) inf_gf hk)
    (fun hk => ConLecheX86.F2.Compose.Closed.st_mk_limax_closed (ro := ro) inf_gf hk)
    h_subst h_succ h_max h_imax
  refine ConLecheX86.F2.Compose.Bridge.LvlM.lvl_equiv_meetsK_closedM M L (fun vi0 => ?_) n
  have G := ConLecheX86.F2.Compose.Bridge.genPartG vi0
  have hsucc := ConLecheX86.F2.Compose.Bridge.B11.mkLSuccVC_of_native G
    (ConLecheX86.F2.Compose.Closed.st_mk_lsucc_closed (ro := ro) inf_gf h_succ) (d := 0)
  have hmax := ConLecheX86.F2.Compose.Bridge.B11.mkLMaxVC_of_native G
    (ConLecheX86.F2.Compose.Closed.st_mk_lmax_closed (ro := ro) inf_gf h_max) (d := 0)
  have himax := ConLecheX86.F2.Compose.Bridge.B11.mkLIMaxVC_of_native G
    (ConLecheX86.F2.Compose.Closed.st_mk_limax_closed (ro := ro) inf_gf h_imax) (d := 0)
  have hzero := ConLecheX86.F2.Compose.Bridge.B11.mkLZeroVC2_of_native G
    (ConLecheX86.F2.Compose.Closed.st_mk_lzero_closed (ro := ro) inf_gf h_zero) (d := 0)
  have hkeep : ConLecheX86.F2.Prove.Lvl.LvlC.LKeep (ConLecheX86.F2.Compose.Bridge.wTg vi0) :=
    ConLecheX86.F2.Compose.Bridge.LvlM.lkeep_wTg ConLecheX86.F2.Prove.View.lkeep_storeT vi0
  have hsimp := ConLecheX86.F2.Prove.Lvl.Simp.lvl_simplify_meets h_simp hsucc hmax himax hkeep
  have hcore := ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq.split_llq h_leq hsimp (hsubst vi0) hzero hsucc hmax himax
  exact ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq.equiv_llq h_leq h_eqv
    (ConLecheX86.F2.Prove.Kept.LeqvGet.leqv_get_meets_f2 h_get)
    (ConLecheX86.F2.Prove.Kept.LeqvPut.leqv_put_meets_f2 h_put) hsimp hcore

theorem ib_check_agree_tierOfM :
    ∀ {code ro : Program} {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap}
      {V : ConLecheX86.F2.Compose.Views}
      (F8 : ConLecheX86.F2.Compose.AllF8 code ro V)
      (F : ∀ [XHost] [HostOf code ro], ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL)
      (inf_op : ConLecheX86.Text.F2.fn.ib_open_pis <:+: code)
      (inf_mf : ConLecheX86.Text.Version37.fn.st_mk_fvar <:+: code)
      (inf_gf : ConLecheX86.Text.Version37.fn.st_gen_fix <:+: code)
      (inf_il : ConLecheX86.Text.F2.fn.inst_list <:+: code)
      (inf_rm : ConLecheX86.Text.Version37.fn.inst_rev_m <:+: code)
      (inf_app : ConLecheX86.Text.Version37.fn.st_mk_app <:+: code)
      (inf_lam : ConLecheX86.Text.Version37.fn.st_mk_lam <:+: code)
      (inf_pi : ConLecheX86.Text.Version37.fn.st_mk_pi <:+: code)
      (inf_bv : ConLecheX86.Text.Version37.fn.st_mk_bvar <:+: code)
      (inf_let : ConLecheX86.Text.Version37.fn.st_mk_let <:+: code)
      (inf_pj : ConLecheX86.Text.Version37.fn.st_mk_proj <:+: code)
      (inf_ww : ConLecheX86.Text.F2.fn.walk_wrap <:+: code)
      (inf_sd : ConLecheX86.Text.F2.fn.ib_check_struct_doms <:+: code)
      (inf_eqv : ConLecheX86.Text.Version37.fn.lvl_equiv <:+: code)
      (inf_simp : ConLecheX86.Text.F2.fn.lvl_simplify <:+: code)
      (inf_leq : ConLecheX86.F2.Prove.Lvl.Leq.leqText <:+: code)
      (inf_subst : ConLecheX86.Text.Version37.fn.lvl_subst_m <:+: code)
      (inf_succ : ConLecheX86.Text.Version37.fn.st_mk_lsucc <:+: code)
      (inf_max : ConLecheX86.Text.Version37.fn.st_mk_lmax <:+: code)
      (inf_imax : ConLecheX86.Text.Version37.fn.st_mk_limax <:+: code)
      (inf_zero : ConLecheX86.Text.Version37.fn.st_mk_lzero <:+: code)
      (inf_get : ConLecheX86.Text.F2.fn.leqv_get <:+: code)
      (inf_put : ConLecheX86.Text.F2.fn.leqv_put <:+: code),
      ∀ [XHost] [HostOf code ro] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_agree k →
        ∀ nd : Nat, 80 ≤ nd →
          (ConLecheX86.F2.Prove.F11.G2.agreeC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
            (Kraken.Labels.label! "ib_check_agree") := by
  intro code ro M V F8 F inf_op inf_mf inf_gf inf_il inf_rm inf_app inf_lam inf_pi inf_bv inf_let inf_pj inf_ww
    inf_sd inf_eqv inf_simp inf_leq inf_subst inf_succ inf_max inf_imax inf_zero inf_get inf_put
  exact ConLecheX86.F2.Compose.Supply.AgreeM.ib_check_agree_tierOfM
    (@ConLecheX86.F2.Prove.F11.G2.Agree.ib_check_agree_meets)
    (fun f_app f_lam f_pi f_bv f_let f_pj f_ww f_il f_mf =>
      ConLecheX86.F2.Compose.Supply.OpenPisM.openPisIC_whole_fM
        (@ConLecheX86.F2.Compose.Supply.Part117.ib_open_pis_clauses)
        (@ConLecheX86.F2.Compose.Supply.Part117.instList_dw_f)
        (@ConLecheX86.F2.Compose.Bridge.instListWC_of_rangeC_EM)
        f_app f_lam f_pi f_bv f_let f_pj f_ww f_il f_mf)
    (@ConLecheX86.F2.Compose.Closed.ib_check_struct_doms_closed)
    (fun f_succ f_max f_imax f_zero =>
      ConLecheX86.F2.Compose.F4M.lvl_equiv_whole_of_placements_allM
        (@ConLecheX86.F2.Compose.F4.lvl_subst_whole_of_placements) f_succ f_max f_imax f_zero)
    F8 F inf_op inf_mf inf_gf inf_il inf_rm inf_app inf_lam inf_pi inf_bv inf_let inf_pj inf_ww
    inf_sd inf_eqv inf_simp inf_leq inf_subst inf_succ inf_max inf_imax inf_zero inf_get inf_put

theorem ib_with_sort_tierOfM :
    ∀ {code ro : Program} {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap}
      {V : ConLecheX86.F2.Compose.Views}
      (inf_alloc : ConLecheX86.Text.F2.fn.ib_alloc <:+: code)
      (inf_gf : ConLecheX86.Text.Version37.fn.st_gen_fix <:+: code)
      (inf_lz : ConLecheX86.Text.Version37.fn.st_mk_lzero <:+: code)
      (inf_eqv : ConLecheX86.Text.Version37.fn.lvl_equiv <:+: code)
      (inf_simp : ConLecheX86.Text.F2.fn.lvl_simplify <:+: code)
      (inf_leq : ConLecheX86.F2.Prove.Lvl.Leq.leqText <:+: code)
      (inf_subst : ConLecheX86.Text.Version37.fn.lvl_subst_m <:+: code)
      (inf_succ : ConLecheX86.Text.Version37.fn.st_mk_lsucc <:+: code)
      (inf_max : ConLecheX86.Text.Version37.fn.st_mk_lmax <:+: code)
      (inf_imax : ConLecheX86.Text.Version37.fn.st_mk_limax <:+: code)
      (inf_get : ConLecheX86.Text.F2.fn.leqv_get <:+: code)
      (inf_put : ConLecheX86.Text.F2.fn.leqv_put <:+: code),
      ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_with_sort k →
        ∀ nd : Nat, 80 ≤ nd →
          (ConLecheX86.F2.Prove.F11.Drv.withSortIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
            (Kraken.Labels.label! "ib_with_sort") := by
  intro code ro M V inf_alloc inf_gf inf_lz inf_eqv inf_simp inf_leq inf_subst inf_succ inf_max inf_imax
    inf_get inf_put
  exact ConLecheX86.F2.Compose.Supply.WithSortM.ib_with_sort_tierOfM (code := code) (ro := ro) (M := M) (V := V)
    (@ConLecheX86.F2.Compose.Bridge.lvlEquivK_of_equivK)
    (fun h_eqv h_simp h_leq h_succ h_max h_imax h_zero h_get h_put h_subst n =>
      lvl_equiv_whole_of_placements_noF8 (ro := ro) inf_gf M V.WL
        h_eqv h_simp h_leq h_succ h_max h_imax h_zero h_get h_put h_subst n)
    inf_alloc inf_gf inf_lz inf_eqv inf_simp inf_leq inf_subst inf_succ inf_max inf_imax inf_get inf_put

end ConLecheX86.F2.Compose.Supply.AgreeWsClosed
