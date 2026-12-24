import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version26
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Bridge.LvlM
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.F2.Compose.Bridge.B11Lvl
import ConLecheX86.F2.Compose.Bridge.B11Zero
import ConLecheX86.F2.Compose.FieldsF8
import ConLecheX86.F2.Prove.View.Laws.LKeep
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.Lvl.SimpFn
import ConLecheX86.F2.Prove.Lvl.LeqAll
import ConLecheX86.F2.Prove.Lvl.EquivTop
import ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq

open Kraken.X64

namespace ConLecheX86.F2.Compose.F4M

open Kraken.X64.Parser X86WP X86WP.Mech

variable [XHost]

theorem lvl_equiv_whole_of_placementsM {code ro : Program} {V : ConLecheX86.F2.Compose.Views}
    (F2_st_mk_lsucc : ∀ [XHost] [ConLecheX86.Compose.HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lsucc k →
      ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC.Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (F2_st_mk_lmax : ∀ [XHost] [ConLecheX86.Compose.HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lmax k →
      ConLecheX86.F2.Prove.Store.MkLMax.mkLMaxC.Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (F2_st_mk_limax : ∀ [XHost] [ConLecheX86.Compose.HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_limax k →
      ConLecheX86.F2.Prove.Store.MkLIMax.mkLIMaxC.Meets 0 (Kraken.Labels.label! "st_mk_limax"))
    (F2_st_mk_lzero : ∀ [XHost] [ConLecheX86.Compose.HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lzero k →
      ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    [ConLecheX86.Compose.HostOf code ro] (F8 : ConLecheX86.F2.Compose.AllF8 code ro V)
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    {k_eqv k_simp k_leq k_succ k_max k_imax k_zero k_get k_put : Nat}
    (h_eqv : XInfixAt ConLecheX86.Text.Version26.fn.lvl_equiv k_eqv)
    (h_simp : XInfixAt ConLecheX86.Text.F2.fn.lvl_simplify k_simp)
    (h_leq : XInfixAt ConLecheX86.F2.Prove.Lvl.Leq.leqText k_leq)
    (h_succ : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lsucc k_succ)
    (h_max : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lmax k_max)
    (h_imax : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_limax k_imax)
    (h_zero : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lzero k_zero)
    (h_get : XInfixAt ConLecheX86.Text.F2.fn.leqv_get k_get)
    (h_put : XInfixAt ConLecheX86.Text.F2.fn.leqv_put k_put)
    (hsubst : ∀ vi0 : ConLecheX86.Prove.Store.StoreTImg,
      (ConLecheX86.F2.Prove.Lvl.SubstM.lvlSubstMC (ConLecheX86.F2.Compose.Bridge.wTg vi0)).Meets 0
        (Kraken.Labels.label! "lvl_subst_m"))
    (n : Nat) :
    (ConLecheX86.F2.Prove.F7.lvlEquivC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) n).Meets 0
      (Kraken.Labels.label! "lvl_equiv") := by
  refine ConLecheX86.F2.Compose.Bridge.LvlM.lvl_equiv_meetsK_closedM M L (fun vi0 => ?_) n
  have G := ConLecheX86.F2.Compose.Bridge.genPartG vi0
  have hsucc := ConLecheX86.F2.Compose.Bridge.B11.mkLSuccVC_of_native G (F2_st_mk_lsucc h_succ) (d := 0)
  have hmax := ConLecheX86.F2.Compose.Bridge.B11.mkLMaxVC_of_native G (F2_st_mk_lmax h_max) (d := 0)
  have himax := ConLecheX86.F2.Compose.Bridge.B11.mkLIMaxVC_of_native G (F2_st_mk_limax h_imax) (d := 0)
  have hzero := ConLecheX86.F2.Compose.Bridge.B11.mkLZeroVC2_of_native G (F2_st_mk_lzero h_zero) (d := 0)
  have hkeep : ConLecheX86.F2.Prove.Lvl.LvlC.LKeep (ConLecheX86.F2.Compose.Bridge.wTg vi0) :=
    ConLecheX86.F2.Compose.Bridge.LvlM.lkeep_wTg ConLecheX86.F2.Prove.View.lkeep_storeT vi0
  have hsimp := ConLecheX86.F2.Prove.Lvl.Simp.lvl_simplify_meets h_simp hsucc hmax himax hkeep
  have hcore := ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq.split_llq h_leq hsimp (hsubst vi0) hzero hsucc hmax himax
  exact ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq.equiv_llq h_leq h_eqv (F8.leqv_get h_get) (F8.leqv_put h_put) hsimp hcore

theorem lvl_equiv_whole_of_placements_allM {code ro : Program} {V : ConLecheX86.F2.Compose.Views}
    (lvl_subst_whole_of_placements : ∀ [XHost] {code ro : Program} [ConLecheX86.Compose.HostOf code ro],
      (∀ [XHost] [ConLecheX86.Compose.HostOf code ro] {k : Nat},
        XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lsucc k →
        ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC.Meets 0 (Kraken.Labels.label! "st_mk_lsucc")) →
      (∀ [XHost] [ConLecheX86.Compose.HostOf code ro] {k : Nat},
        XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lmax k →
        ConLecheX86.F2.Prove.Store.MkLMax.mkLMaxC.Meets 0 (Kraken.Labels.label! "st_mk_lmax")) →
      (∀ [XHost] [ConLecheX86.Compose.HostOf code ro] {k : Nat},
        XInfixAt ConLecheX86.Text.Version26.fn.st_mk_limax k →
        ConLecheX86.F2.Prove.Store.MkLIMax.mkLIMaxC.Meets 0 (Kraken.Labels.label! "st_mk_limax")) →
      ∀ {k_subst k_succ k_max k_imax : Nat},
      XInfixAt ConLecheX86.Text.Version26.fn.lvl_subst_m k_subst →
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lsucc k_succ →
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lmax k_max →
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_limax k_imax →
      ∀ vi0 : ConLecheX86.Prove.Store.StoreTImg,
        (ConLecheX86.F2.Prove.Lvl.SubstM.lvlSubstMC (ConLecheX86.F2.Compose.Bridge.wTg vi0)).Meets 0
          (Kraken.Labels.label! "lvl_subst_m"))
    (F2_st_mk_lsucc : ∀ [XHost] [ConLecheX86.Compose.HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lsucc k →
      ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC.Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (F2_st_mk_lmax : ∀ [XHost] [ConLecheX86.Compose.HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lmax k →
      ConLecheX86.F2.Prove.Store.MkLMax.mkLMaxC.Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (F2_st_mk_limax : ∀ [XHost] [ConLecheX86.Compose.HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_limax k →
      ConLecheX86.F2.Prove.Store.MkLIMax.mkLIMaxC.Meets 0 (Kraken.Labels.label! "st_mk_limax"))
    (F2_st_mk_lzero : ∀ [XHost] [ConLecheX86.Compose.HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lzero k →
      ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    [ConLecheX86.Compose.HostOf code ro] (F8 : ConLecheX86.F2.Compose.AllF8 code ro V)
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    {k_eqv k_simp k_leq k_succ k_max k_imax k_zero k_get k_put k_subst : Nat}
    (h_eqv : XInfixAt ConLecheX86.Text.Version26.fn.lvl_equiv k_eqv)
    (h_simp : XInfixAt ConLecheX86.Text.F2.fn.lvl_simplify k_simp)
    (h_leq : XInfixAt ConLecheX86.F2.Prove.Lvl.Leq.leqText k_leq)
    (h_succ : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lsucc k_succ)
    (h_max : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lmax k_max)
    (h_imax : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_limax k_imax)
    (h_zero : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lzero k_zero)
    (h_get : XInfixAt ConLecheX86.Text.F2.fn.leqv_get k_get)
    (h_put : XInfixAt ConLecheX86.Text.F2.fn.leqv_put k_put)
    (h_subst : XInfixAt ConLecheX86.Text.Version26.fn.lvl_subst_m k_subst)
    (n : Nat) :
    (ConLecheX86.F2.Prove.F7.lvlEquivC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) n).Meets 0
      (Kraken.Labels.label! "lvl_equiv") :=
  lvl_equiv_whole_of_placementsM F2_st_mk_lsucc F2_st_mk_lmax F2_st_mk_limax F2_st_mk_lzero F8 M L
    h_eqv h_simp h_leq h_succ h_max h_imax h_zero h_get h_put
    (lvl_subst_whole_of_placements (code := code) (ro := ro) F2_st_mk_lsucc F2_st_mk_lmax F2_st_mk_limax
      h_subst h_succ h_max h_imax) n

end ConLecheX86.F2.Compose.F4M
