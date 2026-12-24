import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version26
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.F2.Prove.View.Laws.LKeep
import ConLecheX86.F2.Compose.Bridge.B11Lvl
import ConLecheX86.F2.Compose.Bridge.B11Zero
import ConLecheX86.F2.Compose.Values.F2C3
import ConLecheX86.F2.Compose.FieldsF4b
import ConLecheX86.F2.Compose.FieldsF8
import ConLecheX86.F2.Prove.Lvl.EqvList
import ConLecheX86.F2.Prove.Lvl.LeqAll
import ConLecheX86.F2.Prove.Lvl.LeqCode
import ConLecheX86.F2.Prove.Lvl.Subst
import ConLecheX86.F2.Prove.Lvl.SubstM
import ConLecheX86.F2.Prove.Kept.LeqvGet
import ConLecheX86.F2.Prove.Kept.LeqvPut
import ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Prove.Lvl.EqvListText
import ConLecheX86.F2.Prove.Lvl.SubstMText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Supply.EquivList

theorem equivListNC_wTg_of_callees {ro : Program} [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ro]
    (lvl_equiv_list : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ro]
      {T : ConLecheX86.Prove.Store.Tables2} {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.lvl_equiv_list k →
      (ConLecheX86.F2.Prove.Lvl.EquivN.equivNC T).Meets 0 (Kraken.Labels.label! "lvl_equiv") →
      (ConLecheX86.F2.Prove.Lvl.EquivN.equivListNC T).Meets 0 (Kraken.Labels.label! "lvl_equiv_list"))
    (lvl_subst : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ro]
      {T : ConLecheX86.Prove.Store.Tables2} {k : Nat},
      XInfixAt ConLecheX86.Text.Version26.fn.lvl_subst_m k →
      (ConLecheX86.F2.Prove.Store.mkLSuccVC T).Meets 0 (Kraken.Labels.label! "st_mk_lsucc") →
      (ConLecheX86.F2.Prove.Store.mkLMaxVC T).Meets 0 (Kraken.Labels.label! "st_mk_lmax") →
      (ConLecheX86.F2.Prove.Store.mkLIMaxVC T).Meets 0 (Kraken.Labels.label! "st_mk_limax") →
      (ConLecheX86.F2.Prove.Lvl.SubstM.lvlSubstMC T).Meets 0 (Kraken.Labels.label! "lvl_subst_m"))
    (lvl_equiv : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ro]
      {T : ConLecheX86.Prove.Store.Tables2} {kl k : Nat},
      XInfixAt ConLecheX86.F2.Prove.Lvl.Leq.leqText kl → XInfixAt ConLecheX86.Text.Version26.fn.lvl_equiv k →
      ConLecheX86.Prove.Kept.leqvGetC.Meets 0 (Kraken.Labels.label! "leqv_get") →
      ConLecheX86.Prove.Kept.leqvPutC.Meets 0 (Kraken.Labels.label! "leqv_put") →
      (ConLecheX86.F2.Prove.Lvl.LvlC.simpC T).Meets 0 (Kraken.Labels.label! "lvl_simplify") →
      (ConLecheX86.F2.Prove.Lvl.LvlC.splitC T).Meets 0 (Kraken.Labels.label! "lvl_leq_split") →
      (ConLecheX86.F2.Prove.Lvl.EquivN.equivNC T).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (lvl_simplify : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ro]
      {T : ConLecheX86.Prove.Store.Tables2} {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.lvl_simplify k →
      (ConLecheX86.F2.Prove.Store.mkLSuccVC T).Meets 0 (Kraken.Labels.label! "st_mk_lsucc") →
      (ConLecheX86.F2.Prove.Store.mkLMaxVC T).Meets 0 (Kraken.Labels.label! "st_mk_lmax") →
      (ConLecheX86.F2.Prove.Store.mkLIMaxVC T).Meets 0 (Kraken.Labels.label! "st_mk_limax") →
      ConLecheX86.F2.Prove.Lvl.LvlC.LKeep T →
      (ConLecheX86.F2.Prove.Lvl.LvlC.simpC T).Meets 0 (Kraken.Labels.label! "lvl_simplify"))
    (lvl_leq_core : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ro]
      {T : ConLecheX86.Prove.Store.Tables2} {k : Nat},
      XInfixAt ConLecheX86.F2.Prove.Lvl.Leq.leqText k →
      (ConLecheX86.F2.Prove.Lvl.LvlC.simpC T).Meets 0 (Kraken.Labels.label! "lvl_simplify") →
      (ConLecheX86.F2.Prove.Lvl.SubstM.lvlSubstMC T).Meets 0 (Kraken.Labels.label! "lvl_subst_m") →
      (ConLecheX86.F2.Prove.Lvl.Leq.mkLZeroVC T).Meets 0 (Kraken.Labels.label! "st_mk_lzero") →
      (ConLecheX86.F2.Prove.Store.mkLSuccVC T).Meets 0 (Kraken.Labels.label! "st_mk_lsucc") →
      (ConLecheX86.F2.Prove.Store.mkLMaxVC T).Meets 0 (Kraken.Labels.label! "st_mk_lmax") →
      (ConLecheX86.F2.Prove.Store.mkLIMaxVC T).Meets 0 (Kraken.Labels.label! "st_mk_limax") →
      (ConLecheX86.F2.Prove.Lvl.LvlC.splitC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT T)).Meets 0 (Kraken.Labels.label! "lvl_leq_split"))
    (leqv_get : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.leqv_get k →
      ConLecheX86.Prove.Kept.leqvGetC.Meets 0 (Kraken.Labels.label! "leqv_get"))
    (leqv_put : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.leqv_put k →
      ConLecheX86.Prove.Kept.leqvPutC.Meets 0 (Kraken.Labels.label! "leqv_put"))
    (st_mk_lzero : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lzero k →
      ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (st_mk_lsucc : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lsucc k →
      ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC.Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (st_mk_lmax : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lmax k →
      ConLecheX86.F2.Prove.Store.MkLMax.mkLMaxC.Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (st_mk_limax : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_limax k →
      ConLecheX86.F2.Prove.Store.MkLIMax.mkLIMaxC.Meets 0 (Kraken.Labels.label! "st_mk_limax"))
    (vi0 : ConLecheX86.Prove.Store.StoreTImg) :
    (ConLecheX86.F2.Prove.Lvl.EquivN.equivListNC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT (ConLecheX86.F2.Compose.Bridge.wTg vi0))).Meets 0
      (Kraken.Labels.label! "lvl_equiv_list") := by
  obtain ⟨_, h_list⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_Lvl1_lvl_equiv_list
  obtain ⟨_, h_equiv⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_Lvl1_lvl_equiv
  obtain ⟨_, h_leq⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_Lvl1_lvl_leq
  obtain ⟨_, h_simp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_Lvl1_lvl_simplify
  obtain ⟨_, h_subst⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_lvl_subst_m
  obtain ⟨_, h_lzero⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lzero
  obtain ⟨_, h_lsucc⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lsucc
  obtain ⟨_, h_lmax⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lmax
  obtain ⟨_, h_limax⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_limax
  obtain ⟨_, h_get⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F8BMemo1_leqv_get
  obtain ⟨_, h_put⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F8BMemo1_leqv_put
  have hkeep : ConLecheX86.F2.Prove.Lvl.LvlC.LKeep (ConLecheX86.F2.Compose.Bridge.wTg vi0) :=
    fun hwf hl h => ⟨ConLecheX86.F2.Prove.View.lkeep_storeT hwf hl h.1, h.2⟩
  have hsucc : (ConLecheX86.F2.Prove.Store.mkLSuccVC (ConLecheX86.F2.Compose.Bridge.wTg vi0)).Meets 0
      (Kraken.Labels.label! "st_mk_lsucc") :=
    ConLecheX86.F2.Compose.Bridge.B11.mkLSuccVC_of_native (d := 0)
      (ConLecheX86.F2.Compose.Bridge.genPartG vi0) (st_mk_lsucc h_lsucc)
  have hmax : (ConLecheX86.F2.Prove.Store.mkLMaxVC (ConLecheX86.F2.Compose.Bridge.wTg vi0)).Meets 0
      (Kraken.Labels.label! "st_mk_lmax") :=
    ConLecheX86.F2.Compose.Bridge.B11.mkLMaxVC_of_native (d := 0)
      (ConLecheX86.F2.Compose.Bridge.genPartG vi0) (st_mk_lmax h_lmax)
  have himax : (ConLecheX86.F2.Prove.Store.mkLIMaxVC (ConLecheX86.F2.Compose.Bridge.wTg vi0)).Meets 0
      (Kraken.Labels.label! "st_mk_limax") :=
    ConLecheX86.F2.Compose.Bridge.B11.mkLIMaxVC_of_native (d := 0)
      (ConLecheX86.F2.Compose.Bridge.genPartG vi0) (st_mk_limax h_limax)
  have hzero : (ConLecheX86.F2.Prove.Lvl.Leq.mkLZeroVC (ConLecheX86.F2.Compose.Bridge.wTg vi0)).Meets 0
      (Kraken.Labels.label! "st_mk_lzero") :=
    ConLecheX86.F2.Compose.Bridge.B11.mkLZeroVC2_of_native (d := 0)
      (ConLecheX86.F2.Compose.Bridge.genPartG vi0) (st_mk_lzero h_lzero)
  have hsimp := lvl_simplify h_simp hsucc hmax himax hkeep
  have hcore := lvl_leq_core h_leq hsimp (lvl_subst h_subst hsucc hmax himax) hzero hsucc hmax himax
  exact lvl_equiv_list h_list (lvl_equiv h_leq h_equiv (leqv_get h_get) (leqv_put h_put) (ConLecheX86.Hand.Prove.Lvl.LlqLift.simpC_llq hsimp) hcore)

theorem equivListNC_wTg_c3 {ro : Program} {V : ConLecheX86.F2.Compose.Views} :
    ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ro]
      (vi0 : ConLecheX86.Prove.Store.StoreTImg),
      (ConLecheX86.F2.Prove.Lvl.EquivN.equivListNC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT (ConLecheX86.F2.Compose.Bridge.wTg vi0))).Meets 0
        (Kraken.Labels.label! "lvl_equiv_list") := by
  intro _ _ vi0
  exact equivListNC_wTg_of_callees (ro := ro)
    (fun hk heqv => ConLecheX86.F2.Prove.Lvl.EqvList.lvl_equiv_list_meets hk heqv)
    (fun hk hs hm hi => ConLecheX86.F2.Prove.Lvl.SubstM.lvl_subst_m_meets hk _ hs hm hi)
    (ConLecheX86.F2.Compose.allF4b ConLecheX86.Text.Version26.code ro V).lvl_equiv
    (ConLecheX86.F2.Compose.allF4b ConLecheX86.Text.Version26.code ro V).lvl_simplify
    (fun hk hsimp hsubst hzero hsucc hmax himax =>
      ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq.split_llq hk hsimp hsubst hzero hsucc hmax himax)
    (fun hk => ConLecheX86.F2.Prove.Kept.LeqvGet.leqv_get_meets_f2 hk)
    (fun hk => ConLecheX86.F2.Prove.Kept.LeqvPut.leqv_put_meets_f2 hk)
    (fun hk => ConLecheX86.F2.Compose.Values.F2C3.st_mk_lzero_c3 (ro := ro) hk)
    (fun hk => ConLecheX86.F2.Compose.Values.F2C3.st_mk_lsucc_c3 (ro := ro) hk)
    (fun hk => ConLecheX86.F2.Compose.Values.F2C3.st_mk_lmax_c3 (ro := ro) hk)
    (fun hk => ConLecheX86.F2.Compose.Values.F2C3.st_mk_limax_c3 (ro := ro) hk)
    vi0

end ConLecheX86.F2.Compose.Supply.EquivList
