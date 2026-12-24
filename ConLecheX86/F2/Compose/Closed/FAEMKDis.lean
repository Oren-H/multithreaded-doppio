import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Closed.FAEMK
import ConLecheX86.F2.Compose.Bridge.F4ListKM
import ConLecheX86.F2.Compose.BridgeF4ListK
import ConLecheX86.F2.Compose.BridgeF4
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.F2.Compose.Closed.lvl_simplify
import ConLecheX86.F2.Compose.Closed.lvl_leq_core
import ConLecheX86.F2.Compose.Closed.leqv_get
import ConLecheX86.F2.Compose.Closed.leqv_put
import ConLecheX86.F2.Prove.Lvl.EqvList
import ConLecheX86.F2.Prove.Lvl.EquivTop
import ConLecheX86.F2.Prove.View.Laws.LKeep
import ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq
import ConLecheX86.F2.Prove.Lvl.EqvListText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open Kraken.X64.Parser

namespace ConLecheX86.F2.Compose.Closed.FAEMKDis

theorem k53_closed_ecM [XHost] {code ro : Program} [ConLecheX86.Compose.HostOf code ro] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK]
    (P_ib_alloc : ConLecheX86.Text.F2.fn.ib_alloc <:+: code)
    (P_ib_replace_fvars : ConLecheX86.Text.Version37.fn.ib_replace_fvars <:+: code)
    (P_walk_wrap : ConLecheX86.Text.F2.fn.walk_wrap <:+: code)
    (P_st_mk_app : ConLecheX86.Text.Version37.fn.st_mk_app <:+: code)
    (P_st_mk_lam : ConLecheX86.Text.Version37.fn.st_mk_lam <:+: code)
    (P_st_mk_pi : ConLecheX86.Text.Version37.fn.st_mk_pi <:+: code)
    (P_st_mk_let : ConLecheX86.Text.Version37.fn.st_mk_let <:+: code)
    (P_st_mk_proj : ConLecheX86.Text.Version37.fn.st_mk_proj <:+: code)
    (P_st_mk_sort : ConLecheX86.Text.Version37.fn.st_mk_sort <:+: code)
    (P_st_mk_const : ConLecheX86.Text.Version37.fn.st_mk_const <:+: code)
    (P_st_mk_fvar : ConLecheX86.Text.Version37.fn.st_mk_fvar <:+: code)
    (P_st_mk_lzero : ConLecheX86.Text.Version37.fn.st_mk_lzero <:+: code)
    (P_st_gen_fix : ConLecheX86.Text.Version37.fn.st_gen_fix <:+: code)
    (P_mk_app_n : ConLecheX86.Text.Version37.fn.mk_app_n <:+: code)
    (P_ib_strip_pis : ConLecheX86.Text.F2.fn.ib_strip_pis <:+: code)
    (P_lps_eq : ConLecheX86.Text.F2.fn.lps_eq <:+: code)
    (P_spine : ConLecheX86.Text.F2.fn.spine <:+: code)
    (P_ib_nest_occ : ConLecheX86.Text.Version37.fn.ib_nest_occ <:+: code)
    (P_lps_has : ConLecheX86.Text.F2.fn.lps_has <:+: code)
    (P_ib_target_class_match : ConLecheX86.Text.F2.fn.ib_target_class_match <:+: code)
    (P_lvl_equiv_list : ConLecheX86.Text.F2.fn.lvl_equiv_list <:+: code)
    (P_lvl_equiv : ConLecheX86.Text.Version37.fn.lvl_equiv <:+: code)
    (P_leqv_get : ConLecheX86.Text.F2.fn.leqv_get <:+: code)
    (P_leqv_put : ConLecheX86.Text.F2.fn.leqv_put <:+: code)
    (P_lvl_simplify : ConLecheX86.Text.F2.fn.lvl_simplify <:+: code)
    (P_lvl_leq : ConLecheX86.F2.Prove.Lvl.Leq.leqText <:+: code)
    (P_lvl_subst : ConLecheX86.Text.Version37.fn.lvl_subst_m <:+: code)
    (P_st_mk_lsucc : ConLecheX86.Text.Version37.fn.st_mk_lsucc <:+: code)
    (P_st_mk_lmax : ConLecheX86.Text.Version37.fn.st_mk_lmax <:+: code)
    (P_st_mk_limax : ConLecheX86.Text.Version37.fn.st_mk_limax <:+: code)
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_target_k53 k)
    {nd nde ndc ndp ndn ndt ndr dg : Nat}
    (hnd : 160 + nde ≤ nd ∧ 160 + ndc ≤ nd ∧ 160 + ndp ≤ nd ∧ 160 + ndn ≤ nd ∧ 160 + ndt ≤ nd ∧
      80 + ndr ≤ nde)
    (hndr : 80 ≤ ndr) (hdm : 80 + (dg + 32) ≤ ConLecheX86.Prove.F7.cStackSlack) (hndn : 96 ≤ ndn)
    (nl nf np : Nat) (hnl : 80 + nl ≤ ndt) (hnf : 80 + nf ≤ ndt) (hnp : 80 + np ≤ ndt)
    (hnl96 : 96 ≤ nl)
    (htpd : (ConLecheX86.F2.Prove.F11.Dmatch.TcmEC.tpdEC T np).Meets 0
      (Kraken.Labels.label! "ib_target_params_defeq")) :
    (ConLecheX86.F2.Prove.F11.G4T.K53.k53EC T nd).Meets 0 (Kraken.Labels.label! "ib_target_k53") := by
  obtain ⟨_, h_lel⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_lvl_equiv_list
  obtain ⟨_, h_leqv⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_lvl_equiv
  obtain ⟨_, h_get⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_leqv_get
  obtain ⟨_, h_put⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_leqv_put
  obtain ⟨_, h_simp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_lvl_simplify
  obtain ⟨_, h_leq⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_lvl_leq
  have hnp_lv : ∀ vi0, (ConLecheX86.F2.Prove.Lvl.EquivN.equivListNC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT (ConLecheX86.F2.Compose.Bridge.wTg vi0))).Meets 0
      (Kraken.Labels.label! "lvl_equiv_list") := fun vi0 => by
    have G := ConLecheX86.F2.Compose.Bridge.genPartG vi0
    have hkeep : ConLecheX86.F2.Prove.Lvl.LvlC.LKeep (ConLecheX86.F2.Compose.Bridge.wTg vi0) :=
      ConLecheX86.F2.Compose.Bridge.lkeep_wTg (fun {_ _ _ _ _} => ConLecheX86.F2.Prove.View.lkeep_storeT) vi0
    exact ConLecheX86.F2.Prove.Lvl.EqvList.lvl_equiv_list_meets h_lel
      (ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq.equiv_llq h_leq h_leqv (ConLecheX86.F2.Compose.Closed.leqv_get_closed h_get)
        (ConLecheX86.F2.Compose.Closed.leqv_put_closed h_put)
        (ConLecheX86.F2.Compose.Closed.lvl_simplify_closed (code := code) (ro := ro) P_st_mk_lsucc P_st_mk_lmax
          P_st_mk_limax P_st_gen_fix G hkeep h_simp)
        (ConLecheX86.F2.Compose.Closed.lvl_leq_core_closed (code := code) (ro := ro) P_lvl_simplify P_lvl_subst
          P_st_mk_lzero P_st_mk_lsucc P_st_mk_lmax P_st_mk_limax P_st_gen_fix G hkeep h_leq))
  have h_lvl := ConLecheX86.F2.Compose.Bridge.F4ListKM.lvlEqListK_of_nativeM
    (fun T {_nd _d} {_e} hnd h => ConLecheX86.F2.Compose.Bridge.lvlEqListK_of_equivListK T hnd h) M L hnp_lv T hV hnl96
  exact ConLecheX86.F2.Compose.Closed.FAEM.k53_closed_ecM (code := code) (ro := ro)
    P_ib_alloc P_ib_replace_fvars P_walk_wrap P_st_mk_app P_st_mk_lam P_st_mk_pi P_st_mk_let
    P_st_mk_proj P_st_mk_sort P_st_mk_const P_st_mk_fvar P_st_mk_lzero P_st_gen_fix P_mk_app_n
    P_ib_strip_pis P_lps_eq P_spine P_ib_nest_occ P_lps_has P_ib_target_class_match P_lvl_equiv_list
    P_lvl_equiv P_leqv_get P_leqv_put P_lvl_simplify P_lvl_leq P_lvl_subst P_st_mk_lsucc P_st_mk_lmax
    P_st_mk_limax M L T hV hk hnd hndr hdm hndn nl nf np hnl hnf hnp hnl96 htpd h_lvl

end ConLecheX86.F2.Compose.Closed.FAEMKDis
