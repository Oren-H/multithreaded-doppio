import ConLecheX86.F2.Compose.Bridge.RfvDoor
import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version37
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Bridge.RfvKCallees
import ConLecheX86.F2.Compose.Bridge.RfvCanonEraseKM
import ConLecheX86.F2.Compose.Bridge.WalkFitM
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.F2.Compose.Bridge.B11Makers
import ConLecheX86.F2.Compose.Bridge.B11Zero
import ConLecheX86.F2.Compose.Bridge.MakerAppM
import ConLecheX86.F2.Compose.Bridge.PartMakerLeafM
import ConLecheX86.F2.Compose.Closed.st_mk_lam
import ConLecheX86.F2.Compose.Closed.st_mk_pi
import ConLecheX86.F2.Compose.Closed.st_mk_app
import ConLecheX86.F2.Compose.Closed.st_mk_fvar
import ConLecheX86.F2.Compose.Closed.st_mk_const
import ConLecheX86.F2.Compose.Closed.ib_alloc
import ConLecheX86.F2.Compose.Closed.ib_strip_pis
import ConLecheX86.F2.Compose.Closed.lps_eq
import ConLecheX86.F2.Compose.Closed.spine_len
import ConLecheX86.F2.Compose.Closed.ib_target_k53M
import ConLecheX86.F2.Prove.F11.G4T.K53EErase
import ConLecheX86.F2.Prove.F11.G4T.K53EFinal
import ConLecheX86.F2.Prove.F11.DmatchTcmEC
import ConLecheX86.F2.Prove.F11.G0.Alloc
import ConLecheX86.F2.Prove.F11.RfvRow
import ConLecheX86.F2.Prove.F5.MkAppN2
import ConLecheX86.F2.Prove.F5.SpineText2
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Store.GenMk2
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.Compose.Bridge.B11Gen
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Compose.Closed.ib_nest_occ
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.F2.Prove.F11.G4T.K53EEraseText
import ConLecheX86.F2.Prove.F11.DmatchTcmECText
import ConLecheX86.F2.Prove.F5.MkAppN2Text
import ConLecheX86.F2.Prove.Store.MkProj2Text
import ConLecheX86.F2.Prove.F10.Mk0Text

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open Kraken.X64.Parser

namespace ConLecheX86.F2.Compose.Closed.FAEM

/-- **`ib_target_k53_erase` at `eraseEC` on the map's view**, closed. -/
theorem erase_closed_ecM [XHost] {code ro : Program} [ConLecheX86.Compose.HostOf code ro] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK]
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
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_target_k53 k)
    {nd ndr dg : Nat} (hnd : 80 + ndr ≤ nd) (hndr : 80 ≤ ndr)
    (hdm : 80 + (dg + 32) ≤ ConLecheX86.Prove.F7.cStackSlack) :
    (ConLecheX86.F2.Prove.F11.G4T.K53Erase.eraseEC T nd).Meets 0
      (Kraken.Labels.label! "ib_target_k53_erase") := by
  obtain ⟨_, h_al⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_alloc
  obtain ⟨_, h_rf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_replace_fvars
  obtain ⟨_, h_ww⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_walk_wrap
  obtain ⟨_, h_app⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_app
  obtain ⟨_, h_lam⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_lam
  obtain ⟨_, h_pi⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_pi
  obtain ⟨_, h_let⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_let
  obtain ⟨_, h_proj⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_proj
  obtain ⟨_, h_sort⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_sort
  obtain ⟨_, h_const⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_const
  obtain ⟨_, h_fvar⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_fvar
  obtain ⟨_, h_lzero⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_lzero
  obtain ⟨_, h_gf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_gen_fix
  obtain ⟨_, h_appn⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_mk_app_n
  have hgf := ConLecheX86.F2.Prove.Store.GenFix.st_gen_fix_meets_f2 h_gf
  have hgf0 := ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 h_gf
  have happ := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 h_app
  have hslack : ConLecheX86.Prove.F7.cStackSlack = 331776 := rfl
  have hdm32 : dg + 32 < 2 ^ 32 := by lia
  refine ConLecheX86.F2.Prove.F11.G4T.K53Erase.ib_target_k53_erase_meetsE T hk hnd
    (ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 h_al) ?_
  refine ConLecheX86.F2.Compose.Bridge.RfvTwo.replaceEraseK_of_door M L T hV (dm := dg + 32) hndr
    hdm (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M L)
    (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M L) ?_
  intro vi0 st0 dd
  have C : ConLecheX86.F2.Prove.F11.Rfv.RfvCallees (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV vi0 st0) (dg + 32) :=
    ConLecheX86.F2.Compose.Bridge.RfvK.rfvCallees_knot (V := ConLecheX86.F2.Compose.Bridge.wTg vi0) st0
      happ (ConLecheX86.F2.Compose.Closed.st_mk_lam_closed h_lam)
      (ConLecheX86.F2.Compose.Closed.st_mk_pi_closed h_pi)
      (ConLecheX86.F2.Compose.Bridge.wTg_keep vi0)
      (ConLecheX86.F2.Compose.Bridge.B11.mkLetVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG vi0)
        (ConLecheX86.F2.Prove.Store.MkLet.st_mk_let_meets_f2 h_let))
      (ConLecheX86.F2.Compose.Bridge.B11.mkProjVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG vi0)
        (ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 h_proj))
      (ConLecheX86.F2.Compose.Bridge.B11.mkSortVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG vi0)
        (ConLecheX86.F2.Prove.Store.GenMk.st_mk_sort_meets_f2 h_sort hgf0))
      (ConLecheX86.F2.Compose.Bridge.B11.mkConstVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG vi0)
        (ConLecheX86.F2.Prove.Store.GenMk.st_mk_const_meets_f2 h_const hgf0))
      (ConLecheX86.F2.Compose.Bridge.B11.mkFVarVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG vi0)
        (ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_meets_f2 h_fvar hgf0))
      (ConLecheX86.F2.Compose.Bridge.B11.mkLZeroVC2_of_native (ConLecheX86.F2.Compose.Bridge.genPartG vi0)
        (ConLecheX86.F2.Prove.F10.Mk0.st_mk_lzero_meets h_lzero hgf0))
      (ConLecheX86.F2.Prove.F5.MkAppN.mk_app_n_meets h_appn (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV vi0 st0)
        (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV_keep vi0 st0) (dg := dg) (by lia)
        (ConLecheX86.Compose.Bridge.B11.meets_any happ dg))
      (ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_f2 h_ww) hdm32
  exact ConLecheX86.F2.Compose.Bridge.RfvTwo.rfvDoor_of h_rf
    (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV vi0 st0) (dg + 32) C dd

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
    (_P_lvl_equiv_list : ConLecheX86.Text.F2.fn.lvl_equiv_list <:+: code)
    (_P_lvl_equiv : ConLecheX86.Text.Version37.fn.lvl_equiv <:+: code)
    (_P_leqv_get : ConLecheX86.Text.F2.fn.leqv_get <:+: code)
    (_P_leqv_put : ConLecheX86.Text.F2.fn.leqv_put <:+: code)
    (_P_lvl_simplify : ConLecheX86.Text.F2.fn.lvl_simplify <:+: code)
    (_P_lvl_leq : ConLecheX86.F2.Prove.Lvl.Leq.leqText <:+: code)
    (_P_lvl_subst : ConLecheX86.Text.Version37.fn.lvl_subst_m <:+: code)
    (_P_st_mk_lsucc : ConLecheX86.Text.Version37.fn.st_mk_lsucc <:+: code)
    (_P_st_mk_lmax : ConLecheX86.Text.Version37.fn.st_mk_lmax <:+: code)
    (_P_st_mk_limax : ConLecheX86.Text.Version37.fn.st_mk_limax <:+: code)
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_target_k53 k)
    {nd nde ndc ndp ndn ndt ndr dg : Nat}
    (hnd : 160 + nde ≤ nd ∧ 160 + ndc ≤ nd ∧ 160 + ndp ≤ nd ∧ 160 + ndn ≤ nd ∧ 160 + ndt ≤ nd ∧
      80 + ndr ≤ nde)
    (hndr : 80 ≤ ndr) (hdm : 80 + (dg + 32) ≤ ConLecheX86.Prove.F7.cStackSlack) (hndn : 96 ≤ ndn)
    (nl nf np : Nat) (hnl : 80 + nl ≤ ndt) (hnf : 80 + nf ≤ ndt) (hnp : 80 + np ≤ ndt)
    (_hnl96 : 96 ≤ nl)
    (htpd : (ConLecheX86.F2.Prove.F11.Dmatch.TcmEC.tpdEC T np).Meets 0
      (Kraken.Labels.label! "ib_target_params_defeq"))
    (h_lvl : (ConLecheX86.F2.Prove.F11.lvlEqListK T nl).Meets 0 (Kraken.Labels.label! "lvl_equiv_list")) :
    (ConLecheX86.F2.Prove.F11.G4T.K53.k53EC T nd).Meets 0 (Kraken.Labels.label! "ib_target_k53") := by
  obtain ⟨_, h_al⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_alloc
  obtain ⟨_, h_app⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_app
  obtain ⟨_, h_const⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_const
  obtain ⟨_, h_sp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_strip_pis
  obtain ⟨_, h_le⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_lps_eq
  obtain ⟨_, h_spine⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_spine
  obtain ⟨_, h_no⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_nest_occ
  obtain ⟨_, h_tc⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_target_class_match
  obtain ⟨_, h_mf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_fvar
  have hma : (ConLecheX86.F2.Prove.F7.mkAppK T.V ndp).Meets 0 (Kraken.Labels.label! "st_mk_app") := by
    rw [hV]
    exact ConLecheX86.F2.Compose.Bridge.MakerAppM.mkAppK_of_mkAppCM M L
      (ConLecheX86.F2.Compose.Closed.st_mk_app_closed h_app) ndp
  exact ConLecheX86.F2.Prove.F11.G4T.K53.ib_target_k53_meetsE T hk
    ⟨hnd.1, hnd.2.1, hnd.2.2.1, hnd.2.2.2.1, hnd.2.2.2.2.1⟩
    (@ConLecheX86.F2.Compose.Closed.ib_strip_pis_closed _ ConLecheX86.Model.RState T.I _ h_sp)
    (erase_closed_ecM (code := code) (ro := ro) P_ib_alloc P_ib_replace_fvars P_walk_wrap
      P_st_mk_app P_st_mk_lam P_st_mk_pi P_st_mk_let P_st_mk_proj P_st_mk_sort P_st_mk_const P_st_mk_fvar
      P_st_mk_lzero P_st_gen_fix P_mk_app_n M L T hV hk hnd.2.2.2.2.2 hndr hdm)
    (ConLecheX86.F2.Compose.Closed.lps_eq_closed h_le)
    (ConLecheX86.F2.Compose.Closed.spine_len_closed h_spine)
    (ConLecheX86.F2.Prove.F5.Spine.spine_fill_meets_f2 h_spine)
    (ConLecheX86.F2.Compose.Closed.ib_alloc_closed h_al)
    (ConLecheX86.F2.Compose.Bridge.MakerKnot.MLM.mkConstK_wholeM M L T hV
      (ConLecheX86.F2.Compose.Closed.st_mk_const_closed (code := code) (ro := ro) P_st_gen_fix h_const) ndc)
    hma
    (ConLecheX86.F2.Compose.Supply.PartM.nestOccRK_of_nestOccKM M L T hV hndn
      (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M L)
      (ConLecheX86.F2.Compose.Closed.ib_nest_occ_closed (code := code) (ro := ro) P_lps_has P_walk_wrap h_no))
    (ConLecheX86.F2.Prove.F11.Dmatch.TcmEC.tcm_meets_env h_tc T ndt nl nf np hnl hnf hnp h_lvl
      (ConLecheX86.F2.Compose.Closed.ib_alloc_closed h_al)
      (ConLecheX86.F2.Compose.Supply.PartKnotM.mkFVarK_tierM M L T hV
        (ConLecheX86.F2.Compose.Closed.st_mk_fvar_closed (code := code) (ro := ro) P_st_gen_fix h_mf) nf) htpd)

end ConLecheX86.F2.Compose.Closed.FAEM
