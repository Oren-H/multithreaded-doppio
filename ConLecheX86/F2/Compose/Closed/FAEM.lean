import ConLecheX86.F2.Compose.Bridge.RfvDoor
import ConLecheX86.F2.Compose.Bridge.FvarDoor
import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86.F2.Compose.Supply.BlockWalks
import ConLecheX86.F2.Compose.Supply.ZeroWordsText
import ConLecheX86.F2.Prove.Store.MkApp2Text
import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version37
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P1TmajAtE
import ConLecheX86.F2.Prove.F11.DmatchTcmEC
import ConLecheX86.F2.Prove.F11.TpdE
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.Tpd3Hlb
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F5.HasLooseBVarK
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Compose.Bridge.FvarRangeKM
import ConLecheX86.F2.Prove.F11.G0.FvarRange
import ConLecheX86.F2.Prove.F11.G0.Strip
import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeEFinal
import ConLecheX86.F2.Prove.F11.G4T.K53ESpec
import ConLecheX86.F2.Prove.F11.PiDomsEC
import ConLecheX86.F2.Compose.Bridge.WalkFitM
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Prove.F11.G0.FvarRangeText
import ConLecheX86.F2.Prove.F11.G0.StripText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Closed.FAEM

variable {L2 : ConLecheX86.Model.Lim2}

theorem tmaj_c3_ecM {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro] (M : LMap)
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (nm : Nat)
    (ib_tmaj_at_meetsE : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_class_gen_pieces k → ∀ (nm : Nat),
      (ConLecheX86.F2.Prove.F11.G4.mkNAnonK T nm).Meets 0 (Kraken.Labels.label! "st_mk_nanon") →
      (ConLecheX86.F2.Prove.F11.G4.mkLListK T nm).Meets 0 (Kraken.Labels.label! "st_mk_llist") →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
      (ConLecheX86.F2.Prove.F11.G4.P1.tmajAtEC T nm).Meets 0 (Kraken.Labels.label! "ib_tmaj_at"))
    (nanonK_c3M : ∀ (M : LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ (nm : Nat),
      (ConLecheX86.F2.Prove.F11.G4.mkNAnonK T nm).Meets 0 (Kraken.Labels.label! "st_mk_nanon"))
    (llistK_c3M : ∀ (M : LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ (nm : Nat),
      (ConLecheX86.F2.Prove.F11.G4.mkLListK T nm).Meets 0 (Kraken.Labels.label! "st_mk_llist"))
    (ib_alloc_closed : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) :
    (ConLecheX86.F2.Prove.F11.G4.P1.tmajAtEC T nm).Meets 0 (Kraken.Labels.label! "ib_tmaj_at") := by
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_ib_class_gen_pieces
  obtain ⟨_, h_al⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_alloc
  exact ib_tmaj_at_meetsE T hk nm (nanonK_c3M M L T hV nm) (llistK_c3M M L T hV nm) (ib_alloc_closed h_al)

theorem tpd_closed_ecM [XHost] {code ro : Program} [ConLecheX86.Compose.HostOf code ro] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK]
    (P_has_loose_bvar : ConLecheX86.Text.F2.fn.has_loose_bvar <:+: code)
    (P_ib_fvar_range : ConLecheX86.Text.Version37.fn.ib_fvar_range <:+: code)
    (P_ib_replace_fvars : ConLecheX86.Text.Version37.fn.ib_replace_fvars <:+: code)
    (P_walk_wrap : ConLecheX86.Text.F2.fn.walk_wrap <:+: code)
    (P_st_mk_app : ConLecheX86.Text.Version37.fn.st_mk_app <:+: code)
    (P_st_mk_lam : ConLecheX86.Text.Version37.fn.st_mk_lam <:+: code)
    (P_st_mk_pi : ConLecheX86.Text.Version37.fn.st_mk_pi <:+: code)
    (P_st_mk_let : ConLecheX86.Text.Version37.fn.st_mk_let <:+: code)
    (P_st_mk_proj : ConLecheX86.Text.Version37.fn.st_mk_proj <:+: code)
    (P_st_mk_bvar : ConLecheX86.Text.Version37.fn.st_mk_bvar <:+: code)
    (P_st_mk_sort : ConLecheX86.Text.Version37.fn.st_mk_sort <:+: code)
    (P_st_mk_const : ConLecheX86.Text.Version37.fn.st_mk_const <:+: code)
    (P_st_mk_fvar : ConLecheX86.Text.Version37.fn.st_mk_fvar <:+: code)
    (P_st_mk_lzero : ConLecheX86.Text.Version37.fn.st_mk_lzero <:+: code)
    (P_st_gen_fix : ConLecheX86.Text.Version37.fn.st_gen_fix <:+: code)
    (P_mk_app_n : ConLecheX86.Text.Version37.fn.mk_app_n <:+: code)
    (P_ib_target_abs : ConLecheX86.Text.Version37.fn.ib_target_abs <:+: code)
    (M : LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_target_params_defeq k)
    (nd nh nr nc : Nat) (hnh : 128 + nh ≤ nd) (hnr : 128 + nr ≤ nd) (hnc : 128 + nc ≤ nd)
    (hna : 128 + ConLecheX86.Prove.F11.TargetAbs.taNeed ≤ nd)
    (hnr80 : 112 ≤ nr) (hnc80 : 80 ≤ nc) {dg : Nat} (hdm : 80 + (dg + 32) ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hinf : (ConLecheX86.F2.Prove.F7.inferC T.V T.K ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "infer"))
    (hdq : (ConLecheX86.F2.Prove.F7.defeqC T.V T.K ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "defeq"))
    (rfvV : ConLecheX86.Prove.Store.StoreTImg → Store → Tables2)
    (hlbInK_of_hlbInKV : ∀ {T : ConLecheX86.F2.Prove.F11.TierI} {nd d : Nat} {l : Int64},
      (ConLecheX86.F2.Prove.F5.HasLooseBVar.hlbInKV T.V nd).Meets d l →
      (ConLecheX86.F2.Prove.F11.hlbInK T nd).Meets d l)
    (has_loose_bvar_in_closed : ∀ {code ro : Program} [ConLecheX86.Compose.HostOf code ro],
      ConLecheX86.Text.F2.fn.has_loose_bvar <:+: code →
      ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (lbvViewWholeM : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) (M : LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ConLecheX86.F2.Prove.F5.HasLooseBVar.LbvView T.V)
    (walk_wrap_closed : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k →
      ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (replaceCanonK_of_rfvTopCM : ∀ (M : LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
      (T : ConLecheX86.F2.Prove.F11.TierI), T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L →
      ∀ {dm nd : Nat}, 80 ≤ nd → 80 + dm ≤ ConLecheX86.Prove.F7.cStackSlack →
      type_of% (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M L) →
      type_of% (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M L) →
      (∀ (vi0 : ConLecheX86.Prove.Store.StoreTImg) (st0 : Store) (dd : Nat),
        ConLecheX86.F2.Compose.Bridge.RfvTwo.RfvDoor (rfvV vi0 st0) dm dd) →
      (ConLecheX86.F2.Prove.F11.replaceCanonK T nd).Meets 0 (Kraken.Labels.label! "ib_replace_fvars"))
    (rfv_top_at_rfvV_closed : ∀ {code ro : Program} [ConLecheX86.Compose.HostOf code ro] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK],
      ConLecheX86.Text.Version37.fn.ib_replace_fvars <:+: code → ConLecheX86.Text.F2.fn.walk_wrap <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_app <:+: code → ConLecheX86.Text.Version37.fn.st_mk_lam <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_pi <:+: code → ConLecheX86.Text.Version37.fn.st_mk_let <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_proj <:+: code → ConLecheX86.Text.Version37.fn.st_mk_sort <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_const <:+: code → ConLecheX86.Text.Version37.fn.st_mk_fvar <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_lzero <:+: code → ConLecheX86.Text.Version37.fn.st_gen_fix <:+: code →
      ConLecheX86.Text.Version37.fn.mk_app_n <:+: code →
      ∀ {dg : Nat}, 80 + (dg + 32) ≤ ConLecheX86.Prove.F7.cStackSlack →
      ∀ (vi0 : ConLecheX86.Prove.Store.StoreTImg) (st0 : Store) (dd : Nat),
        ConLecheX86.F2.Compose.Bridge.RfvTwo.RfvDoor (rfvV vi0 st0) (dg + 32) dd)
    (targetAbsK_of_codeM : ∀ (M : LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
      (T : ConLecheX86.F2.Prove.F11.TierI), T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L →
      ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.ib_target_abs k →
      ∀ {kap kla kpi kbv kle kpr kwr : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app kap → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam kla →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi kpi → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kbv →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let kle → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj kpr →
      XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kwr →
      (ConLecheX86.F2.Prove.F11.TargetAbs.targetAbsK T).Meets 0 (Kraken.Labels.label! "ib_target_abs"))
    (bvarBound65536_wholeM : ∀ (M : LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2),
      ConLecheX86.F2.Prove.F11.Tpd3.BvarBound65536 (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
    (bvarB_sat_ok : ∀ (T : ConLecheX86.F2.Prove.F11.TierI), ConLecheX86.F2.Prove.F11.Tpd3.SatWalkOK T) :
    (ConLecheX86.F2.Prove.F11.Dmatch.TcmEC.tpdEC T nd).Meets 0 (Kraken.Labels.label! "ib_target_params_defeq") := by
  obtain ⟨_, h_fr⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_fvar_range
  obtain ⟨_, h_ww⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_walk_wrap
  obtain ⟨_, h_abs⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_target_abs
  obtain ⟨_, h_app⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_app
  obtain ⟨_, h_lam⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_lam
  obtain ⟨_, h_pi⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_pi
  obtain ⟨_, h_bvar⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_bvar
  obtain ⟨_, h_let⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_let
  obtain ⟨_, h_proj⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_proj
  exact ConLecheX86.F2.Prove.F11.PartTpd.ib_target_params_defeq_meets_env T hk nd nh nr nc hnh hnr hnc hna
    (hlbInK_of_hlbInKV
      (ConLecheX86.F2.Prove.F5.HasLooseBVar.hlbInKV_of_readC (lbvViewWholeM T M L hV)
        (has_loose_bvar_in_closed (code := code) (ro := ro) P_has_loose_bvar)))
    (ConLecheX86.F2.Compose.Bridge.FvarTwo.fvarRangeK_of_door M L T hV hnr80
      (@ConLecheX86.F2.Compose.Bridge.FvarTwo.fvarDoor_of _ _ _ T.I _ h_fr))
    (replaceCanonK_of_rfvTopCM M L T hV (dm := dg + 32) hnc80 hdm
      (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M L)
      (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M L)
      (rfv_top_at_rfvV_closed (code := code) (ro := ro) P_ib_replace_fvars P_walk_wrap P_st_mk_app
        P_st_mk_lam P_st_mk_pi P_st_mk_let P_st_mk_proj P_st_mk_sort P_st_mk_const P_st_mk_fvar
        P_st_mk_lzero P_st_gen_fix P_mk_app_n hdm))
    (targetAbsK_of_codeM M L T hV h_abs h_app h_lam h_pi h_bvar h_let h_proj h_ww)
    hinf hdq
    (by rw [hV]; exact bvarBound65536_wholeM M L)
    (bvarB_sat_ok T)

theorem fields_agree_closed_ecM [XHost] {code ro : Program} [ConLecheX86.Compose.HostOf code ro] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK]
    (P_ib_target_k53 : ConLecheX86.Text.F2.fn.ib_target_k53 <:+: code)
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
    (M : LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_fields_agree k)
    (nd nn ndt nd1 nd2 : Nat) (hn : 64 + nn ≤ nd) (ht : ndt + 112 ≤ nd) (hn1 : 64 + nd1 ≤ nn)
    (hn2 : 64 + nd2 ≤ nn)
    {nde ndc ndp ndn ndt' ndr dg : Nat}
    (hk5 : 160 + nde ≤ nd2 ∧ 160 + ndc ≤ nd2 ∧ 160 + ndp ≤ nd2 ∧ 160 + ndn ≤ nd2 ∧ 160 + ndt' ≤ nd2 ∧
      80 + ndr ≤ nde)
    (hndr : 80 ≤ ndr) (hdm : 80 + (dg + 32) ≤ ConLecheX86.Prove.F7.cStackSlack) (hndn : 96 ≤ ndn)
    (nl nf np : Nat) (hnl : 80 + nl ≤ ndt') (hnf : 80 + nf ≤ ndt') (hnp : 80 + np ≤ ndt')
    (hnl96 : 96 ≤ nl)
    (htpd : (ConLecheX86.F2.Prove.F11.Dmatch.TcmEC.tpdEC T np).Meets 0
      (Kraken.Labels.label! "ib_target_params_defeq"))
    (hta : (ConLecheX86.F2.Prove.F11.G4.P1.tmajAtEC T ndt).Meets 0 (Kraken.Labels.label! "ib_tmaj_at"))
    (hpd : (ConLecheX86.F2.Prove.F11.G4T.ACallees.piDomsEC T nd1).Meets 0
      (Kraken.Labels.label! "ib_target_pi_doms_with"))
    (k53_closed_ecM : ∀ {code ro : Program} [ConLecheX86.Compose.HostOf code ro] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK],
      ConLecheX86.Text.F2.fn.ib_alloc <:+: code →
      ConLecheX86.Text.Version37.fn.ib_replace_fvars <:+: code →
      ConLecheX86.Text.F2.fn.walk_wrap <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_app <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_lam <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_pi <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_let <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_proj <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_sort <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_const <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_fvar <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_lzero <:+: code →
      ConLecheX86.Text.Version37.fn.st_gen_fix <:+: code →
      ConLecheX86.Text.Version37.fn.mk_app_n <:+: code →
      ConLecheX86.Text.F2.fn.ib_strip_pis <:+: code →
      ConLecheX86.Text.F2.fn.lps_eq <:+: code →
      ConLecheX86.Text.F2.fn.spine <:+: code →
      ConLecheX86.Text.Version37.fn.ib_nest_occ <:+: code →
      ConLecheX86.Text.F2.fn.lps_has <:+: code →
      ConLecheX86.Text.F2.fn.ib_target_class_match <:+: code →
      ConLecheX86.Text.F2.fn.lvl_equiv_list <:+: code →
      ConLecheX86.Text.Version37.fn.lvl_equiv <:+: code →
      ConLecheX86.Text.F2.fn.leqv_get <:+: code →
      ConLecheX86.Text.F2.fn.leqv_put <:+: code →
      ConLecheX86.Text.F2.fn.lvl_simplify <:+: code →
      ConLecheX86.F2.Prove.Lvl.Leq.leqText <:+: code →
      ConLecheX86.Text.Version37.fn.lvl_subst_m <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_lsucc <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_lmax <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_limax <:+: code →
      ∀ (M : LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L →
      ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_target_k53 k →
      ∀ {nd nde ndc ndp ndn ndt ndr dg : Nat},
      (160 + nde ≤ nd ∧ 160 + ndc ≤ nd ∧ 160 + ndp ≤ nd ∧ 160 + ndn ≤ nd ∧ 160 + ndt ≤ nd ∧ 80 + ndr ≤ nde) →
      80 ≤ ndr → 80 + (dg + 32) ≤ ConLecheX86.Prove.F7.cStackSlack → 96 ≤ ndn →
      ∀ (nl nf np : Nat), 80 + nl ≤ ndt → 80 + nf ≤ ndt → 80 + np ≤ ndt → 96 ≤ nl →
      (ConLecheX86.F2.Prove.F11.Dmatch.TcmEC.tpdEC T np).Meets 0 (Kraken.Labels.label! "ib_target_params_defeq") →
      (ConLecheX86.F2.Prove.F11.G4T.K53.k53EC T nd).Meets 0 (Kraken.Labels.label! "ib_target_k53")) :
    (ConLecheX86.F2.Prove.F11.G4T.FieldsAgree.fieldsAgreeEC T nd).Meets 0
      (Kraken.Labels.label! "ib_class_fields_agree") := by
  obtain ⟨_, h_k53⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_target_k53
  obtain ⟨_, h_sp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_strip_pis
  exact ConLecheX86.F2.Prove.F11.G4T.FieldsAgree.fields_agree_meets_textE T hk nd nn ndt nd1 nd2 hn ht hn1 hn2
    (@ConLecheX86.F2.Prove.F11.G0.Strip.ib_strip_pis_meets _ _ T.I _ h_sp) hta hpd
    (k53_closed_ecM (code := code) (ro := ro) P_ib_alloc P_ib_replace_fvars P_walk_wrap P_st_mk_app P_st_mk_lam P_st_mk_pi P_st_mk_let P_st_mk_proj P_st_mk_sort P_st_mk_const P_st_mk_fvar P_st_mk_lzero P_st_gen_fix P_mk_app_n P_ib_strip_pis P_lps_eq P_spine P_ib_nest_occ P_lps_has P_ib_target_class_match P_lvl_equiv_list P_lvl_equiv P_leqv_get P_leqv_put P_lvl_simplify P_lvl_leq P_lvl_subst P_st_mk_lsucc P_st_mk_lmax P_st_mk_limax
      M L T hV h_k53 hk5 hndr hdm hndn nl nf np hnl hnf hnp hnl96 htpd)

theorem fields_agree_c3_ecM [XHost] {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    (M : LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    (nd nn ndt nd1 nd2 : Nat) (hn : 64 + nn ≤ nd) (ht : ndt + 112 ≤ nd) (hn1 : 64 + nd1 ≤ nn)
    (hn2 : 64 + nd2 ≤ nn)
    {nde ndc ndp ndn ndt' ndr dg : Nat}
    (hk5 : 160 + nde ≤ nd2 ∧ 160 + ndc ≤ nd2 ∧ 160 + ndp ≤ nd2 ∧ 160 + ndn ≤ nd2 ∧ 160 + ndt' ≤ nd2 ∧
      80 + ndr ≤ nde)
    (hndr : 80 ≤ ndr) (hdm : 80 + (dg + 32) ≤ ConLecheX86.Prove.F7.cStackSlack) (hndn : 96 ≤ ndn)
    (nl nf np : Nat) (hnl : 80 + nl ≤ ndt') (hnf : 80 + nf ≤ ndt') (hnp : 80 + np ≤ ndt')
    (hnl96 : 96 ≤ nl)
    (nh nr nc : Nat) (hnh : 128 + nh ≤ np) (hnr : 128 + nr ≤ np) (hnc : 128 + nc ≤ np)
    (hna : 128 + ConLecheX86.Prove.F11.TargetAbs.taNeed ≤ np) (hnr80 : 112 ≤ nr) (hnc80 : 80 ≤ nc)
    (hinf : (ConLecheX86.F2.Prove.F7.inferC T.V T.K ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "infer"))
    (hdq : (ConLecheX86.F2.Prove.F7.defeqC T.V T.K ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "defeq"))
    (hpd : (ConLecheX86.F2.Prove.F11.G4T.ACallees.piDomsEC T nd1).Meets 0
      (Kraken.Labels.label! "ib_target_pi_doms_with"))
    (ib_tmaj_at_meetsE : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_class_gen_pieces k → ∀ (nm : Nat),
      (ConLecheX86.F2.Prove.F11.G4.mkNAnonK T nm).Meets 0 (Kraken.Labels.label! "st_mk_nanon") →
      (ConLecheX86.F2.Prove.F11.G4.mkLListK T nm).Meets 0 (Kraken.Labels.label! "st_mk_llist") →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
      (ConLecheX86.F2.Prove.F11.G4.P1.tmajAtEC T nm).Meets 0 (Kraken.Labels.label! "ib_tmaj_at"))
    (nanonK_c3M : ∀ (M : LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ (nm : Nat),
      (ConLecheX86.F2.Prove.F11.G4.mkNAnonK T nm).Meets 0 (Kraken.Labels.label! "st_mk_nanon"))
    (llistK_c3M : ∀ (M : LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ (nm : Nat),
      (ConLecheX86.F2.Prove.F11.G4.mkLListK T nm).Meets 0 (Kraken.Labels.label! "st_mk_llist"))
    (ib_alloc_closed : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (rfvV : ConLecheX86.Prove.Store.StoreTImg → Store → Tables2)
    (has_loose_bvar_in_closed : ∀ {code ro : Program} [ConLecheX86.Compose.HostOf code ro],
      ConLecheX86.Text.F2.fn.has_loose_bvar <:+: code →
      ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hlbInK_of_hlbInKV : ∀ {T : ConLecheX86.F2.Prove.F11.TierI} {nd d : Nat} {l : Int64},
      (ConLecheX86.F2.Prove.F5.HasLooseBVar.hlbInKV T.V nd).Meets d l →
      (ConLecheX86.F2.Prove.F11.hlbInK T nd).Meets d l)
    (lbvViewWholeM : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) (M : LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ConLecheX86.F2.Prove.F5.HasLooseBVar.LbvView T.V)
    (walk_wrap_closed : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k →
      ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (replaceCanonK_of_rfvTopCM : ∀ (M : LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
      (T : ConLecheX86.F2.Prove.F11.TierI), T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L →
      ∀ {dm nd : Nat}, 80 ≤ nd → 80 + dm ≤ ConLecheX86.Prove.F7.cStackSlack →
      type_of% (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M L) →
      type_of% (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M L) →
      (∀ (vi0 : ConLecheX86.Prove.Store.StoreTImg) (st0 : Store) (dd : Nat),
        ConLecheX86.F2.Compose.Bridge.RfvTwo.RfvDoor (rfvV vi0 st0) dm dd) →
      (ConLecheX86.F2.Prove.F11.replaceCanonK T nd).Meets 0 (Kraken.Labels.label! "ib_replace_fvars"))
    (rfv_top_at_rfvV_closed : ∀ {code ro : Program} [ConLecheX86.Compose.HostOf code ro] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK],
      ConLecheX86.Text.Version37.fn.ib_replace_fvars <:+: code → ConLecheX86.Text.F2.fn.walk_wrap <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_app <:+: code → ConLecheX86.Text.Version37.fn.st_mk_lam <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_pi <:+: code → ConLecheX86.Text.Version37.fn.st_mk_let <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_proj <:+: code → ConLecheX86.Text.Version37.fn.st_mk_sort <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_const <:+: code → ConLecheX86.Text.Version37.fn.st_mk_fvar <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_lzero <:+: code → ConLecheX86.Text.Version37.fn.st_gen_fix <:+: code →
      ConLecheX86.Text.Version37.fn.mk_app_n <:+: code →
      ∀ {dg : Nat}, 80 + (dg + 32) ≤ ConLecheX86.Prove.F7.cStackSlack →
      ∀ (vi0 : ConLecheX86.Prove.Store.StoreTImg) (st0 : Store) (dd : Nat),
        ConLecheX86.F2.Compose.Bridge.RfvTwo.RfvDoor (rfvV vi0 st0) (dg + 32) dd)
    (targetAbsK_of_codeM : ∀ (M : LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
      (T : ConLecheX86.F2.Prove.F11.TierI), T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L →
      ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.ib_target_abs k →
      ∀ {kap kla kpi kbv kle kpr kwr : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app kap → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam kla →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi kpi → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kbv →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let kle → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj kpr →
      XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kwr →
      (ConLecheX86.F2.Prove.F11.TargetAbs.targetAbsK T).Meets 0 (Kraken.Labels.label! "ib_target_abs"))
    (bvarBound65536_wholeM : ∀ (M : LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2),
      ConLecheX86.F2.Prove.F11.Tpd3.BvarBound65536 (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
    (bvarB_sat_ok : ∀ (T : ConLecheX86.F2.Prove.F11.TierI), ConLecheX86.F2.Prove.F11.Tpd3.SatWalkOK T)
    (k53_closed_ecM : ∀ {code ro : Program} [ConLecheX86.Compose.HostOf code ro] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK],
      ConLecheX86.Text.F2.fn.ib_alloc <:+: code →
      ConLecheX86.Text.Version37.fn.ib_replace_fvars <:+: code →
      ConLecheX86.Text.F2.fn.walk_wrap <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_app <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_lam <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_pi <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_let <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_proj <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_sort <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_const <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_fvar <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_lzero <:+: code →
      ConLecheX86.Text.Version37.fn.st_gen_fix <:+: code →
      ConLecheX86.Text.Version37.fn.mk_app_n <:+: code →
      ConLecheX86.Text.F2.fn.ib_strip_pis <:+: code →
      ConLecheX86.Text.F2.fn.lps_eq <:+: code →
      ConLecheX86.Text.F2.fn.spine <:+: code →
      ConLecheX86.Text.Version37.fn.ib_nest_occ <:+: code →
      ConLecheX86.Text.F2.fn.lps_has <:+: code →
      ConLecheX86.Text.F2.fn.ib_target_class_match <:+: code →
      ConLecheX86.Text.F2.fn.lvl_equiv_list <:+: code →
      ConLecheX86.Text.Version37.fn.lvl_equiv <:+: code →
      ConLecheX86.Text.F2.fn.leqv_get <:+: code →
      ConLecheX86.Text.F2.fn.leqv_put <:+: code →
      ConLecheX86.Text.F2.fn.lvl_simplify <:+: code →
      ConLecheX86.F2.Prove.Lvl.Leq.leqText <:+: code →
      ConLecheX86.Text.Version37.fn.lvl_subst_m <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_lsucc <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_lmax <:+: code →
      ConLecheX86.Text.Version37.fn.st_mk_limax <:+: code →
      ∀ (M : LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L →
      ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_target_k53 k →
      ∀ {nd nde ndc ndp ndn ndt ndr dg : Nat},
      (160 + nde ≤ nd ∧ 160 + ndc ≤ nd ∧ 160 + ndp ≤ nd ∧ 160 + ndn ≤ nd ∧ 160 + ndt ≤ nd ∧ 80 + ndr ≤ nde) →
      80 ≤ ndr → 80 + (dg + 32) ≤ ConLecheX86.Prove.F7.cStackSlack → 96 ≤ ndn →
      ∀ (nl nf np : Nat), 80 + nl ≤ ndt → 80 + nf ≤ ndt → 80 + np ≤ ndt → 96 ≤ nl →
      (ConLecheX86.F2.Prove.F11.Dmatch.TcmEC.tpdEC T np).Meets 0 (Kraken.Labels.label! "ib_target_params_defeq") →
      (ConLecheX86.F2.Prove.F11.G4T.K53.k53EC T nd).Meets 0 (Kraken.Labels.label! "ib_target_k53")) :
    (ConLecheX86.F2.Prove.F11.G4T.FieldsAgree.fieldsAgreeEC T nd).Meets 0
      (Kraken.Labels.label! "ib_class_fields_agree") := by
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G4T1_ib_class_fields_agree
  obtain ⟨_, hkt⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_IbTpd1_ib_target_params_defeq
  exact fields_agree_closed_ecM (code := ConLecheX86.Text.Version37.code) (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11G4T1_ib_target_k53 ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_alloc ConLecheX86.F2.Compose.Placed3.inf3t_F11Walk2_ib_replace_fvars ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_app ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_lam ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_pi ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_let ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_proj ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_sort ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_const ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_fvar ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lzero ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_gen_fix ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_mk_app_n ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_strip_pis ConLecheX86.F2.Compose.Placed3.inf3t_Lps_lps_eq ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_spine ConLecheX86.F2.Compose.Placed3.inf3t_F11Walk1_ib_nest_occ ConLecheX86.F2.Compose.Placed3.inf3t_Lps_lps_has ConLecheX86.F2.Compose.Placed3.inf3t_F11Class1_ib_target_class_match ConLecheX86.F2.Compose.Placed3.inf3t_Lvl1_lvl_equiv_list ConLecheX86.F2.Compose.Placed3.inf3t_Lvl1_lvl_equiv ConLecheX86.F2.Compose.Placed3.inf3t_F8BMemo1_leqv_get ConLecheX86.F2.Compose.Placed3.inf3t_F8BMemo1_leqv_put ConLecheX86.F2.Compose.Placed3.inf3t_Lvl1_lvl_simplify ConLecheX86.F2.Compose.Placed3.inf3t_Lvl1_lvl_leq ConLecheX86.F2.Compose.Placed3.inf3_lvl_subst_m ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lsucc ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lmax ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_limax
    M L T hV hk nd nn ndt nd1 nd2 hn ht hn1 hn2 hk5 hndr hdm hndn nl nf np hnl hnf hnp hnl96
    (tpd_closed_ecM (code := ConLecheX86.Text.Version37.code) (ro := ro)
      ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_has_loose_bvar ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_fvar_range ConLecheX86.F2.Compose.Placed3.inf3t_F11Walk2_ib_replace_fvars ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_app ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_lam ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_pi ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_let ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_proj ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_bvar ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_sort ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_const ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_fvar ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lzero ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_gen_fix ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_mk_app_n ConLecheX86.F2.Compose.Placed3.inf3t_F11Class1_ib_target_abs
      M L T hV hkt np nh nr nc hnh hnr hnc hna hnr80 hnc80 hdm hinf hdq
      (rfvV := rfvV) (has_loose_bvar_in_closed := @has_loose_bvar_in_closed) (hlbInK_of_hlbInKV := hlbInK_of_hlbInKV) (lbvViewWholeM := lbvViewWholeM) (walk_wrap_closed := walk_wrap_closed) (replaceCanonK_of_rfvTopCM := replaceCanonK_of_rfvTopCM) (rfv_top_at_rfvV_closed := @rfv_top_at_rfvV_closed) (targetAbsK_of_codeM := targetAbsK_of_codeM) (bvarBound65536_wholeM := bvarBound65536_wholeM) (bvarB_sat_ok := bvarB_sat_ok))
    (tmaj_c3_ecM (ro := ro) M L T hV ndt (ib_tmaj_at_meetsE := ib_tmaj_at_meetsE) (nanonK_c3M := nanonK_c3M) (llistK_c3M := llistK_c3M) (ib_alloc_closed := ib_alloc_closed)) hpd
    (k53_closed_ecM := @k53_closed_ecM)

end ConLecheX86.F2.Compose.Closed.FAEM
