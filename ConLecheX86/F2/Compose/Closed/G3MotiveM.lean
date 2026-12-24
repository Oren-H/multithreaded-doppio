import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Closed.G3GrtM
import ConLecheX86.F2.Compose.Bridge.B16MakersM
import ConLecheX86.F2.Compose.Supply.OpenPisM
import ConLecheX86.F2.Compose.Supply.Part117
import ConLecheX86.F2.Compose.Supply.PartF
import ConLecheX86.F2.Compose.Bridge.InstListWEM
import ConLecheX86.F2.Prove.F5.InstListText
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.Store.GenVarProof2
import ConLecheX86.F2.Prove.F11.G4.P1MotiveTy
import ConLecheX86.F2.Prove.F11.G4.P1Binders
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Compose.TierF11R
import ConLecheX86.F2.Prove.F11.G4.P1MotiveTyText
import ConLecheX86.F2.Prove.F11.G4.P1BindersText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed.G3M

section Host

variable [XHost]

/-! ## The two edges of `ib_gen_motive_ty` at the map -/

theorem edge_ib_gen_motive_ty__st_mk_sortM
    (f_st_mk_sort : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_sort k →
      ConLecheX86.F2.Prove.Store.MkSort.mkSortC.Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {k : Nat}
    (p_st_mk_sort : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_sort k) (nd : Nat) :
    (ConLecheX86.F2.Prove.F11.G4.mkSortK T nd).Meets 0 (Kraken.Labels.label! "st_mk_sort") :=
  ConLecheX86.F2.Compose.Bridge.G4MkSort.g4MkSortK_of_leaf T
    (ConLecheX86.F2.Compose.Bridge.MakerKnot.MLM.leafMkSortK_of_mkSortCM M L T hV
      (f_st_mk_sort p_st_mk_sort) nd)

theorem edge_ib_gen_motive_ty__st_mk_piM
    (f_st_mk_pi : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k →
      ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {k : Nat}
    (p_st_mk_pi : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k) (nd : Nat) :
    (ConLecheX86.F2.Prove.F11.G4.mkPiK T nd).Meets 0 (Kraken.Labels.label! "st_mk_pi") :=
  ConLecheX86.F2.Compose.Bridge.LeafMakersA.MLM.leafMkPiK_of_mkPiCM M L T hV (f_st_mk_pi p_st_mk_pi) nd

theorem llistK_c3M {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (nm : Nat) :
    (ConLecheX86.F2.Prove.F11.G4.mkLListK T nm).Meets 0 (Kraken.Labels.label! "st_mk_llist") := by
  obtain ⟨_, h_ll⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_llist
  exact ConLecheX86.F2.Compose.Bridge.B16MakersM.mkLListK_g4_of_textM h_ll M L T hV nm

theorem openPisIC_c3M {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    {nd : Nat} (hnd : 80 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis") := by
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  obtain ⟨_, h_op⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_open_pis
  obtain ⟨_, h_mf⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_fvar
  obtain ⟨_, h_il⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_inst_list
  obtain ⟨_, h_rm⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
  obtain ⟨_, h_app⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, h_lam⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, h_pi⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, h_bv⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, h_let⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, h_pj⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, h_ww⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  obtain ⟨_, h_gf⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  exact ConLecheX86.F2.Compose.Supply.OpenPisM.openPisIC_whole_fM
    @ConLecheX86.F2.Compose.Supply.Part117.ib_open_pis_clauses
    @ConLecheX86.F2.Compose.Supply.Part117.instList_dw_f
    @ConLecheX86.F2.Compose.Bridge.instListWC_of_rangeC_EM
    (fun hk => ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 hk)
    (fun hk => ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets hk)
    (fun hk => ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets hk)
    (fun hk => ConLecheX86.F2.Prove.Store.MkBVar.st_mk_bvar_meets_f2 hk)
    (fun hk => ConLecheX86.F2.Prove.Store.MkLet.st_mk_let_meets_f2 hk)
    (fun hk => ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 hk)
    (fun hk => ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_fn hk)
    (fun hk hr cal hgo g dd => ConLecheX86.F2.Prove.F5.InstList.inst_list_meets_text hk hr cal hgo g dd)
    (fun hk => ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_meets_d10 hk h_gf)
    M L T hV hnd h_op h_mf h_il h_rm h_app h_lam h_pi h_bv h_let h_pj h_ww

section C3

variable {ro : Program} [hro : HostOf ConLecheX86.Text.Version37.code ro]
include hro

/-! ## `ib_class_gen_rec_ty` at the map's tier, nothing left -/

theorem ib_class_gen_rec_ty_c3M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (hM : M.Is Lb)
    (V : ConLecheX86.F2.Compose.Views) (nd : Nat) (hnd : 144 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.G4.P5.grtC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
      (Kraken.Labels.label! "ib_class_gen_rec_ty") :=
  ib_class_gen_rec_ty_c3M_of (ro := ro) M hM V
    (llistK_c3M (ro := ro) M V.WL _
      (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL) 80)
    (openPisIC_c3M (ro := ro) M V.WL _
      (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL) (Nat.le_refl 80))
    nd hnd

/-! ## `ib_gen_motive_ty` at the map -/

theorem ib_gen_motive_ty_c3vM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (hM : M.Is Lb)
    (V : ConLecheX86.F2.Compose.Views) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_gen_pieces k)
    (nd nm nM : Nat) (hnm : nm + 48 ≤ nd) (hnM : nM + 48 ≤ nd) (hnd : 40 ≤ nd) (h80 : 80 ≤ nM)
    (hslack : nM + 464 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hno : ∀ S B x, X86WP.Heap.SepProp.NoRO (ConLecheX86.F2.Prove.F7.KCells T.V S B x)) :
    (ConLecheX86.F2.Prove.F11.G4.P2.motiveTyIC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_motive_ty") := by
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  obtain ⟨_, h_al⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_alloc
  obtain ⟨_, h_na⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_nanon
  obtain ⟨_, h_gf⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  obtain ⟨_, h_so⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_sort
  obtain ⟨_, h_ap⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, h_la⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, h_pi⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, h_bv⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, h_le⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, h_pr⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, h_wr⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  obtain ⟨_, h_ar⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_abs_range
  obtain ⟨_, h_ct⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_close_tele
  have hc : 112 + 64 ≤ ConLecheX86.Prove.F7.cStackSlack := by unfold ConLecheX86.Prove.F7.cStackSlack; lia
  exact ConLecheX86.F2.Prove.F11.G4.P1.ib_gen_motive_ty_meets T hk nd nm nM hnm hnM (by lia) hno
    (ib_tmaj_at_closedM (fun h => ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 h) M T nm hk h_al h_na h_gf
      V.WL hV (llistK_c3M (ro := ro) M V.WL T hV nm))
    (ib_gen_major_c3vM (ro := ro) M hM V T hV hk nM 0 (by lia) h80 hslack
      (openPisIC_c3M (ro := ro) M V.WL T hV h80))
    (edge_ib_gen_motive_ty__st_mk_sortM
      (fun h => ConLecheX86.F2.Prove.Store.GenMk.st_mk_sort_meets_d10 h h_gf) M V.WL T hV h_so nd)
    (edge_ib_gen_motive_ty__st_mk_piM
      (fun h => ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets h) M V.WL T hV h_pi nd)
    (ConLecheX86.F2.Prove.F11.G4.P1.ib_gen_binders_meets T hk
      (ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 h_al))
    (ConLecheX86.F2.Compose.F11Edges.Part151e.edge_ib_gen_motive_ty__ib_close_tele T h_ct hnd 112 hc
      (ConLecheX86.F2.Compose.Bridge.LeafAbsMapM.leafAbsRangeK_f5b1M M V.WL T hV h_ar 112 (Nat.le_refl 112)
        h_ap h_la h_pi h_bv h_le h_pr h_wr)
      (ConLecheX86.F2.Compose.Bridge.LeafMakersA.MLM.leafMkPiK_of_mkPiCM M V.WL T hV
        (ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets h_pi) 112))

/-- **`ib_gen_motive_ty` at the map's tier** (room and ceiling as `ib_gen_motive_ty_c3vM`). -/
theorem gen_motive_ty_closed_c3M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (hM : M.Is Lb)
    (V : ConLecheX86.F2.Compose.Views)
    (nd nm nM : Nat) (hnm : nm + 48 ≤ nd) (hnM : nM + 48 ≤ nd)
    (hnd : 40 ≤ nd) (h80 : 80 ≤ nM) (hslack : nM + 464 ≤ ConLecheX86.Prove.F7.cStackSlack) :
    (ConLecheX86.F2.Prove.F11.G4.P2.motiveTyIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
      (Kraken.Labels.label! "ib_gen_motive_ty") := by
  obtain ⟨_, h_gp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_class_gen_pieces
  exact ib_gen_motive_ty_c3vM (ro := ro) M hM V (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
    (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL) h_gp nd nm nM hnm hnM hnd h80 hslack
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO

/-! ## At the full map: the originals' statements -/

end C3

end Host

end ConLecheX86.F2.Compose.Closed.G3M
