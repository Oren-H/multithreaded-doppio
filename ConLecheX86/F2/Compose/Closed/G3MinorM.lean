import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Closed.G3MotiveM
import ConLecheX86.F2.Compose.Bridge.SFitWhole
import ConLecheX86.F2.Compose.Bridge.SFitWholeM
import ConLecheX86.F2.Compose.Bridge.Inst1Knot
import ConLecheX86.F2.Compose.Bridge.Inst1KnotM
import ConLecheX86.F2.Compose.Bridge.MakerAppM
import ConLecheX86.F2.Compose.Bridge.B77
import ConLecheX86.F2.Compose.F11Edges.Part88
import ConLecheX86.F2.Compose.F11Edges.PartSpine
import ConLecheX86.F2.Prove.F5.SpineText2
import ConLecheX86.F2.Prove.F11.PiDomsProof
import ConLecheX86.F2.Prove.F11.G4.P2IhParts
import ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Compose.TierF11R
import ConLecheX86.F2.Prove.F11.G4.P2IhPartsText
import ConLecheX86.F2.Prove.F11.PiDomsProofText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed.G3M

section Host

variable [XHost]

/-! ## `inst1_m` for `ib_target_pi_doms_with` at the map -/

theorem inst1m_supplyM [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (hM : M.Is Lb) {L2 : Lim2}
    (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hTV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw) {c : Nat} (hc : 32 ≤ c)
    {k_app k_bvar k_lam k_pi k_let k_proj k_wrap k_irm : Nat}
    (h_app : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k_app)
    (h_bvar : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar k_bvar)
    (h_lam : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k_lam)
    (h_pi : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k_pi)
    (h_let : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k_let)
    (h_proj : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k_proj)
    (h_wrap : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_wrap)
    (h_irm : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k_irm) :
    (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T c).Meets 0 (Kraken.Labels.label! "inst1_m") := by
  show (ConLecheX86.F2.Prove.F11.Dread.inst1C T c).Meets 0 (Kraken.Labels.label! "inst1_m")
  refine ConLecheX86.F2.Compose.Bridge.L38.meets_of_withSFit
    (ConLecheX86.F2.Compose.Bridge.L38.inst1C_fitM hM Lw T hTV c) ?_
  obtain ⟨V, K, I, hI, hcT⟩ := T
  dsimp only at hTV
  subst hTV
  exact ConLecheX86.F2.Compose.Bridge.L38.inst1I_of_nativeM M Lw I
    (ConLecheX86.F2.Prove.F11.TierI.store_eq ⟨_, K, I, hI, hcT⟩)
    (ConLecheX86.F2.Prove.F11.TierI.setStore_eq ⟨_, K, I, hI, hcT⟩)
    (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M Lw) (dm := 16) hc
    ConLecheX86.F2.Compose.Supply.StepWalk.dm16_slack1
    (fun st0 vi0 g dd => ConLecheX86.F2.Compose.Bridge.L38.inst1NC_meets_of_inst1C
      (ConLecheX86.F2.Compose.Supply.StepWalk.inst1M_wk h_irm h_app h_lam h_pi h_bvar h_let h_proj h_wrap
        vi0 st0 g dd))

theorem ib_target_pi_doms_with_closed_ofM [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK]
    (f_ib_alloc : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (hM : M.Is Lb) {L2 : Lim2}
    (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hTV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw)
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_target_pi_doms_with k)
    (nd dI : Nat) (hnd : 64 + dI ≤ nd) (hdI : 32 ≤ dI)
    {k_al k_app k_bvar k_lam k_pi k_let k_proj k_wrap k_irm : Nat}
    (h_al : XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k_al)
    (h_app : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k_app)
    (h_bvar : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar k_bvar)
    (h_lam : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k_lam)
    (h_pi : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k_pi)
    (h_let : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k_let)
    (h_proj : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k_proj)
    (h_wrap : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_wrap)
    (h_irm : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k_irm) :
    (ConLecheX86.F2.Prove.F11.G4T.ACallees.piDomsC T nd).Meets 0
      (Kraken.Labels.label! "ib_target_pi_doms_with") :=
  ConLecheX86.F2.Prove.F11.G4.PiDomsProof.ib_target_pi_doms_with_meets hk T nd dI hnd (f_ib_alloc h_al)
    (inst1m_supplyM M hM Lw T hTV hdI h_app h_bvar h_lam h_pi h_let h_proj h_wrap h_irm)

section C3

variable {ro : Program} [hro : HostOf ConLecheX86.Text.Version37.code ro]
include hro

/-! ## `ib_gen_ih_parts` and `ib_gen_mot_var` at the map -/

theorem ib_gen_ih_parts_c3M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (nd : Nat) (hnd : 80 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.G4.P2.ihPartsIC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_ih_parts") := by
  obtain ⟨_, p_pieces⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_class_gen_pieces
  obtain ⟨_, p_spine⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_spine
  obtain ⟨_, p_alloc⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_alloc
  exact ConLecheX86.F2.Prove.F11.G4.P2.IhParts.ib_gen_ih_parts_meets T p_pieces nd
    (openPisIC_c3M (ro := ro) M L T hV hnd)
    (ConLecheX86.F2.Compose.F11Edges.Part88.edge_ib_gen_ih_parts__spine_len
      (fun hk => ConLecheX86.F2.Prove.F5.Spine.spine_len_meets_f2 hk) p_spine)
    (ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 p_alloc)
    (ConLecheX86.F2.Compose.F11Edges.Part88.edge_ib_gen_ih_parts__spine_fill
      (fun hk => ConLecheX86.F2.Prove.F5.Spine.spine_fill_meets_f2 hk) p_spine)

theorem ib_gen_mot_var_c3vM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (nm : Nat) :
    (ConLecheX86.F2.Prove.F11.G4.P1.motVarC T (nm + 16)).Meets 0 (Kraken.Labels.label! "ib_gen_mot_var") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_class_gen_pieces
  obtain ⟨_, h_lz⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lzero
  obtain ⟨_, h_so⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_sort
  obtain ⟨_, h_mf⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_fvar
  obtain ⟨_, h_gf⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  exact ConLecheX86.F2.Prove.F11.G4.P1.ib_gen_mot_var_meets T hk nm
    (ConLecheX86.F2.Prove.F11.G4.P1.ib_gen_slot_var_meets T hk nm
      (ConLecheX86.F2.Compose.F11Edges.G3M.edge_ib_gen_slot_var__st_mk_lzeroM M
        (fun h => ConLecheX86.F2.Prove.F10.Mk0.st_mk_lzero_meets h (st_gen_fix0_c3R (ro := ro)))
        L T hV nm h_lz)
      (ConLecheX86.F2.Compose.Bridge.G4MkSort.g4MkSortK_of_leaf T
        (ConLecheX86.F2.Compose.Bridge.MakerKnot.MLM.leafMkSortK_of_mkSortCM M L T hV
          (ConLecheX86.F2.Prove.Store.GenMk.st_mk_sort_meets_d10 h_so h_gf) nm))
      (ConLecheX86.F2.Compose.F11Edges.G3M.edge_ib_gen_slot_var__st_mk_fvarM M
        (fun h => ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_meets_d10 h h_gf) L T hV nm h_mf))

/-! ## `ib_class_minor_ty` at the map -/

theorem minor_ty_closed_c3vM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (hM : M.Is Lb)
    (V : ConLecheX86.F2.Compose.Views) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) (nd : Nat) (hnd : 96 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.G4.P6.mtC T (nd + 64)).Meets 0 (Kraken.Labels.label! "ib_class_minor_ty") := by
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  obtain ⟨nm, rfl⟩ : ∃ nm, nd = nm + 16 := ⟨nd - 16, by lia⟩
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_class_minor_ty
  obtain ⟨_, h_gp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_class_gen_pieces
  obtain ⟨_, h_al⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_alloc
  obtain ⟨_, h_pd⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_target_pi_doms_with
  obtain ⟨_, h_na⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_nanon
  obtain ⟨_, h_gfp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  obtain ⟨_, h_ar⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_abs_range
  obtain ⟨_, h_sp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_spine
  obtain ⟨_, hkn⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_mk_app_n
  obtain ⟨_, h_ct⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_close_tele
  obtain ⟨_, h_app⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, h_lam⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, h_pi⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, h_bv⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, h_let⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, h_pj⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, h_ww⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  obtain ⟨_, h_irm⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
  have hc : 112 + 64 ≤ ConLecheX86.Prove.F7.cStackSlack := by unfold ConLecheX86.Prove.F7.cStackSlack; lia
  have hap : (ConLecheX86.F2.Prove.F7.mkAppK T.V (nm + 16)).Meets 0 (Kraken.Labels.label! "st_mk_app") :=
    ConLecheX86.F2.Compose.F11Edges.G3M.edge_ib_class_gen_rec_ty__st_mk_appM M
      (fun h => ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 h) V.WL T hV h_app
  exact ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy.ib_class_minor_ty_meets T (nm + 16) hk
    (ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 h_al)
    (ib_tmaj_at_closedM (fun h => ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 h) M T (nm + 16) h_gp h_al
      h_na h_gfp V.WL hV (llistK_c3M (ro := ro) M V.WL T hV (nm + 16)))
    (openPisIC_c3M (ro := ro) M V.WL T hV (by lia))
    (ib_target_pi_doms_with_closed_ofM
      (fun h => ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 h)
      M hM V.WL T hV h_pd (nm + 16) 32 (by lia) (Nat.le_refl 32)
      h_al h_app h_bv h_lam h_pi h_let h_pj h_ww h_irm)
    (ib_gen_ih_parts_c3M (ro := ro) M V.WL T hV (nm + 16) (by lia))
    (ConLecheX86.F2.Compose.F11Edges.G3M.mkAppNK_g4_atM M (V := V)
      (fun hk' hV' hdg' => mk_app_n_c3R (ro := ro) hk' hV' hdg')
      T hV hkn (by lia))
    (ib_gen_mot_var_c3vM (ro := ro) M V.WL T hV nm)
    hap
    (ConLecheX86.F2.Prove.F11.G4.P1.ib_gen_binders_meets T h_gp
      (ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 h_al))
    (ConLecheX86.F2.Compose.F11Edges.Part151e.edge_ib_gen_motive_ty__ib_close_tele T h_ct (by lia) 112 hc
      (ConLecheX86.F2.Compose.Bridge.LeafAbsMapM.leafAbsRangeK_f5b1M M V.WL T hV h_ar 112 (Nat.le_refl 112)
        h_app h_lam h_pi h_bv h_let h_pj h_ww)
      (ConLecheX86.F2.Compose.Bridge.LeafMakersA.MLM.leafMkPiK_of_mkPiCM M V.WL T hV
        (ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets h_pi) 112))
    (ConLecheX86.F2.Compose.F11Edges.PartSpine.spine_len_meetsK h_sp)
    (ConLecheX86.F2.Compose.Bridge.B77.spine_fill_meetsIC h_sp)
    (ConLecheX86.F2.Compose.Bridge.MakerKnot.MLM.mkConstK_wholeM M V.WL T hV
      (st_mk_const_c3R (ro := ro)) (nm + 16))

/-- **`ib_class_minor_ty` at the map's tier**. -/
theorem minor_ty_closed_c3M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (hM : M.Is Lb)
    (V : ConLecheX86.F2.Compose.Views) (nd : Nat) (hnd : 96 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.G4.P6.mtC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) (nd + 64)).Meets 0
      (Kraken.Labels.label! "ib_class_minor_ty") :=
  minor_ty_closed_c3vM (ro := ro) M hM V (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
    (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL) nd hnd

end C3

end Host

end ConLecheX86.F2.Compose.Closed.G3M
