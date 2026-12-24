import ConLecheX86Text.Version37
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.F11Edges.G3EdgesM
import ConLecheX86.F2.Compose.F11Edges.Part151e
import ConLecheX86.F2.Compose.Bridge.G4MkSort
import ConLecheX86.F2.Compose.Bridge.PartMakerLeafM
import ConLecheX86.F2.Compose.Bridge.LeafAbsMapM
import ConLecheX86.F2.Compose.Bridge.PartB21M
import ConLecheX86.F2.Compose.Bridge.B21
import ConLecheX86.F2.Compose.Bridge.InstPisWith
import ConLecheX86.F2.Compose.Bridge.Inst1MKnotM
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Compose.Supply.StepWalk
import ConLecheX86.F2.Compose.F5
import ConLecheX86.F2.Prove.F11.G4.P1SlotVar
import ConLecheX86.F2.Prove.F11.G4.P1MotVar
import ConLecheX86.F2.Prove.F11.G4.P1TmajAt
import ConLecheX86.F2.Prove.F11.G4.P1GetD
import ConLecheX86.F2.Prove.F11.G4.P2Major
import ConLecheX86.F2.Prove.F11.G4.P5GrtMeets
import ConLecheX86.F2.Prove.F11.InstPisWith
import ConLecheX86.F2.Prove.F11.InstPisWithEnv
import ConLecheX86.F2.Prove.F11.G0.Alloc
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.Store.GenMk0Full2
import ConLecheX86.F2.Prove.Store.GenMkFull2
import ConLecheX86.F2.Prove.Store.GenMk2
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.F2.Prove.F11.G4.P2MajorText
import ConLecheX86.F2.Prove.F11.G4.P1TmajAtText
import ConLecheX86.F2.Prove.F11.G4.P1SlotVarText
import ConLecheX86.F2.Prove.F11.InstPisWithEnvText
import ConLecheX86.F2.Prove.F11.G4.P1GetDText
import ConLecheX86.F2.Prove.F11.G4.P1MotVarText
import ConLecheX86.F2.Compose.Bridge.B21Text
import ConLecheX86.F2.Compose.Bridge.LeafAbsMapMText
import ConLecheX86.F2.Compose.Supply.PartWalkText
import ConLecheX86.F2.Compose.Supply.ZeroWordsText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed.G3M

/-! ## `ib_gen_slot_var` and `ib_gen_mot_var` at the map's tier -/

theorem ib_gen_slot_var_closed_c3M {ro : Program} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    {V : ConLecheX86.F2.Compose.Views} :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (nm : Nat),
      (ConLecheX86.F2.Prove.F11.G4.P1.slotVarC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nm).Meets 0
        (Kraken.Labels.label! "ib_gen_slot_var") := by
  intro _ _ nm
  have hVw : (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL :=
    ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_class_gen_pieces
  obtain ⟨_, hkz⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lzero
  obtain ⟨_, hks⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_sort
  obtain ⟨_, hkf⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_fvar
  obtain ⟨_, hgf⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  exact ConLecheX86.F2.Prove.F11.G4.P1.ib_gen_slot_var_meets (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hk nm
    (ConLecheX86.F2.Compose.F11Edges.G3M.edge_ib_gen_slot_var__st_mk_lzeroM M
      (fun h => ConLecheX86.F2.Prove.F10.Mk0.st_mk_lzero_meets_full_f2 h hgf)
      V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hVw nm hkz)
    (ConLecheX86.F2.Compose.Bridge.G4MkSort.g4MkSortK_of_leaf (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
      (ConLecheX86.F2.Compose.Bridge.MakerKnot.MLM.leafMkSortK_of_mkSortCM M V.WL
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hVw
        (ConLecheX86.F2.Prove.Store.GenMk.st_mk_sort_meets_d10 hks hgf) nm))
    (ConLecheX86.F2.Compose.F11Edges.G3M.edge_ib_gen_slot_var__st_mk_fvarM M
      (fun h => ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_meets_d10 h hgf)
      V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hVw nm hkf)

theorem ib_gen_mot_var_closed_c3M {ro : Program} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    {V : ConLecheX86.F2.Compose.Views} :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (nm : Nat),
      (ConLecheX86.F2.Prove.F11.G4.P1.motVarC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) (nm + 16)).Meets 0
        (Kraken.Labels.label! "ib_gen_mot_var") := by
  intro _ _ nm
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_class_gen_pieces
  exact ConLecheX86.F2.Prove.F11.G4.P1.ib_gen_mot_var_meets (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hk nm
    (ib_gen_slot_var_closed_c3M (ro := ro) M (V := V) nm)

section Host

variable [XHost]

theorem ib_tmaj_at_closedM
    (f_alloc : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (T : ConLecheX86.F2.Prove.F11.TierI)
    {k k_al k_na k_gf : Nat} (nm : Nat)
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_gen_pieces k)
    (h_al : XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k_al)
    (h_na : XInfixAt ConLecheX86.Text.F2.fn.st_mk_nanon k_na)
    (h_gf : XInfixAt ConLecheX86.Text.Version37.fn.st_gen_fix k_gf)
    {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    (hll : (ConLecheX86.F2.Prove.F11.G4.mkLListK T nm).Meets 0 (Kraken.Labels.label! "st_mk_llist")) :
    (ConLecheX86.F2.Prove.F11.G4.P1.tmajAtC T nm).Meets 0 (Kraken.Labels.label! "ib_tmaj_at") :=
  ConLecheX86.F2.Prove.F11.G4.P1.ib_tmaj_at_meets T hk nm
    (ConLecheX86.F2.Compose.F11Edges.G3M.edge_ib_tmaj_at__st_mk_nanonM M
      (fun h => ConLecheX86.F2.Prove.F10.Mk0.st_mk_nanon_meets_full_f2 h h_gf) L T hV h_na nm)
    hll (f_alloc h_al)

/-! ## `ib_inst_pis_with` at the map -/

theorem inst1M_field_plain_noSlackM [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] {V : ConLecheX86.F2.Compose.Views} {ka kl kp kb ke kj kw : Nat}
    (hka : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app ka)
    (hkl : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam kl)
    (hkp : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi kp)
    (hkb : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kb)
    (hke : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let ke)
    (hkj : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj kj)
    (hkw : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kw)
    {k : Nat} (nd : Nat) (hk : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k) (hnd : 32 ≤ nd)
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (hM : M.Is Lb) :
    (ConLecheX86.F2.Prove.F7.inst1K (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) nd).Meets 0
      (Kraken.Labels.label! "inst1_m") :=
  ConLecheX86.F2.Compose.Bridge.L18M.inst1K_of_native_plainM hM V.WL
    (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M V.WL) (dm := 16) hnd
    ConLecheX86.F2.Compose.Supply.StepWalk.dm16_slack1
    (fun st0 vi0 g dd => ConLecheX86.F2.Compose.Supply.StepWalk.inst1M_wk hk hka hkl hkp hkb hke hkj hkw vi0 st0 g dd)

theorem ib_inst_pis_with_fieldM [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] {V : ConLecheX86.F2.Compose.Views} {ka kl kp kb ke kj kw : Nat}
    (hka : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app ka)
    (hkl : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam kl)
    (hkp : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi kp)
    (hkb : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kb)
    (hke : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let ke)
    (hkj : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj kj)
    (hkw : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kw)
    {k_irm : Nat} (p_inst_rev_m : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k_irm)
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (hM : M.Is Lb)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hTV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_inst_pis_with k)
    (nd : Nat) (h32 : 32 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.InstPis.ipwC T nd).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with") :=
  ConLecheX86.F2.Prove.F11.InstPis.ib_inst_pis_with_meets T nd hk
    (hTV ▸ inst1M_field_plain_noSlackM (V := V) hka hkl hkp hkb hke hkj hkw nd p_inst_rev_m h32 M hM)

section C3

variable {ro : Program} [hro : HostOf ConLecheX86.Text.Version37.code ro]
include hro

/-! ## Three leaves at a free read-only part -/

theorem st_gen_fix0_c3R :
    ConLecheX86.F2.Prove.Store.GenFix0.genFix0C.Meets 0 (Kraken.Labels.label! "st_gen_fix0") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  exact ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 hk

theorem st_mk_const_c3R :
    ConLecheX86.F2.Prove.Store.MkConst.mkConstC.Meets 0 (Kraken.Labels.label! "st_mk_const") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_const
  exact ConLecheX86.F2.Prove.Store.GenMk.st_mk_const_meets_f2 hk (st_gen_fix0_c3R (ro := ro))

theorem mk_app_n_c3R {T : ConLecheX86.Prove.Store.Tables2} {dg k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.mk_app_n k) (hV : ConLecheX86.Prove.Store.TablesKeep2 T)
    (hdg : dg + 32 < 2 ^ 64) :
    (ConLecheX86.F2.Prove.F5.MkAppN.mkAppNC T).Meets (dg + 32) (Kraken.Labels.label! "mk_app_n") := by
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  obtain ⟨_, h_app⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  exact ConLecheX86.F2.Compose.F5.mk_app_n_filler hV hdg hk h_app

theorem ib_inst_pis_with_c3M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (hM : M.Is Lb)
    (V : ConLecheX86.F2.Compose.Views) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hTV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) (nd : Nat) (h32 : 32 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.InstPis.ipwC T nd).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with") := by
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  obtain ⟨_, hka⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, hkl⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, hkp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, hkb⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, hke⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, hkj⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, hkw⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  obtain ⟨_, hkm⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_inst_pis_with
  exact ib_inst_pis_with_fieldM (V := V) hka hkl hkp hkb hke hkj hkw hkm M hM T hTV hk nd h32

/-- **`ib_inst_pis_with` in the env-keeping form `ipwEC` at the map**, at a free `ro`. -/
theorem ib_inst_pis_with_env_c3M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (hM : M.Is Lb)
    (V : ConLecheX86.F2.Compose.Views) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hTV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) (nd : Nat) (h32 : 32 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.InstPis.ipwEC T nd).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with") := by
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  obtain ⟨_, hka⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, hkl⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, hkp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, hkb⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, hke⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, hkj⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, hkw⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  obtain ⟨_, hkm⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_inst_pis_with
  exact ConLecheX86.F2.Prove.F11.InstPis.ib_inst_pis_with_meets_env T nd hk
    (hTV ▸ inst1M_field_plain_noSlackM (V := V) hka hkl hkp hkb hke hkj hkw nd hkm h32 M hM)

/-! ## `ib_gen_major` at the map -/

theorem ib_gen_major_c3vM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (hM : M.Is Lb)
    (V : ConLecheX86.F2.Compose.Views) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_gen_pieces k)
    (nd nb : Nat) (hnb : nb + 16 ≤ nd) (h80 : 80 ≤ nd) (_hslack : nd + 464 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hop : (ConLecheX86.F2.Prove.F11.openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis")) :
    (ConLecheX86.F2.Prove.F11.G4.P2.majorIC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_major") := by
  obtain ⟨_, hkb⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, hkn⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_mk_app_n
  have BL : ConLecheX86.F2.Compose.Bridge.B21.BvarLaws T.V :=
    hV ▸ ConLecheX86.F2.Compose.Bridge.B21M.bvarLawsWholeM M V.WL
  exact ConLecheX86.F2.Prove.F11.G4.P2.Major.ib_gen_major_meets T hk nd nb hnb
    (ConLecheX86.F2.Prove.F11.G4.P1.ib_gen_get_d_meets T hk nb
      (ConLecheX86.F2.Compose.Bridge.B21.st_mk_bvar_meetsK BL hkb))
    (ConLecheX86.F2.Compose.Bridge.instPisWithIC_of_ipwC (by lia)
      (ib_inst_pis_with_c3M (ro := ro) M hM V T hV (nd - 48) (by lia)))
    hop
    (ConLecheX86.F2.Compose.Bridge.MakerKnot.MLM.mkConstK_wholeM M V.WL T hV
      (st_mk_const_c3R (ro := ro)) nd)
    (ConLecheX86.F2.Compose.F11Edges.G3M.mkAppNK_g4_atM M (V := V)
      (fun hk' hV' hdg' => mk_app_n_c3R (ro := ro) hk' hV' hdg')
      T hV hkn (by lia))

end C3

/-! ## `ib_close_tele` at the map -/

theorem close_tele_closedM [ConLecheX86.F2.Prove.Store.MkApp.FarOK] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK]
    (f_st_mk_pi : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k →
      ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    {k_ct k_ar kap kla kpi kbv kle kpr kwr : Nat}
    (h_ct : XInfixAt ConLecheX86.Text.F2.fn.ib_close_tele k_ct)
    (h_ar : XInfixAt ConLecheX86.Text.Version37.fn.abs_range k_ar)
    (hap : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app kap)
    (hla : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam kla)
    (hpi : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi kpi)
    (hbv : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kbv)
    (hle : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let kle)
    (hpr : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj kpr)
    (hwr : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kwr)
    {nc : Nat} (hnc : 40 ≤ nc) (c : Nat) (hc : c + 64 ≤ ConLecheX86.Prove.F7.cStackSlack) (hc112 : 112 ≤ c) :
    (ConLecheX86.F2.Prove.F11.G4.closeTeleIC T nc).Meets 0 (Kraken.Labels.label! "ib_close_tele") :=
  ConLecheX86.F2.Compose.F11Edges.Part151e.edge_ib_class_gen_rec_ty__ib_close_tele T h_ct hnc c hc
    (ConLecheX86.F2.Compose.Bridge.LeafAbsMapM.leafAbsRangeK_f5b1M M L T hV h_ar c hc112
      hap hla hpi hbv hle hpr hwr)
    (ConLecheX86.F2.Compose.Bridge.LeafMakersA.MLM.leafMkPiK_of_mkPiCM M L T hV (f_st_mk_pi hpi) c)

/-! ## `ib_class_gen_rec_ty` at the map's tier, given its three F11 callees -/

theorem ib_class_gen_rec_ty_c3_ofM {ro : Program} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    {V : ConLecheX86.F2.Compose.Views} {nc : Nat}
    [HostOf ConLecheX86.Text.Version37.code ro]
    (htm : (ConLecheX86.F2.Prove.F11.G4.P1.tmajAtC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nc).Meets 0
      (Kraken.Labels.label! "ib_tmaj_at"))
    (hmaj : (ConLecheX86.F2.Prove.F11.G4.P2.majorIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nc).Meets 0
      (Kraken.Labels.label! "ib_gen_major"))
    (hmv : (ConLecheX86.F2.Prove.F11.G4.P1.motVarC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nc).Meets 0
      (Kraken.Labels.label! "ib_gen_mot_var"))
    (nd : Nat) (hnc : 40 ≤ nc) (hnd : nc + 64 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.G4.P5.grtC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
      (Kraken.Labels.label! "ib_class_gen_rec_ty") := by
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_class_gen_rec_ty
  obtain ⟨_, h_al⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_alloc
  obtain ⟨_, h_ct⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_close_tele
  obtain ⟨_, h_ar⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_abs_range
  obtain ⟨_, p_an⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_mk_app_n
  obtain ⟨_, hap⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, hfv⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_fvar
  obtain ⟨_, hla⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, hpi⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, hbv⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, hle⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, hpr⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, hwr⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  obtain ⟨_, hgf⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  have hVw : (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL :=
    ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL
  exact ConLecheX86.F2.Prove.F11.G4.P5.Grt.grt_meets_f11gen1 (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hk nd nc
    hnd htm hmaj
    (ConLecheX86.F2.Compose.F11Edges.G3M.edge_ib_class_gen_rec_ty__st_mk_fvarM M
      (fun h => ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_meets_d10 h hgf) V.WL _ hVw hfv nc)
    (ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 h_al)
    hmv
    (ConLecheX86.F2.Compose.F11Edges.G3M.edge_ib_class_gen_rec_ty__mk_app_nM M (V := V)
      (fun h hT hdg => ConLecheX86.F2.Compose.F5.mk_app_n_filler hT hdg h hap) _ hVw p_an (by lia))
    (ConLecheX86.F2.Compose.F11Edges.G3M.edge_ib_class_gen_rec_ty__st_mk_appM M
      (fun h => ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 h) V.WL _ hVw hap)
    (close_tele_closedM (fun h => ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets h) M V.WL _ hVw
      h_ct h_ar hap hla hpi hbv hle hpr hwr (by lia) 112 (by decide) (by decide))

section C3b

variable {ro : Program} [hro : HostOf ConLecheX86.Text.Version37.code ro]
include hro

theorem ib_class_gen_rec_ty_c3M_of (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (hM : M.Is Lb)
    (V : ConLecheX86.F2.Compose.Views)
    (hll : (ConLecheX86.F2.Prove.F11.G4.mkLListK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 80).Meets 0
      (Kraken.Labels.label! "st_mk_llist"))
    (hop : (ConLecheX86.F2.Prove.F11.openPisIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 80).Meets 0
      (Kraken.Labels.label! "ib_open_pis"))
    (nd : Nat) (hnd : 144 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.G4.P5.grtC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
      (Kraken.Labels.label! "ib_class_gen_rec_ty") := by
  have hVw : (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL :=
    ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_class_gen_pieces
  obtain ⟨_, h_al⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_alloc
  obtain ⟨_, h_na⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_nanon
  obtain ⟨_, h_gfp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  have hmv : (ConLecheX86.F2.Prove.F11.G4.P1.motVarC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 80).Meets 0
      (Kraken.Labels.label! "ib_gen_mot_var") :=
    ib_gen_mot_var_closed_c3M (ro := ro) M (V := V) 64
  exact ib_class_gen_rec_ty_c3_ofM (ro := ro) M (V := V) (nc := 80)
    (ib_tmaj_at_closedM (fun h => ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 h) M
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 80 hk h_al h_na h_gfp V.WL hVw hll)
    (ib_gen_major_c3vM (ro := ro) M hM V (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hVw hk 80 0
      (by lia) (by lia) (by simp only [ConLecheX86.Prove.F7.cStackSlack]; lia) hop)
    hmv nd (by lia) (by lia)

end C3b

end Host

end ConLecheX86.F2.Compose.Closed.G3M
