import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Closed.NckC3M
import ConLecheX86.F2.Compose.Bridge.KnotTieM
import ConLecheX86.F2.Compose.Closed.NckC3MPaid.Easy
import ConLecheX86.F2.Compose.Closed.NckC3MPaid.Fkc
import ConLecheX86.F2.Compose.Closed.NckC3MPaid.Cycle
import ConLecheX86.F2.Compose.Closed.NckC3MPaid.Walk
import ConLecheX86.F2.Compose.Closed.NckC3MPaid.Container
import ConLecheX86.F2.Compose.Closed.NckC3MPaid.Keep
import ConLecheX86.F2.Compose.Closed.FieldSortsC3MPaid
import ConLecheX86.F2.Compose.Closed.GcC3MPaid
import ConLecheX86.F2.Compose.Closed.C3ClosedDis
import ConLecheX86.F2.Compose.Closed.NestCrestKMPaid
import ConLecheX86.F2.Compose.Closed.Inst1TierMClosed
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

set_option autoImplicit false

open Kraken.X64.Parser
open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.Model (Lim2)

namespace ConLecheX86.F2.Compose.Closed.NckC3MPaid

theorem fkc_c3M_tier_paid :
    ∀ (M : LMap) {Lb : Nat} (_hM : M.Is Lb) {ro : Program} [XHost]
      [HostOf ConLecheX86.Text.Version26.code ro] (V : Views)
      (_EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V)
      (_hwh : (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "whnf"))
      (_hin : (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "infer"))
      (_hdq : (ConLecheX86.F2.Prove.F7.defeqC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "defeq")),
      ∀ nd : Nat, 208 ≤ nd →
        (ConLecheX86.F2.Prove.F11.Leaf.fkcC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_family_key_checks") :=
  @fkc_c3M_tier C3ClosedDis.part108Callees_closed

theorem fieldSortsG_c3M_paid :
    ∀ [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version26.code ro] (M : LMap) (_V : Views)
      {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
      (_hTV : T.V = ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) (c nd : Nat) (_hnd : 80 + c ≤ nd) (_h48 : 48 ≤ c)
      (_hin : (ConLecheX86.F2.Prove.F7.inferC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "infer"))
      (_hes : (ConLecheX86.F2.Prove.F11.ensureSortKC T c).Meets 0 (Kraken.Labels.label! "ensure_sort")),
      (ConLecheX86.F2.Prove.F11.Leaf.fieldSortsG T nd).Meets 0 (Kraken.Labels.label! "ib_field_sorts") :=
  @FieldSortsC3MPaid.fieldSortsG_c3M

theorem hcr_c3M_paid :
    ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version26.code ro] (M : LMap) {Lb : Nat} (_hM : M.Is Lb)
      (V : Views),
      (ConLecheX86.F2.Prove.F11.Nest.ncrKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 1024).Meets 0
        (Kraken.Labels.label! "ib_nest_crest") :=
  @NestCrestKMPaid.hcr_c3M @Inst1TierMClosed.stmtInst1TierM_closed

theorem group_ctors_c3M_paid :
    ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version26.code ro] (M : LMap) (V : Views)
      (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) {nd : Nat}
      (_hnd : 160 ≤ nd)
      (_hnc : (ConLecheX86.F2.Prove.F11.Nest.nestContainerC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) EL 80).Meets 0
        (Kraken.Labels.label! "ib_nest_container"))
      (_hal : ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")),
      (ConLecheX86.F2.Prove.F11.Nest.groupCtorsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) EL nd).Meets 0
        (Kraken.Labels.label! "ib_nest_group_ctors") :=
  @GcC3MPaid.group_ctors_c3M

/-- **The nest cycle's seven at the map tier, every producer paid** (all seven conjuncts). -/
theorem nest_all_paid
    (M : LMap) {Lb : Nat} (hM : M.Is Lb) (V : Views) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata],
      (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "whnf") →
      (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "infer") →
      (ConLecheX86.F2.Prove.F7.defeqC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "defeq") →
      (ConLecheX86.F2.Prove.F11.Nest.npC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 4096).Meets 0 (Kraken.Labels.label! "ib_nest_pos") ∧
        (ConLecheX86.F2.Prove.F11.Nest.nfdC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 4096).Meets 0 (Kraken.Labels.label! "ib_nest_fields") ∧
        (ConLecheX86.F2.Prove.F11.Nest.ncsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) (ConLecheX86.F2.Prove.F9.UcM.envLinkWholeM M V.WL) 4096).Meets 0
          (Kraken.Labels.label! "ib_nest_ctors") ∧
        (ConLecheX86.F2.Prove.F11.Nest.nfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 4096).Meets 0 (Kraken.Labels.label! "ib_nest_frame") ∧
        (ConLecheX86.F2.Prove.F11.Nest.ncnC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 4096).Meets 0 (Kraken.Labels.label! "ib_nest_cont_new") ∧
        (ConLecheX86.F2.Prove.F11.Nest.nckC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 256).Meets 0 (Kraken.Labels.label! "ib_nest_cont_key") ∧
        (ConLecheX86.F2.Prove.F11.Nest.ncC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 4096).Meets 0 (Kraken.Labels.label! "ib_nest_cont") := by
  intro _ _ hwh hin hdq
  have hV : (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL :=
    ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL
  let EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V :=
    ConLecheX86.F2.Prove.F9.UcM.envLinkWholeM M V.WL
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Nest1_ib_nest_pos
  have hal : ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") :=
    ConLecheX86.F2.Compose.Closed.PartCallees.ib_alloc_closed_c3 (ro := ConLecheX86.Text.Version26.rodata)
  have hes : (ConLecheX86.F2.Prove.F11.ensureSortKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 1024).Meets 0
      (Kraken.Labels.label! "ensure_sort") :=
    ConLecheX86.F2.Compose.Closed.ESortHesM.hes_nest_cycle_c3M (ro := ConLecheX86.Text.Version26.rodata) M V hwh
  have hit : ∀ mode, (ConLecheX86.F2.Prove.F11.Nest.instTypeKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) mode
      1024).Meets 0 (Kraken.Labels.label! "ib_nest_inst_type") :=
    hit_c3M hM V EL
      (famTele_c3M_closed (ro := ConLecheX86.Text.Version26.rodata) hM V.WL
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV EL 944 (by decide) hwh)
  have hctC : (ConLecheX86.F2.Prove.F11.Nest.nestContainerC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) EL
      80).Meets 0 (Kraken.Labels.label! "ib_nest_container") :=
    nestContainerC_tierOfM (ro := ConLecheX86.Text.Version26.rodata) M V EL
  have hnn : ConLecheX86.Prove.F11.G0.nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup") := by
    obtain ⟨_, hknn⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_name_nodup
    obtain ⟨_, hklh⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_Lps_lps_has
    exact ConLecheX86.F2.Prove.F11.G0.NameNodup.ib_name_nodup_meets hknn
      (ConLecheX86.F2.Prove.F9.LpsHas.lps_has_meets_f2 hklh)
  have hfm : (ConLecheX86.F2.Prove.F11.Nest.frameMatesKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 48).Meets 0
      (Kraken.Labels.label! "ib_nest_frame_mates") := by
    obtain ⟨_, hkg⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_F11Nest2_ib_nest_group
    obtain ⟨_, hkef⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_G6a1_env_find
    obtain ⟨_, hkal⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_alloc
    exact ConLecheX86.F2.Prove.F11.Nest.FrameMatesAtF2.ib_nest_frame_mates_meets_K hkg
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) rfl
      (ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets hkef)
      (ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 hkal)
  have hnf : (ConLecheX86.F2.Prove.F11.NestSt.CtorNf.ctorNfKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
      1024).Meets 0 (Kraken.Labels.label! "ib_nest_ctor_nf") := by
    obtain ⟨_, hks⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_F11Nest1_ib_nest_state
    obtain ⟨_, p_rf⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_F11Walk2_ib_replace_fvars
    obtain ⟨_, p_app⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_app
    obtain ⟨_, p_lam⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_lam
    obtain ⟨_, p_pi⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_pi
    obtain ⟨_, p_let⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_let
    obtain ⟨_, p_proj⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_proj
    obtain ⟨_, p_sort⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_sort
    obtain ⟨_, p_const⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_const
    obtain ⟨_, p_fvar⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_fvar
    obtain ⟨_, p_lzero⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lzero
    obtain ⟨_, p_gf⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_gen_fix
    obtain ⟨_, p_appn⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_mk_app_n
    obtain ⟨_, p_wrap⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
    have h64 : 0 + 32 < 2 ^ 64 := by decide
    have h32 : 0 + 32 < 2 ^ 32 := by decide
    have hsF : 80 + (0 + 32) ≤ ConLecheX86.Prove.F7.cStackSlack := by
      unfold ConLecheX86.Prove.F7.cStackSlack; omega
    have hrf : (ConLecheX86.F2.Prove.F11.ReplaceK.replaceFVarsK (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
        32).Meets 0 (Kraken.Labels.label! "ib_replace_fvars") :=
      ConLecheX86.F2.Compose.Bridge.RfvTopKM.replaceFVarsK_of_rfvTopCM M V.WL
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV (dm := 0 + 32) (by omega) hsF
        (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M V.WL)
        (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M V.WL)
        (fun vi0 st0 dd => ib_replace_fvars_closed_placed
          p_rf p_app p_lam p_pi p_let p_proj p_sort p_const p_fvar p_lzero p_gf p_appn p_wrap
          vi0 st0 0 h64 h32 dd)
    exact ib_nest_ctor_nf_meets_keep hks
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) (ndr := 32) (by omega) hal
      (ConLecheX86.F2.Compose.Bridge.RfvCtorNf.rfvK_of_replaceFVarsK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hrf)
  have hop : (ConLecheX86.F2.Prove.F11.openPisEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 80).Meets 0
      (Kraken.Labels.label! "ib_open_pis") :=
    openPisEC_c3M (ro := ConLecheX86.Text.Version26.rodata) M V.WL
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV (Nat.le_refl 80)
  have hfsG : (ConLecheX86.F2.Prove.F11.Leaf.fieldSortsG (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 1104).Meets 0
      (Kraken.Labels.label! "ib_field_sorts") :=
    fieldSortsG_c3M_paid (ro := ConLecheX86.Text.Version26.rodata) M V V.WL
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) rfl 1024 1104 (by decide) (by decide) hin hes
  have hnoX : (ConLecheX86.F2.Prove.F11.NestN.nestOccKR (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 1024).Meets 0
      (Kraken.Labels.label! "ib_nest_occ") ∧
      (ConLecheX86.F2.Prove.F11.NestN.nestOccKR (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 256).Meets 0
      (Kraken.Labels.label! "ib_nest_occ") := by
    obtain ⟨_, hko⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_F11Walk1_ib_nest_occ
    exact ⟨nest_occ_closed_wholeM (ro := ConLecheX86.Text.Version26.rodata)
        ConLecheX86.F2.Compose.Placed3.inf3t_Lps_lps_has ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
        M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV hko (by omega),
      nest_occ_closed_wholeM (ro := ConLecheX86.Text.Version26.rodata)
        ConLecheX86.F2.Compose.Placed3.inf3t_Lps_lps_has ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
        M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV hko (by omega)⟩
  have h7 := nest_cycle_c3M M V (ConLecheX86.F2.Compose.TierM.tierOfMR M V) rfl
    (hk := hk) (EL := EL) (nd := 4096) (nF := 4096) (nN := 4096) (nK := 256) (cP := 1024) (cD := 1024)
    (cS := 1024) (ndW := 0) (ndM := 48) (ndG := 2048)
    (hnd := by first | omega | (simp only [ConLecheX86.Prove.F7.cStackSlack]; omega)) (hcP := by omega)
    (hcP' := by first | omega | (simp only [ConLecheX86.Prove.F7.cStackSlack]; omega))
    (hcD := by first | omega | (simp only [ConLecheX86.Prove.F7.cStackSlack]; omega))
    (hcS := by first | omega | (simp only [ConLecheX86.Prove.F7.cStackSlack]; omega)) (hnK := by omega)
    (hnN := by first | omega | (simp only [ConLecheX86.Prove.F7.cStackSlack]; omega))
    (hwh := hwh)
    (hnoP := hnoX.1)
    (hfvP := mkFVarIK_c3M (ro := ConLecheX86.Text.Version26.rodata) (V := V) M 1024)
    (hi1P := inst1IK_m_tierOfM M hM (ro := ConLecheX86.Text.Version26.rodata) V)
    (habP := abs1IK_tierOfM M (ro := ConLecheX86.Text.Version26.rodata) V)
    (hpiP := mkPiK_c3M (ro := ConLecheX86.Text.Version26.rodata) (V := V) M 1024)
    (hslP := spine_len_nest_c3M (ro := ConLecheX86.Text.Version26.rodata) M V 1024)
    (hsfP := ConLecheX86.F2.Compose.Closed.NestC3PlacedM.hsf_cM (ro := ConLecheX86.Text.Version26.rodata) M V)
    (hfvD := mkFVarIK_c3M (ro := ConLecheX86.Text.Version26.rodata) (V := V) M 1024)
    (hin1D := inst1IK_m_tierOfM M hM (ro := ConLecheX86.Text.Version26.rodata) V)
    (hnn := hnn)
    (hil := instLPXK_c3M (ro := ConLecheX86.Text.Version26.rodata)
      M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV EL (by decide))
    (hcr := hcr_c3M_paid (ro := ConLecheX86.Text.Version26.rodata) M hM V)
    (hin := hin) (hes := hes)
    (hwf := ConLecheX86.F2.Compose.Closed.NestShareHwfM.walkFuelK_tierOfM
      (ro := ConLecheX86.Text.Version26.rodata) M V)
    (hal := hal)
    (hct := nest_hct_c3M (ro := ConLecheX86.Text.Version26.rodata) M V)
    (hsu := ConLecheX86.F2.Compose.Closed.NestC3PlacedM.hsu_cM H259 (ro := ConLecheX86.Text.Version26.rodata) M V)
    (hsl := ConLecheX86.F2.Compose.Closed.NestC3PlacedM.hsl_cM (ro := ConLecheX86.Text.Version26.rodata))
    (hsf := ConLecheX86.F2.Compose.Closed.NestC3PlacedM.hsf_cM (ro := ConLecheX86.Text.Version26.rodata) M V)
    (hno := g4t_hno_c3M (ro := ConLecheX86.Text.Version26.rodata)
      M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV 1024 (by decide))
    (hnf := hnf)
    (hki := ConLecheX86.F2.Compose.Closed.NestC3PlacedM.hki_cM (ro := ConLecheX86.Text.Version26.rodata))
    (hdc := nest_dsClosedK_c3M (ro := ConLecheX86.Text.Version26.rodata) M V)
    (hws := nest_hws_c3M (ro := ConLecheX86.Text.Version26.rodata) M V)
    (hfm := hfm)
    (hgg := nest_hgg_c3M (ro := ConLecheX86.Text.Version26.rodata) M V 2048 1024 (by omega) hit)
    (hag := ConLecheX86.F2.Compose.Closed.NestC3PlacedM.hag_cM H259 (ro := ConLecheX86.Text.Version26.rodata) M V)
    (hndM := by first | omega | (simp only [ConLecheX86.Prove.F7.cStackSlack]; omega))
    (hndG := by first | omega | (simp only [ConLecheX86.Prove.F7.cStackSlack]; omega))
    (hnF := by first | omega | (simp only [ConLecheX86.Prove.F7.cStackSlack]; omega))
    (hc240 := by first | omega | (simp only [ConLecheX86.Prove.F7.cStackSlack]; omega))
    (hfkc := fkc_c3M_tier_paid M hM (ro := ConLecheX86.Text.Version26.rodata) V EL hwh hin hdq 4096 (by decide))
    (hpb := ConLecheX86.F2.Compose.Closed.NestC3PlacedM.hpb_cM (ro := ConLecheX86.Text.Version26.rodata) M V)
    (hgc := group_ctors_c3M_paid (ro := ConLecheX86.Text.Version26.rodata) M V EL (by decide) hctC hal)
    (hfvF := mkFVarIK_c3M (ro := ConLecheX86.Text.Version26.rodata) (V := V) M 4096)
    (hfs := ConLecheX86.F2.Compose.Closed.NestFsC3M.frame_sorts_c3M_tierOf
      (ro := ConLecheX86.Text.Version26.rodata) M V 4096 (by decide) hop hfsG)
    (ndc := 80) (ndo := 256) (ndh := 256) (ndf := 256) (nda := 256) (ndi := 1024) (hnC := by omega)
    (hq := quotSlot_tierOfM M V)
    (hctC := hctC)
    (hnoC := hnoX.2)
    (hhlC := hhlC_c3M (ro := ConLecheX86.Text.Version26.rodata)
      M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV 256)
    (hfrC := ConLecheX86.F2.Compose.Bridge.FvarRangeKM.fvarRangeK_wholeM M V.WL
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV (by decide)
      (@ConLecheX86.F2.Compose.Closed.G0C3.ib_fvar_range_closed_c3 ConLecheX86.Text.Version26.rodata _ _
        ConLecheX86.Model.RState (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I))
    (hit := hit)
    (K := ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL)
    (L := ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptLbvM M V.WL)
  exact h7

theorem nest_seven_c3M_paid
    (M : LMap) {Lb : Nat} (hM : M.Is Lb) (V : Views) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata],
      (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "whnf") →
      (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "infer") →
      (ConLecheX86.F2.Prove.F7.defeqC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "defeq") →
      (ConLecheX86.F2.Prove.F11.Nest.nckC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 256).Meets 0
        (Kraken.Labels.label! "ib_nest_cont_key") := by
  intro _ _ hwh hin hdq
  exact (nest_all_paid  M hM V hwh hin hdq).2.2.2.2.2.1

theorem seedsKC_c16M_closed
    :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (_hM : M.Is Lb)
      (V : ConLecheX86.F2.Compose.Views) [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
      (_F : ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL),
      (ConLecheX86.F2.Prove.F11.Nest.seedsKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
        (Kraken.Labels.label! "ib_nest_seeds") := by
  intro M Lb hM V _ _ F
  exact ConLecheX86.F2.Compose.Closed.NckC3M.seedsKC_c3M seeds_c3M
    (by
      intro M Lb hM V _ _ hwh hin hdq
      exact nest_seven_c3M_paid  M hM V hwh hin hdq)
    @hit_c3M @famTele_c3M_closed M hM V
    (ConLecheX86.F2.Compose.KnotM.whnfMeetsM M V.WL F ConLecheX86.Model.knotFuel)
    (ConLecheX86.F2.Compose.KnotM.inferMeetsM M V.WL F ConLecheX86.Model.knotFuel)
    (ConLecheX86.F2.Compose.KnotM.defeqMeetsM M V.WL F ConLecheX86.Model.knotFuel)

end ConLecheX86.F2.Compose.Closed.NckC3MPaid
