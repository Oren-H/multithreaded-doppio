import ConLecheX86.F2.Compose.Bridge.RfvDoor
import ConLecheX86.F2.Compose.Bridge.RappDoor
import ConLecheX86.F2.Compose.Supply.ZeroWordsText
import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Closed.NestCrestK
import ConLecheX86.F2.Compose.Closed.NestKeepM
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Bridge.CrestM
import ConLecheX86.F2.Compose.Bridge.MakerKnotM
import ConLecheX86.F2.Compose.Bridge.RappKM
import ConLecheX86.F2.Compose.Bridge.RfvTopKM
import ConLecheX86.F2.Compose.Bridge.WalkFitM
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.F11.CrestKeepNestText
import ConLecheX86.F2.Prove.F11.CrestIpwOwnKeepText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Closed.NestCrestKM

open ConLecheX86.F2.Compose.Closed.NestCrestK (StmtRappCycleCallees StmtRfvClosedPlaced)

def StmtInst1TierM (ro : Program) : Prop :=
  ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro]
    {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {Lb : Nat} (_hM : M.Is Lb)
    {L2 : ConLecheX86.Model.Lim2} (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (_hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw)
    {n : Nat} (_hn : 32 ≤ n),
    (ConLecheX86.F2.Prove.F7.inst1K (ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw) n).Meets 0
      (Kraken.Labels.label! "inst1_m")

theorem ib_nest_canon_crest_keep_c3M {ro : Program}
    (h_inst1M : StmtInst1TierM ro) (h_rapp : StmtRappCycleCallees) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] {M : LMap} {Lb : Nat} (_hM : M.Is Lb)
      {L2 : ConLecheX86.Model.Lim2} (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
      (_hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw) (nd : Nat), 72 ≤ nd →
      (ConLecheX86.F2.Prove.F11.Nest.nccKC T nd).Meets 0
        (Kraken.Labels.label! "ib_nest_canon_crest") := by
  intro _ _ M Lb hM L2 Lw T hV nd h72
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_nest_crest
  obtain ⟨_, p_ipw⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_inst_pis_with
  obtain ⟨_, p_ra⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_replace_apps
  obtain ⟨_, p_app⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, p_lam⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, p_pi⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, p_let⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, p_proj⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, p_wrap⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  obtain ⟨_, p_sort⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_sort
  obtain ⟨_, p_fvar⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_fvar
  obtain ⟨_, p_fix⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  obtain ⟨_, p_lzero⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lzero
  have hlz : (ConLecheX86.F2.Prove.F11.Crest.mkLZeroK T.V 0).Meets 0 (Kraken.Labels.label! "st_mk_lzero") :=
    ConLecheX86.F2.Compose.Bridge.CrestM.crestMkLZeroK_of_mkLZeroCM M Lw T hV 0 (Nat.le_refl 0)
      (ConLecheX86.F2.Prove.F10.Mk0.st_mk_lzero_meets_full_f2 p_lzero p_fix)
  have hso : (ConLecheX86.F2.Prove.F11.Crest.mkSortK T.V 0).Meets 0 (Kraken.Labels.label! "st_mk_sort") :=
    ConLecheX86.F2.Compose.Bridge.CrestM.crestMkSortK_of_mkSortCM M Lw T hV
      (ConLecheX86.F2.Prove.Store.GenMk.st_mk_sort_meets_d10 p_sort p_fix) 0
  have hfv : (ConLecheX86.F2.Prove.F7.mkFVarK T.V 0).Meets 0 (Kraken.Labels.label! "st_mk_fvar") := by
    rw [hV]
    exact ConLecheX86.F2.Compose.Bridge.MakerKnotM.mkFVarK_of_mkFVarCM M Lw
      (ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_meets_d10 p_fvar p_fix) 0
  have hi1 : (ConLecheX86.F2.Prove.F7.inst1K T.V 32).Meets 0 (Kraken.Labels.label! "inst1_m") := by
    rw [hV]
    exact h_inst1M hM Lw T hV (Nat.le_refl 32)
  have hip : (ConLecheX86.F2.Prove.F11.Crest.ipwOKC T 32).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with") :=
    ConLecheX86.F2.Prove.F11.Crest.ib_inst_pis_with_meets_own_keep T 32 p_ipw hi1
  have hra : (ConLecheX86.F2.Prove.F11.ReplaceK.replaceAppsK T 96).Meets 0 (Kraken.Labels.label! "ib_replace_apps") :=
    ConLecheX86.F2.Compose.Bridge.RappTwoWays.replaceAppsK_of_door M Lw T hV (dm := 0) (Nat.le_refl 96)
      (by unfold ConLecheX86.Prove.F7.cStackSlack; lia)
      (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M Lw)
      (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M Lw)
      (fun vi0 st0 dd => ConLecheX86.F2.Compose.Bridge.RappTwoWays.rappDoor_of p_ra
        (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV vi0 st0) 0
        (h_rapp p_app p_lam p_pi p_let p_proj p_sort p_fvar p_lzero p_wrap p_fix vi0 st0 (by decide)) dd)
  exact ConLecheX86.F2.Prove.F11.Crest.ib_nest_canon_crest_meets_keep T nd hk hlz hso hfv hip hra
    ⟨h72, by unfold ConLecheX86.Prove.F7.cStackSlack; lia, by unfold ConLecheX86.Prove.F7.cStackSlack; lia,
      by unfold ConLecheX86.Prove.F7.cStackSlack; lia⟩

theorem ib_nest_crest_keep_c3M {ro : Program}
    (h_inst1M : StmtInst1TierM ro) (h_rapp : StmtRappCycleCallees) (h_rfv : StmtRfvClosedPlaced) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] {M : LMap} {Lb : Nat} (_hM : M.Is Lb)
      {L2 : ConLecheX86.Model.Lim2} (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
      (_hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw) (nd : Nat), 96 ≤ nd →
      (ConLecheX86.F2.Prove.F11.Nest.ncrKC T nd).Meets 0
        (Kraken.Labels.label! "ib_nest_crest") := by
  intro _ _ M Lb hM L2 Lw T hV nd h96
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_nest_crest
  obtain ⟨_, p_rf⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_replace_fvars
  obtain ⟨_, p_app⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, p_lam⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, p_pi⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, p_let⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, p_proj⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, p_sort⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_sort
  obtain ⟨_, p_const⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_const
  obtain ⟨_, p_fvar⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_fvar
  obtain ⟨_, p_lzero⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lzero
  obtain ⟨_, p_gf⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  obtain ⟨_, p_appn⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_mk_app_n
  obtain ⟨_, p_wrap⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  have h64 : 0 + 32 < 2 ^ 64 := by decide
  have h32 : 0 + 32 < 2 ^ 32 := by decide
  have hsF : 80 + (0 + 32) ≤ ConLecheX86.Prove.F7.cStackSlack := by
    unfold ConLecheX86.Prove.F7.cStackSlack; lia
  have hcc : (ConLecheX86.F2.Prove.F11.Nest.nccKC T 72).Meets 0 (Kraken.Labels.label! "ib_nest_canon_crest") :=
    ib_nest_canon_crest_keep_c3M (ro := ro) h_inst1M h_rapp hM Lw T hV 72 (Nat.le_refl 72)
  have hrf : (ConLecheX86.F2.Prove.F11.ReplaceK.replaceFVarsK T 80).Meets 0
      (Kraken.Labels.label! "ib_replace_fvars") :=
    ConLecheX86.F2.Compose.Bridge.RfvTwo.replaceFVarsK_of_door M Lw T hV (dm := 0 + 32) (Nat.le_refl 80) hsF
      (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M Lw)
      (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M Lw)
      (fun vi0 st0 dd => h_rfv p_rf p_app p_lam p_pi p_let p_proj p_sort p_const p_fvar p_lzero p_gf p_appn p_wrap
        vi0 st0 0 h64 h32 dd)
  exact ConLecheX86.F2.Prove.F11.Crest.ib_nest_crest_meets_keep T nd hk hcc hrf ⟨by lia, by lia⟩

theorem hcr_c3M {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro]
    (h_inst1M : StmtInst1TierM ro) (h_rapp : StmtRappCycleCallees) (h_rfv : StmtRfvClosedPlaced)
    (M : LMap) {Lb : Nat} (hM : M.Is Lb) (V : ConLecheX86.F2.Compose.Views) :
    (ConLecheX86.F2.Prove.F11.Nest.ncrKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 1024).Meets 0
      (Kraken.Labels.label! "ib_nest_crest") :=
  ib_nest_crest_keep_c3M (ro := ro) h_inst1M h_rapp h_rfv hM V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) rfl
    1024 (by lia)

end ConLecheX86.F2.Compose.Closed.NestCrestKM
