import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Closed.NckC3M
import ConLecheX86.F2.Compose.Closed.NckC3MPaid.Ilp
import ConLecheX86.F2.Compose.Closed.NestKeepM
import ConLecheX86.F2.Compose.Closed.PartC3
import ConLecheX86.F2.Compose.Closed.C3ClosedDis
import ConLecheX86.F2.Compose.Closed.Part293
import ConLecheX86.F2.Compose.Closed.FieldSortsC3M
import ConLecheX86.F2.Compose.Bridge.Inst1MKnotM
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Compose.Bridge.NestOccKM
import ConLecheX86.F2.Compose.BridgeF4
import ConLecheX86.F2.Compose.Supply.StepWalk
import ConLecheX86.F2.Compose.Placed3.Tied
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

theorem instLPXK_c3M :
    ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (M : LMap) {L2 : Lim2}
      (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw →
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {nd : Nat}, 32 ≤ nd →
      (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L nd).Meets 0 (Kraken.Labels.label! "inst_lparams") := by
  intro ro _ _ M L2 Lw T hTV L nd hnd
  exact instLPXK_of_native_dw M Lw T hTV L hnd
    (ConLecheX86.F2.Compose.Closed.PartC3.inst_lparams_c3
      ConLecheX86.F2.Compose.Closed.C3ClosedDis.part108Callees_closed (ro := ro))

theorem keep_inst1K_c3M {ro : Program} : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro]
    {M : LMap} {Lb : Nat} (_hM : M.Is Lb) {L2 : Lim2} (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2)
    {n : Nat} (_hn : 32 ≤ n),
    (ConLecheX86.F2.Prove.F7.inst1K (ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw) n).Meets 0
      (Kraken.Labels.label! "inst1_m") := by
  intro _ _ M Lb hM L2 Lw n hn16
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_inst_rev_m
  obtain ⟨_, hka⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_app
  obtain ⟨_, hkl⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_lam
  obtain ⟨_, hkp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_pi
  obtain ⟨_, hkb⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_bvar
  obtain ⟨_, hke⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_let
  obtain ⟨_, hkj⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_proj
  obtain ⟨_, hkw⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
  exact ConLecheX86.F2.Compose.Bridge.L18M.inst1K_of_native_plainM hM Lw
    (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M Lw)
    (dm := 16) hn16 (by simp only [ConLecheX86.Prove.F7.cStackSlack]; lia)
    (fun st0 vi0 g dd =>
      ConLecheX86.F2.Compose.Supply.StepWalk.inst1M_wk hk hka hkl hkp hkb hke hkj hkw vi0 st0 g dd)

theorem keep_instType_c3M {ro : Program} :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro]
    {M : LMap} {Lb : Nat} (_hM : M.Is Lb) (V : Views) (T : ConLecheX86.F2.Prove.F11.TierI)
    (_hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)
    (mode : ConLeche.CheckMode) {nd dF : Nat} (_hnd : 176 ≤ nd) (_hdF : dF + 80 ≤ nd)
    (_hft : (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK T mode L dF).Meets 0
      (Kraken.Labels.label! "ib_family_telescope")),
    (ConLecheX86.F2.Prove.F11.Nest.instTypeKC T mode nd).Meets 0
      (Kraken.Labels.label! "ib_nest_inst_type") := by
  intro _ _ M Lb hM V T hV L mode nd dF hnd hdF hft
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  letI : ConLecheX86.Model.Ind.IndCtx ConLecheX86.Model.RState := T.I
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11Nest2_ib_nest_inst_type
  obtain ⟨_, h_ef⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_G6a1_env_find
  obtain ⟨_, h_sp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_strip_pis
  obtain ⟨_, h_pb⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_pi_binders
  obtain ⟨_, h_ip⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11Crest1_ib_inst_pis_with
  obtain ⟨_, h_no⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11Walk1_ib_nest_occ
  have hty : ConLecheX86.F2.Prove.F11.Nest.TierTypes T :=
    ConLecheX86.F2.Prove.F11.Nest.tierTypes_of
      (W := ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) (by rw [hV]; rfl)
  have hi1 : (ConLecheX86.F2.Prove.F7.inst1K T.V 32).Meets 0 (Kraken.Labels.label! "inst1_m") := by
    rw [hV]; exact keep_inst1K_c3M (ro := ro) hM V.WL (Nat.le_refl 32)
  have hle : (ConLecheX86.F2.Prove.F11.lvlEquivK T 48).Meets 0 (Kraken.Labels.label! "lvl_equiv") :=
    ConLecheX86.F2.Compose.Bridge.lvlEquivK_of_equivK T (Nat.le_refl 48)
      (ConLecheX86.F2.Compose.Closed.FieldSortsC3M.equivK_c3M (ro := ro) M V V.WL T hV)
  exact ConLecheX86.F2.Prove.F11.Nest.InstType.Keep.ib_nest_inst_type_meetsK
    (ConLecheX86.F2.Prove.F11.Nest.Code.IbNestInstType.code_eq_text ▸ hk) T mode L nd dF 32 32 96 48
    (by lia) hty
    (ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets h_ef)
    hft
    (ConLecheX86.F2.Prove.F11.G0.Strip.ib_strip_pis_body_meets ConLecheX86.Model.RState h_sp)
    (instLPXK_c3M (ro := ro) M V.WL T hV L (Nat.le_refl 32))
    (ConLecheX86.F2.Prove.F11.InstPis.ib_inst_pis_with_meets_env T 32 h_ip hi1)
    (ConLecheX86.F2.Prove.F11.G0.PiBinders.ib_pi_binders_meets (σ := ConLecheX86.Model.RState) h_pb)
    (ConLecheX86.F2.Compose.Bridge.NestOccKM.nestOccROK_of_nestOccKM_fit M V.WL T hV (Nat.le_refl 96)
      (ConLecheX86.F2.Compose.Closed.Part293.ib_nest_occ_closed (ro := ro)
        ConLecheX86.F2.Compose.Placed3.inf3t_Lps_lps_has
        ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap h_no))
    hle

/-- **Binder `hit_c3M`**: `ib_nest_inst_type` at `TierM.tierOfM M V`, every mode, room 1024. No hypothesis. -/
theorem hit_c3M :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] {M : LMap} {Lb : Nat}
      (_hM : M.Is Lb) (V : Views)
      (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V)
      (_hft : ∀ mode : ConLeche.CheckMode,
        (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) mode L 944).Meets 0
          (Kraken.Labels.label! "ib_family_telescope")),
      ∀ mode : ConLeche.CheckMode,
        (ConLecheX86.F2.Prove.F11.Nest.instTypeKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) mode 1024).Meets 0
          (Kraken.Labels.label! "ib_nest_inst_type") := by
  intro _ _ M Lb hM V L hft mode
  exact keep_instType_c3M (ro := ConLecheX86.Text.Version37.rodata) hM V (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
    (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL) L mode (by lia) (by lia) (hft mode)

end ConLecheX86.F2.Compose.Closed.NckC3MPaid
