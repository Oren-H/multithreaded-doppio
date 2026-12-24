import ConLecheX86.F2.Compose.Supply.KnotC3Lvl
import ConLecheX86.F2.Prove.F5c.ILPGoMeets
import ConLecheX86.F2.Compose.FieldsF8
import ConLecheX86.F2.Prove.Lvl.Subst
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Prove.Store.MkLListMeets2
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkLamText
import ConLecheX86.F2.Prove.Store.MkLIMax2Text
import ConLecheX86.F2.Prove.Store.MkLMax2Text
import ConLecheX86.F2.Prove.Store.MkLSucc2Text
import ConLecheX86.F2.Prove.Store.MkProj2Text
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.Store.MkApp2Text
import ConLecheX86.F2.Prove.Store.GenMk2
import ConLecheX86.F2.Prove.Store.GenFix0Proof2Text

open Kraken.X64

section LvlTail

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.F2.Compose.Bridge (freshT dwT wTg genPartG wTg_keep dwT_keep mkVC_dw mkVC_fresh dw_internE)
open ConLecheX86.F2.Prove.F7 (cacheWords2)

namespace ConLecheX86.F2.Compose.Supply.KnotC3Lvl

variable [XHost]

theorem lvlSubstC_dw {T : Tables2} (G : ConLecheX86.F2.Compose.Bridge.B11.GenPart T) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version26.fn.lvl_subst k)
    (hs : ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC.Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hm : ConLecheX86.F2.Prove.Store.MkLMax.mkLMaxC.Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (hi : ConLecheX86.F2.Prove.Store.MkLIMax.mkLIMaxC.Meets 0 (Kraken.Labels.label! "st_mk_limax")) :
    (ConLecheX86.F2.Prove.F5c.lvlSubstC (dwT T)).Meets 0 (Kraken.Labels.label! "lvl_subst") :=
  ConLecheX86.F2.Prove.Lvl.Subst.lvl_subst_meets hk (dwT T)
    (mkVC_dw (fun _ _ _ _ hm' => dw_internL hm') (ConLecheX86.F2.Compose.Bridge.B11.mkLSuccVC_of_native G hs))
    (mkVC_dw (fun _ _ _ _ hm' => dw_internL hm') (ConLecheX86.F2.Compose.Bridge.B11.mkLMaxVC_of_native G hm))
    (mkVC_dw (fun _ _ _ _ hm' => dw_internL hm') (ConLecheX86.F2.Compose.Bridge.B11.mkLIMaxVC_of_native G hi))

/-- **`lvl_subst`'s native contract at `freshT (dwT T) st0`**: as `lvlSubstC_dw`, each maker lifted once more by
`mkVC_fresh` (a level node's one cache word is word 2, `fresh_internL`). -/
theorem lvlSubstC_fdw {T : Tables2} (G : ConLecheX86.F2.Compose.Bridge.B11.GenPart T) (st0 : Store) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version26.fn.lvl_subst k)
    (hs : ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC.Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hm : ConLecheX86.F2.Prove.Store.MkLMax.mkLMaxC.Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (hi : ConLecheX86.F2.Prove.Store.MkLIMax.mkLIMaxC.Meets 0 (Kraken.Labels.label! "st_mk_limax")) :
    (ConLecheX86.F2.Prove.F5c.lvlSubstC (freshT (dwT T) st0)).Meets 0 (Kraken.Labels.label! "lvl_subst") :=
  ConLecheX86.F2.Prove.Lvl.Subst.lvl_subst_meets hk (freshT (dwT T) st0)
    (mkVC_fresh st0 (fun _ _ _ _ hm' => fresh_internL hm')
      (mkVC_dw (fun _ _ _ _ hm' => dw_internL hm') (ConLecheX86.F2.Compose.Bridge.B11.mkLSuccVC_of_native G hs)))
    (mkVC_fresh st0 (fun _ _ _ _ hm' => fresh_internL hm')
      (mkVC_dw (fun _ _ _ _ hm' => dw_internL hm') (ConLecheX86.F2.Compose.Bridge.B11.mkLMaxVC_of_native G hm)))
    (mkVC_fresh st0 (fun _ _ _ _ hm' => fresh_internL hm')
      (mkVC_dw (fun _ _ _ _ hm' => dw_internL hm') (ConLecheX86.F2.Compose.Bridge.B11.mkLIMaxVC_of_native G hi)))

open ConLecheX86.Compose (HostOf)

theorem lvlSubstC_wTg_c3 [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] (i0 : StoreTImg) :
    (ConLecheX86.F2.Prove.F5c.lvlSubstC (wTg i0)).Meets 0 (Kraken.Labels.label! "lvl_subst") := by
  obtain ⟨_, p_su⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_lvl_subst
  obtain ⟨_, p_gf⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  obtain ⟨_, p_ls⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lsucc
  obtain ⟨_, p_lm⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lmax
  obtain ⟨_, p_li⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_limax
  have hgf0 := ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 p_gf
  exact ConLecheX86.F2.Prove.Lvl.Subst.lvl_subst_meets p_su (wTg i0)
    (ConLecheX86.F2.Compose.Bridge.B11.mkLSuccVC_of_native (genPartG i0)
      (ConLecheX86.F2.Prove.Store.MkLSucc.st_mk_lsucc_meets p_ls hgf0))
    (ConLecheX86.F2.Compose.Bridge.B11.mkLMaxVC_of_native (genPartG i0)
      (ConLecheX86.F2.Prove.Store.MkLMax.st_mk_lmax_meets p_lm hgf0))
    (ConLecheX86.F2.Compose.Bridge.B11.mkLIMaxVC_of_native (genPartG i0)
      (ConLecheX86.F2.Prove.Store.MkLIMax.st_mk_limax_meets p_li hgf0))

theorem ilpC_dw_c3 [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] (i0 : StoreTImg) :
    (ConLecheX86.F2.Prove.F5c.ilpC (dwT (wTg i0))).Meets 0 (Kraken.Labels.label! "inst_lparams") := by
  obtain ⟨_, p_ilp⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_inst_lparams
  obtain ⟨_, p_ap⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, p_la⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, p_pi⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, p_so⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_sort
  obtain ⟨_, p_co⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_const
  obtain ⟨_, p_fv⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_fvar
  obtain ⟨_, p_le⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, p_pr⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, p_ll⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_llist
  obtain ⟨_, p_wr⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  obtain ⟨_, p_gf⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  obtain ⟨_, p_su⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_lvl_subst
  obtain ⟨_, p_ls⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lsucc
  obtain ⟨_, p_lm⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lmax
  obtain ⟨_, p_li⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_limax
  have hgf0 := ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 p_gf
  exact ConLecheX86.F2.Prove.F5c.ILPGo.inst_lparams_meets p_ilp
    (callees_dw (genPartG i0) (wTg_keep i0)
      (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 p_ap)
      (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_swk_meets_f2 p_ap)
      (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_new_meets_f2 p_ap)
      (ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets p_la)
      (ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets p_pi)
      (ConLecheX86.F2.Prove.Store.GenMk.st_mk_sort_meets_f2 p_so hgf0)
      (ConLecheX86.F2.Prove.Store.GenMk.st_mk_const_meets_f2 p_co hgf0)
      (ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_meets_f2 p_fv hgf0)
      (ConLecheX86.F2.Prove.Store.MkLet.st_mk_let_meets_f2 p_le)
      (ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 p_pr)
      (ConLecheX86.F2.Prove.Store.MkLList.st_mk_llist_meets_f2 p_ll)
      (ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_fn p_wr)
      (lvlSubstC_dw (genPartG i0) p_su
        (ConLecheX86.F2.Prove.Store.MkLSucc.st_mk_lsucc_meets p_ls hgf0)
        (ConLecheX86.F2.Prove.Store.MkLMax.st_mk_lmax_meets p_lm hgf0)
        (ConLecheX86.F2.Prove.Store.MkLIMax.st_mk_limax_meets p_li hgf0)))

/-- **`lvl_subst`'s knot form at every whole view over a map, every need `32 ≤ nd`**, with no hypothesis
(`LvlSubstKM.lvlSubstK_of_nativeM` over `lvlSubstC_wTg_c3`). -/
theorem lvlSubstK_whole [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    {nd : Nat} (hnd : 32 ≤ nd) :
    (ConLecheX86.F2.Prove.F7.lvlSubstK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0
      (Kraken.Labels.label! "lvl_subst") :=
  LvlSubstKM.lvlSubstK_of_nativeM M L _ rfl hnd lvlSubstC_wTg_c3

/-- **`inst_lparams`'s knot form at every whole view over a map, every need `32 ≤ nd`**, with no hypothesis. -/
theorem instLPK_whole [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    {nd : Nat} (hnd : 32 ≤ nd) :
    (ConLecheX86.F2.Prove.F7.instLPK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0
      (Kraken.Labels.label! "inst_lparams") :=
  ConLecheX86.F2.Prove.F5c.Lift.IlpM.ilpKW_of_native_dw M L hnd ilpC_dw_c3

/-- **`lvl_subst` at every map and views, every need `32 ≤ nd`** (the `lvl_subst` conjunct of
`Knot.PlugIR.IotaFlat (wholeKView M V.WL) nd`). -/
theorem lvlSubstK_c3 [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb → ∀ V : ConLecheX86.F2.Compose.Views,
      ∀ nd : Nat, 32 ≤ nd →
        (ConLecheX86.F2.Prove.F7.lvlSubstK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) nd).Meets 0
          (Kraken.Labels.label! "lvl_subst") :=
  fun M _ _ V _ hnd => lvlSubstK_whole M V.WL hnd

/-- **`inst_lparams` at every map and views, every need `32 ≤ nd`** (the `inst_lparams` conjunct of
`Knot.PlugIR.IotaFlat (wholeKView M V.WL) nd`). -/
theorem instLPK_c3 [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb → ∀ V : ConLecheX86.F2.Compose.Views,
      ∀ nd : Nat, 32 ≤ nd →
        (ConLecheX86.F2.Prove.F7.instLPK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) nd).Meets 0
          (Kraken.Labels.label! "inst_lparams") :=
  fun M _ _ V _ hnd => instLPK_whole M V.WL hnd

end ConLecheX86.F2.Compose.Supply.KnotC3Lvl

end LvlTail
