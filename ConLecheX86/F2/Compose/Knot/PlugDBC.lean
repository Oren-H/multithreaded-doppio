import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version29
import ConLecheX86.F2.Compose.Knot.PlugDB
import ConLecheX86.F2.Compose.Closed.HdbodyC3MDis
import ConLecheX86.F2.Compose.Closed.Pw
import ConLecheX86.F2.Compose.Bridge.LvlM
import ConLecheX86.F2.Compose.Bridge.LvlSubstKM
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.F2.Compose.Bridge.B11Lvl
import ConLecheX86.F2.Compose.Bridge.B11Zero
import ConLecheX86.F2.Prove.View.Laws.LKeep
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.Store.MkLSucc2
import ConLecheX86.F2.Prove.Store.MkLMax2
import ConLecheX86.F2.Prove.Store.MkLIMax2
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.Kept.LeqvGet
import ConLecheX86.F2.Prove.Kept.LeqvPut
import ConLecheX86.F2.Prove.Lvl.Subst
import ConLecheX86.F2.Prove.Lvl.SubstM
import ConLecheX86.F2.Prove.Lvl.LeqAll
import ConLecheX86.F2.Prove.Lvl.SimpFn
import ConLecheX86.F2.Prove.Lvl.EquivTop
import ConLecheX86.F2.Prove.Lvl.ZeronessMeets
import ConLecheX86.F2.Prove.Env.EnvFindTable
import ConLecheX86.F2.Prove.F7.PropPwLsub
import ConLecheX86.F2.Prove.F7.Pw164Base
import ConLecheX86.F2.Prove.F7.Pw164Regions
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Labels7
import ConLecheX86.F2.Compose.Bridge.PwmInM
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Prove.Env.EnvFindTableText
import ConLecheX86.F2.Prove.Lvl.SubstMText
import ConLecheX86.F2.Prove.Lvl.ZeronessMeetsText
import ConLecheX86.F2.Prove.F10.Mk0Text

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Knot.PlugDBC

/-- **`hW`**: the map's knot view holds `Nat`'s name slot. -/
theorem natNameSlotAt [XHost] :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb → ∀ V : ConLecheX86.F2.Compose.Views,
      ConLecheX86.F2.Prove.F7.DefeqC.NatNameSlot (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) :=
  fun M _ _ V => ConLecheX86.F2.Compose.Closed.HdbodyC3MDis.natNameSlot_KV M V.WL

theorem lvlEquivNative [XHost] [HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
    (vi0 : ConLecheX86.Prove.Store.StoreTImg) :
    (ConLecheX86.F2.Prove.Lvl.EquivN.equivNC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT (ConLecheX86.F2.Compose.Bridge.wTg vi0))).Meets 0
      (Kraken.Labels.label! "lvl_equiv") := by
  obtain ⟨_, p_eqv⟩ := HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) ConLecheX86.F2.Compose.Placed3.inf3_lvl_equiv
  obtain ⟨_, p_simp⟩ := HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_lvl_simplify
  obtain ⟨_, p_leq⟩ := HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) ConLecheX86.F2.Compose.Placed3.inf3_lvl_leq
  obtain ⟨_, p_su⟩ := HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) ConLecheX86.F2.Compose.Placed3.inf3_lvl_subst_m
  obtain ⟨_, p_ls⟩ := HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lsucc
  obtain ⟨_, p_lm⟩ := HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lmax
  obtain ⟨_, p_li⟩ := HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_limax
  obtain ⟨_, p_lz⟩ := HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lzero
  obtain ⟨_, p_get⟩ := HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) ConLecheX86.F2.Compose.Placed3.inf3_leqv_get
  obtain ⟨_, p_put⟩ := HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) ConLecheX86.F2.Compose.Placed3.inf3_leqv_put
  obtain ⟨_, p_gf⟩ := HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  have hgf := ConLecheX86.F2.Prove.Store.GenFix.st_gen_fix_meets_f2 p_gf
  have hgf0 := ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 p_gf
  have nsucc := ConLecheX86.F2.Prove.Store.MkLSucc.st_mk_lsucc_meets p_ls hgf0
  have nmax := ConLecheX86.F2.Prove.Store.MkLMax.st_mk_lmax_meets p_lm hgf0
  have nimax := ConLecheX86.F2.Prove.Store.MkLIMax.st_mk_limax_meets p_li hgf0
  have G := ConLecheX86.F2.Compose.Bridge.genPartG vi0
  have hsucc := ConLecheX86.F2.Compose.Bridge.B11.mkLSuccVC_of_native G nsucc (d := 0)
  have hmax := ConLecheX86.F2.Compose.Bridge.B11.mkLMaxVC_of_native G nmax (d := 0)
  have himax := ConLecheX86.F2.Compose.Bridge.B11.mkLIMaxVC_of_native G nimax (d := 0)
  have hzero := ConLecheX86.F2.Compose.Bridge.B11.mkLZeroVC2_of_native G
    (ConLecheX86.F2.Prove.F10.Mk0.st_mk_lzero_meets p_lz hgf0) (d := 0)
  have hkeep : ConLecheX86.F2.Prove.Lvl.LvlC.LKeep (ConLecheX86.F2.Compose.Bridge.wTg vi0) :=
    fun hwf hl h => ⟨ConLecheX86.F2.Prove.View.lkeep_storeT hwf hl h.1, h.2⟩
  have hsimp := ConLecheX86.F2.Prove.Lvl.Simp.lvl_simplify_meets p_simp hsucc hmax himax hkeep
  have hsubst := ConLecheX86.F2.Prove.Lvl.SubstM.lvl_subst_m_meets p_su (ConLecheX86.F2.Compose.Bridge.wTg vi0)
    (ConLecheX86.F2.Compose.Bridge.B11.mkLSuccVC_of_native G nsucc)
    (ConLecheX86.F2.Compose.Bridge.B11.mkLMaxVC_of_native G nmax)
    (ConLecheX86.F2.Compose.Bridge.B11.mkLIMaxVC_of_native G nimax)
  have hcore := ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq.split_llq p_leq hsimp hsubst hzero hsucc hmax himax
  exact ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq.equiv_llq p_leq p_eqv
    (ConLecheX86.F2.Prove.Kept.LeqvGet.leqv_get_meets_f2 p_get)
    (ConLecheX86.F2.Prove.Kept.LeqvPut.leqv_put_meets_f2 p_put) hsimp hcore

/-- **`hlv`**: `lvl_equiv` in the knot form at the map's knot view, at every rank. -/
theorem lvlEquivAt [XHost] [HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata] :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb → ∀ V : ConLecheX86.F2.Compose.Views,
      ∀ m : Nat, (ConLecheX86.F2.Prove.F7.lvlEquivC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) m).Meets 0
        (Kraken.Labels.label! "lvl_equiv") :=
  fun M _ _ V m => ConLecheX86.F2.Compose.Bridge.LvlM.lvl_equiv_meetsK_closedM M V.WL lvlEquivNative m

/-- **`hpw`**: `prop_pw` at the map's whole view, need 288. -/
theorem propPwAt [XHost] [HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata] :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb → ∀ V : ConLecheX86.F2.Compose.Views,
      (ConLecheX86.F2.Prove.F7.propPwC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) 288).Meets 0
        (Kraken.Labels.label! "prop_pw") := by
  intro M _ _ V
  obtain ⟨k, hkc⟩ := HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3l_F7_PropPw_code
  obtain ⟨_, hkl⟩ := HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3l_F7_PropPwLsub_code
  obtain ⟨_, hkt⟩ := HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_env_find_table
  obtain ⟨_, hkz⟩ := HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_lvl_zeroness
  obtain ⟨_, hke⟩ := HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) ConLecheX86.F2.Compose.Placed3.inf3_env_find
  have hls : (ConLecheX86.F2.Prove.F7.lvlSubstK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) 224).Meets 0
      (Kraken.Labels.label! "lvl_subst") :=
    ConLecheX86.F2.Compose.Bridge.LvlSubstKM.lvlSubstK_of_nativeM M V.WL _ rfl (by decide)
      (ConLecheX86.F2.Compose.Closed.Pw.lvl_subst_native_closed (ro := ConLecheX86.Text.Version29.rodata)
        ConLecheX86.F2.Compose.Placed3.inf3_lvl_subst ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lsucc
        ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lmax ConLecheX86.F2.Compose.Placed3.inf3_st_mk_limax
        ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix)
  have hlsub : (ConLecheX86.F2.Prove.F7.PropPw.lsubC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      224).Meets 0 (Kraken.Labels.label! "prop_pw_lsub") :=
    ConLecheX86.F2.Prove.F7.PropPw.prop_pw_lsub_meets (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) 224
      hkl (ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets hke) hls
  exact ConLecheX86.F2.Prove.F7.Pw164.prop_pw_meets_all (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) hkc 288
    (by decide)
    (ConLecheX86.F2.Prove.Env.FindTable.env_find_table_meets hkt)
    (ConLecheX86.F2.Prove.Lvl.Zeroness.lvl_zeroness_meets hkz)
    (ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets hke)
    ⟨224, by decide, hlsub⟩
    (ConLecheX86.F2.Compose.Bridge.PwmInM.pwmInWhole M V.WL)
    (ConLecheX86.F2.Compose.Bridge.PwmInM.pwm_put_meets_placed (ro := ConLecheX86.Text.Version29.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3_pwm_put)

end ConLecheX86.F2.Compose.Knot.PlugDBC
