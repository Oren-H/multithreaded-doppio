import ConLecheX86Text.Version29
import ConLecheX86.F2.Compose.Supply.KnotC3
import ConLecheX86.F2.Compose.Bridge.Kept
import ConLecheX86.F2.Compose.Bridge.KeptWant
import ConLecheX86.F2.Compose.Bridge.AskWhole
import ConLecheX86.F2.Prove.Kept.XPutWText
import ConLecheX86.F2.Compose.F8
import ConLecheX86.Hand.Compose.Bridge.T1Inline
import ConLecheX86.F2.Compose.Bridge.T1PutInline
import ConLecheX86.F2.Compose.Bridge.KeptWholeViewM
import ConLecheX86.F2.Compose.Bridge.PutLawsWM
import ConLecheX86.F2.Prove.View.Laws.InstancesM
import ConLecheX86.F2.Compose.F7Edges.F7Edges10
import ConLecheX86.F2.Compose.F7Edges.F7Edges10Pm
import ConLecheX86.F2.Compose.F7Edges.F7Edges10PmPut
import ConLecheX86.F2.Compose.F7Edges.F7Edges10PmL
import ConLecheX86.F2.Prove.Kept.ModelLink
import ConLecheX86.F2.Prove.Kept.LmGet
import ConLecheX86.F2.Prove.Kept.LmPut
import ConLecheX86.F2.Prove.Kept.FreshMeets
import ConLecheX86.F2.Prove.Kept.ResWalkMeets
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.F7Edges.F7Edges10PmPutText
import ConLecheX86.F2.Compose.F7Edges.F7Edges10PmText

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Supply.KnotC3Kept

open ConLecheX86.F2.Compose.Supply.KnotC3 (InferOutAt WhnfOutAt DefeqOutAt)

theorem lmPut48_c3 [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata] :
    ConLecheX86.Prove.Kept.LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put") := by
  obtain ⟨_, hlp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_lm_put
  exact X86WP.Mech.Contract.Meets.mono_room (ConLecheX86.F2.Prove.Kept.LmPut.lm_put_meets_f2 hlp)
    (Nat.zero_le _) (by lia)

theorem lmGet_c3 [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata] :
    ConLecheX86.Prove.Kept.LmGet.lmGetC.Meets 0 (Kraken.Labels.label! "lm_get") := by
  obtain ⟨_, hlg⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_lm_get
  exact ConLecheX86.F2.Prove.Kept.LmGet.lm_get_meets_f2 hlg

theorem inferOut_c3 [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata] :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, InferOutAt M V := by
  intro M _ _ V
  obtain ⟨_, htg⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_kr_type_get
  obtain ⟨_, htp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_kr_type_put
  obtain ⟨_, hxg⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_kr_x_get
  obtain ⟨_, hxp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_kr_x_put
  obtain ⟨_, hkf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_kr_fresh
  obtain ⟨_, hrw⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_res_walk
  have hl := lmGet_c3
  have hlp := lmPut48_c3
  have hfx := ConLecheX86.F2.Compose.F8.f8_far_x (ro := ConLecheX86.Text.Version29.rodata) ConLecheX86.F2.Compose.F8.kr_far_in3
  let K := ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL
  let F := ConLecheX86.F2.Prove.View.InstancesM.wholeFreshEnvM M V.WL
  let L := ConLecheX86.F2.Compose.Bridge.PutLawsWM.putLawsWholeM M V.WL
  have hf1 := ConLecheX86.F2.Compose.F8.f8_far_t1m (ro := ConLecheX86.Text.Version29.rodata) ConLecheX86.F2.Compose.F8.kr_far_in3
  exact ⟨72, 72, 72, 72,
    by unfold ConLecheX86.Prove.F7.cStackSlack; lia, by unfold ConLecheX86.Prove.F7.cStackSlack; lia,
    by unfold ConLecheX86.Prove.F7.cStackSlack; lia, by unfold ConLecheX86.Prove.F7.cStackSlack; lia,
    ConLecheX86.F2.Compose.Bridge.Kept.typeGetK_meets htg hxg hl hfx ConLecheX86.F2.Compose.F8.xGetMore_c3 hf1 K F (Nat.le_refl 72),
    ConLecheX86.F2.Compose.Bridge.Kept.typePutK_meets htp hxp hkf hrw hlp hfx hf1 K F L (Nat.le_refl 72),
    ConLecheX86.F2.Compose.Bridge.Kept.xGetK_meets hxg hfx ConLecheX86.F2.Compose.F8.xGetMore_c3 K F (Nat.le_refl 72),
    ConLecheX86.F2.Compose.Bridge.Kept.xPutK_meets hxp hkf hrw hlp hfx K F L (Nat.le_refl 72),
    ConLecheX86.F2.Compose.Bridge.Kept.t1InlineK_of K F,
    ConLecheX86.F2.Compose.Bridge.Kept.t1PutInline_of K F L, hf1,
    ConLecheX86.F2.Compose.Bridge.Kept.wantGetK_of_meets K F (Nat.le_refl 72) (ConLecheX86.F2.Prove.Kept.XGet.kr_x_get_meets_N hxg hfx ConLecheX86.F2.Compose.F8.xGetMore_c3),
    ConLecheX86.F2.Compose.Bridge.Kept.wantPutK_of_meets K F L (Nat.le_refl 72) (ConLecheX86.F2.Prove.Kept.XPut.kr_x_put_closed_N hxp hkf hrw hlp hfx)⟩

theorem whnfOut_c3 [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata] :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, WhnfOutAt M V := by
  intro M _ _ V
  obtain ⟨_, hxg⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_kr_x_get
  obtain ⟨_, hxp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_kr_x_put
  obtain ⟨_, hxw⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_kr_x_put_w
  obtain ⟨_, hkf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_kr_fresh
  obtain ⟨_, hrw⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_res_walk
  have hl := lmGet_c3
  have hlp := lmPut48_c3
  have hfx := ConLecheX86.F2.Compose.F8.f8_far_x (ro := ConLecheX86.Text.Version29.rodata) ConLecheX86.F2.Compose.F8.kr_far_in3
  let K := ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL
  let F := ConLecheX86.F2.Prove.View.InstancesM.wholeFreshEnvM M V.WL
  let L := ConLecheX86.F2.Compose.Bridge.PutLawsWM.putLawsWholeM M V.WL
  exact ⟨72, 72, by unfold ConLecheX86.Prove.F7.cStackSlack; lia,
    by unfold ConLecheX86.Prove.F7.cStackSlack; lia,
    ConLecheX86.F2.Compose.F7Edges10.whnf_getC_of_xGetK
      (ConLecheX86.F2.Compose.Bridge.Kept.xGetK_meets hxg hfx ConLecheX86.F2.Compose.F8.xGetMore_c3 K F (Nat.le_refl 72)),
    ConLecheX86.F2.Compose.Bridge.Kept.putWK_of_meets K F (ConLecheX86.F2.Compose.Bridge.Kept.wholeAskEnvM M V.WL) L (Nat.le_refl 72)
      (ConLecheX86.F2.Prove.Kept.XPutW.kr_x_put_w_meets hxw hfx ConLecheX86.F2.Compose.F8.x2Put_c3
        (ConLecheX86.F2.Prove.Kept.XPut.kr_x_put_closed_N hxp hkf hrw hlp hfx))⟩

theorem defeqOut_c3 [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata] :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, DefeqOutAt M V := by
  intro M _ _ V
  obtain ⟨_, hpg⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_pm_get
  obtain ⟨_, hpp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_pm_put
  obtain ⟨_, hpl⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_pm_get_l
  obtain ⟨_, hfa⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_pm_far
  obtain ⟨_, hkf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_kr_fresh
  obtain ⟨_, hrw⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_res_walk
  let K := ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL
  let F := ConLecheX86.F2.Prove.View.InstancesM.wholeFreshEnvM M V.WL
  let L := ConLecheX86.F2.Compose.Bridge.PutLawsWM.putLawsWholeM M V.WL
  exact ⟨48, 64, 48, by unfold ConLecheX86.Prove.F7.cStackSlack; lia,
    by unfold ConLecheX86.Prove.F7.cStackSlack; lia,
    by unfold ConLecheX86.Prove.F7.cStackSlack; lia,
    ConLecheX86.F2.Compose.F7Edges10.pmGetK_meets_f2 K (Nat.le_refl 48) hpg hfa,
    ConLecheX86.F2.Compose.F7Edges10.pmPutK_meets K F L (Nat.le_refl 64) hpp hfa
      (ConLecheX86.F2.Prove.Kept.Fresh.kr_fresh_meets_f2 hkf (ConLecheX86.F2.Prove.Kept.Fresh.res_walk_meets hrw (2 ^ 64))),
    ConLecheX86.F2.Compose.F7Edges10.pmGetLK_meets K F (Nat.le_refl 48) hpl hfa⟩

end ConLecheX86.F2.Compose.Supply.KnotC3Kept
