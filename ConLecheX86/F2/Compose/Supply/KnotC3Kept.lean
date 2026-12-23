import ConLecheX86Text.Version14
import ConLecheX86.F2.Compose.Supply.KnotC3
import ConLecheX86.F2.Compose.Bridge.Kept
import ConLecheX86.Hand.Compose.Bridge.T1Inline
import ConLecheX86.F2.Compose.Bridge.T1PutInline
import ConLecheX86.F2.Compose.Bridge.KeptWholeViewM
import ConLecheX86.F2.Compose.Bridge.PutLawsWM
import ConLecheX86.F2.Prove.View.Laws.InstancesM
import ConLecheX86.F2.Compose.F7Edges.F7Edges10
import ConLecheX86.F2.Compose.F7Edges.F7Edges10Pm
import ConLecheX86.F2.Compose.F7Edges.F7Edges10PmPut
import ConLecheX86.F2.Compose.F7Edges.F7Edges10PmL
import ConLecheX86.F2.Prove.Kept.PmGetLText
import ConLecheX86.F2.Prove.Kept.ModelLink
import ConLecheX86.F2.Prove.Kept.LmGet
import ConLecheX86.F2.Prove.Kept.LmPut
import ConLecheX86.F2.Prove.Kept.PmGet
import ConLecheX86.F2.Prove.Kept.FreshMeets
import ConLecheX86.F2.Prove.Kept.ResWalkMeets
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Supply.KnotC3Kept

open ConLecheX86.F2.Compose.Supply.KnotC3 (InferOutAt WhnfOutAt DefeqOutAt)

theorem lmPut48_c3 [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] :
    ConLecheX86.Prove.Kept.LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put") := by
  obtain ⟨_, hlp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_lm_put
  exact X86WP.Mech.Contract.Meets.mono_room (ConLecheX86.F2.Prove.Kept.LmPut.lm_put_meets_f2 hlp)
    (Nat.zero_le _) (by omega)

theorem lmGet_c3 [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] :
    ConLecheX86.Prove.Kept.LmGet.lmGetC.Meets 0 (Kraken.Labels.label! "lm_get") := by
  obtain ⟨_, hlg⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_lm_get
  exact ConLecheX86.F2.Prove.Kept.LmGet.lm_get_meets_f2 hlg

theorem inferOut_c3 [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, InferOutAt M V := by
  intro M _ _ V
  obtain ⟨_, htg⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_kr_type_get
  obtain ⟨_, htp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_kr_type_put
  obtain ⟨_, hxg⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_kr_x_get
  obtain ⟨_, hxp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_kr_x_put
  obtain ⟨_, hkf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_kr_fresh
  obtain ⟨_, hrw⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_res_walk
  have hl := lmGet_c3
  have hlp := lmPut48_c3
  let K := ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL
  let F := ConLecheX86.F2.Prove.View.InstancesM.wholeFreshEnvM M V.WL
  let L := ConLecheX86.F2.Compose.Bridge.PutLawsWM.putLawsWholeM M V.WL
  exact ⟨0, 48, 0, 48,
    by unfold ConLecheX86.Prove.F7.cStackSlack; omega, by unfold ConLecheX86.Prove.F7.cStackSlack; omega,
    by unfold ConLecheX86.Prove.F7.cStackSlack; omega, by unfold ConLecheX86.Prove.F7.cStackSlack; omega,
    ConLecheX86.F2.Compose.Bridge.Kept.typeGetK_meets htg hxg hl K F 0,
    ConLecheX86.F2.Compose.Bridge.Kept.typePutK_meets htp hxp hkf hrw hlp K F L (Nat.le_refl 48),
    ConLecheX86.F2.Compose.Bridge.Kept.xGetK_meets hxg hl K F 0,
    ConLecheX86.F2.Compose.Bridge.Kept.xPutK_meets hxp hkf hrw hlp K F L (Nat.le_refl 48),
    ConLecheX86.F2.Compose.Bridge.Kept.t1InlineK_of K F,
    ConLecheX86.F2.Compose.Bridge.Kept.t1PutInline_of K F L⟩

theorem whnfOut_c3 [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, WhnfOutAt M V := by
  intro M _ _ V
  obtain ⟨_, hxg⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_kr_x_get
  obtain ⟨_, hxp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_kr_x_put
  obtain ⟨_, hkf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_kr_fresh
  obtain ⟨_, hrw⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_res_walk
  have hl := lmGet_c3
  have hlp := lmPut48_c3
  let K := ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL
  let F := ConLecheX86.F2.Prove.View.InstancesM.wholeFreshEnvM M V.WL
  let L := ConLecheX86.F2.Compose.Bridge.PutLawsWM.putLawsWholeM M V.WL
  exact ⟨0, 48, by unfold ConLecheX86.Prove.F7.cStackSlack; omega,
    by unfold ConLecheX86.Prove.F7.cStackSlack; omega,
    ConLecheX86.F2.Compose.F7Edges10.whnf_getC_of_xGetK
      (ConLecheX86.F2.Compose.Bridge.Kept.xGetK_meets hxg hl K F 0),
    ConLecheX86.F2.Compose.F7Edges10.whnf_putC_of_xPutK
      (ConLecheX86.F2.Compose.Bridge.Kept.xPutK_meets hxp hkf hrw hlp K F L (Nat.le_refl 48))⟩

theorem defeqOut_c3 [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, DefeqOutAt M V := by
  intro M _ _ V
  obtain ⟨_, hpg⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_pm_get
  obtain ⟨_, hpp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_pm_put
  obtain ⟨_, hpl⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_pm_get_l
  obtain ⟨_, hkf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_kr_fresh
  obtain ⟨_, hrw⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_res_walk
  let K := ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL
  let F := ConLecheX86.F2.Prove.View.InstancesM.wholeFreshEnvM M V.WL
  let L := ConLecheX86.F2.Compose.Bridge.PutLawsWM.putLawsWholeM M V.WL
  exact ⟨0, 48, 0, by unfold ConLecheX86.Prove.F7.cStackSlack; omega,
    by unfold ConLecheX86.Prove.F7.cStackSlack; omega,
    by unfold ConLecheX86.Prove.F7.cStackSlack; omega,
    ConLecheX86.F2.Compose.F7Edges10.pmGetK_meets_f2 K 0 hpg,
    ConLecheX86.F2.Compose.F7Edges10.pmPutK_meets K F L (Nat.le_refl 48)
      (fun hr hst hok ha hdb ha1 ha32 hb32 hg hg32 hpost =>
        ConLecheX86.F2.Prove.Kept.link_pm_put hr hst hok ha hdb ha1 ha32 hb32 hg hg32 hpost)
      hpp
      (ConLecheX86.F2.Prove.Kept.Fresh.kr_fresh_meets_f2 hkf
        (ConLecheX86.F2.Prove.Kept.Fresh.res_walk_meets hrw (2 ^ 64))),
    ConLecheX86.F2.Compose.F7Edges10.pmGetLK_of_meets K F 0
      (ConLecheX86.F2.Prove.Kept.PmGetL.pm_get_l_meets hpl)⟩

end ConLecheX86.F2.Compose.Supply.KnotC3Kept
