import ConLecheX86Text.Version30
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.Compose.Supply.PartFields
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Closed.PartC3
import ConLecheX86.F2.Compose.Supply.StepWalk
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshT
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Walk.Inst1M
import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86.F2.Compose.Supply.PartWalkText
import ConLecheX86.F2.Compose.Supply.ZeroWordsText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Compose.Supply (cNeed)

namespace ConLecheX86.F2.Compose.Supply.Stage4M

theorem instLPK_c3M {ro : Program}
    (ilpKW_of_native_dw_M : ∀ [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
      (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {nd : Nat}, 32 ≤ nd →
      (∀ i0, (ConLecheX86.F2.Prove.F5c.ilpC
        (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0))).Meets 0
          (Kraken.Labels.label! "inst_lparams")) →
      (ConLecheX86.F2.Prove.F7.instLPK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0
        (Kraken.Labels.label! "inst_lparams"))
    (H : ConLecheX86.F2.Compose.Closed.PartC3.Callees)
    [XHost] [HostOf ConLecheX86.Text.Version30.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    (ConLecheX86.F2.Prove.F7.instLPK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) cNeed).Meets 0
      (Kraken.Labels.label! "inst_lparams") :=
  ilpKW_of_native_dw_M M L (by decide)
    (ConLecheX86.F2.Compose.Closed.PartC3.inst_lparams_c3 H (ro := ro))

theorem instRevRangeK_c3M
    (instRevRangeK_of_rangeCM : ∀ [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
      {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {dm : Nat} {entry : Int64},
      (∀ st0 i0 g dd, (ConLecheX86.F2.Prove.Walk.Range.rangeC (ConLecheX86.F2.Prove.Kept.MemoTable.imT (ConLecheX86.F2.Compose.Bridge.freshT
        (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) st0) g) dm dd).Meets dd entry) →
      ∀ (nd : Nat), 32 ≤ nd → 4816 + dm ≤ ConLecheX86.Prove.F7.cStackSlack →
      (ConLecheX86.F2.Prove.F7.instRevRangeK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 entry)
    [XHost] [HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (_V : ConLecheX86.F2.Compose.Views) :
    (ConLecheX86.F2.Prove.F7.instRevRangeK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) cNeed).Meets 0
      (Kraken.Labels.label! "inst_rev_range_m") := by
  obtain ⟨_, hka⟩ := HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_app
  obtain ⟨_, hkl⟩ := HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_lam
  obtain ⟨_, hkp⟩ := HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_pi
  obtain ⟨_, hkb⟩ := HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_bvar
  obtain ⟨_, hke⟩ := HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_let
  obtain ⟨_, hkj⟩ := HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_proj
  obtain ⟨_, hkw⟩ := HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_inst_rev_m
  exact instRevRangeK_of_rangeCM M L
    (fun st0 i0 g dd =>
      ConLecheX86.F2.Compose.Supply.StepWalk.rangeM_wk hk hka hkl hkp hkb hke hkj hkw i0 st0 g dd)
    cNeed (by decide) ConLecheX86.F2.Compose.Supply.StepWalk.dm16_slack

theorem inst1K_c3M
    (inst1K_of_native_plainM : ∀ [XHost] {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {Lb : Nat}, M.Is Lb →
      ∀ {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2),
      (∀ (fe : ConLecheX86.Model.EnvV)
        (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        (σ : ConLecheX86.Model.RState),
        ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
          ConLecheX86.Prove.Store.DeclWordOK2 σ.store x.img.us) →
      ∀ {dm nd : Nat} {entry : Int64}, 32 ≤ nd → 720 + dm ≤ ConLecheX86.Prove.F7.cStackSlack →
      (∀ st0 vi0 g dd,
        (ConLecheX86.F2.Prove.Walk.Inst1M.inst1C (ConLecheX86.F2.Prove.Kept.MemoTable.imT (ConLecheX86.F2.Compose.Bridge.freshT
          (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg vi0)) st0) g) dm dd).Meets dd entry) →
      (ConLecheX86.F2.Prove.F7.inst1K (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 entry)
    [XHost] [HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
    {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {Lb : Nat} (hM : M.Is Lb) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (_V : ConLecheX86.F2.Compose.Views) :
    (ConLecheX86.F2.Prove.F7.inst1K (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) cNeed).Meets 0
      (Kraken.Labels.label! "inst1_m") := by
  obtain ⟨_, hka⟩ := HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_app
  obtain ⟨_, hkl⟩ := HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_lam
  obtain ⟨_, hkp⟩ := HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_pi
  obtain ⟨_, hkb⟩ := HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_bvar
  obtain ⟨_, hke⟩ := HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_let
  obtain ⟨_, hkj⟩ := HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_proj
  obtain ⟨_, hkw⟩ := HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_inst_rev_m
  exact inst1K_of_native_plainM hM L
    (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M L) (by decide)
    ConLecheX86.F2.Compose.Supply.StepWalk.dm16_slack1
    (fun st0 vi0 g dd =>
      ConLecheX86.F2.Compose.Supply.StepWalk.inst1M_wk hk hka hkl hkp hkb hke hkj hkw vi0 st0 g dd)

end ConLecheX86.F2.Compose.Supply.Stage4M
