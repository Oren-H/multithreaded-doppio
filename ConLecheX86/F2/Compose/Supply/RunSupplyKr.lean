import ConLecheX86.F2.Compose.Bridge.AsksSeenBy
import ConLecheX86.F2.Compose.Supply.AsksWhole
import ConLecheX86.F2.Prove.F7.AsksUse
import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.F7Edges.F7Edges10
import ConLecheX86.F2.Compose.Bridge.Kept
import ConLecheX86.F2.Compose.Bridge.KeptWcore
import ConLecheX86.F2.Compose.Bridge.KeptSeenBy
import ConLecheX86.F2.Compose.Bridge.KeptWholeViewM
import ConLecheX86.F2.Prove.View.Laws.InstancesM
import ConLecheX86.F2.Compose.Bridge.PutLawsWM
import ConLecheX86.F2.Compose.F8
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Prove.Kept.LmPut
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Prove.F7.KnotWc
import ConLecheX86.Hand.Prove.Kept.XSeen
import ConLecheX86.Hand.Prove.Kept.XSeenBy
import ConLecheX86.Hand.Prove.F7.CvHit
import ConLecheX86.F2.Prove.Head.Named
import ConLecheX86.F2.Prove.Head.Regs

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Prove.F7 (cStackSlack)
open ConLecheX86.F2.Prove.F7 (KView)
open ConLecheX86.F2.Prove.Head

namespace ConLecheX86.F2.Compose.Supply.RunSupplyKr

abbrev RO := ConLecheX86.Text.Version37.rodata

/-- The whole view over the map. -/
abbrev WV [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) : KView := ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL

theorem room_ok : 65536 + 48 ≤ cStackSlack := by unfold cStackSlack; lia

section

variable [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
  (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)

/-- **`kr_wcore_get`.** -/
theorem wget_supply : ∃ ng, ng + 48 ≤ cStackSlack ∧ (pgetC (WV M V) ng).Meets 0 (Kraken.Labels.label! "kr_wcore_get") := by
  obtain ⟨_, p_wg⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_wcore_get
  exact ⟨65536, room_ok, ConLecheX86.F2.Compose.Bridge.Kept.wgetK_of_meets (W := WV M V)
    (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL) (ConLecheX86.F2.Prove.View.InstancesM.wholeFreshEnvM M V.WL) (ng := 65536) (by lia)
    (ConLecheX86.F2.Compose.F8.f8_kr_wcore_get (ro := RO) ConLecheX86.F2.Compose.F8.kr_x_get_in3 ConLecheX86.F2.Compose.F8.lm_get_in3 ConLecheX86.F2.Compose.F8.kr_far_in3 ConLecheX86.F2.Compose.F8.kr_x2_in3 p_wg)⟩

/-- **`kr_wcore_put`.** -/
theorem wput_supply : ∃ np, np + 48 ≤ cStackSlack ∧ (pputC V.L2 (WV M V) np).Meets 0 (Kraken.Labels.label! "kr_wcore_put") := by
  obtain ⟨_, p_wp⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_wcore_put
  exact ⟨65536, room_ok, ConLecheX86.F2.Compose.Bridge.Kept.wputK_of_meets (W := WV M V)
    (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL) (ConLecheX86.F2.Prove.View.InstancesM.wholeFreshEnvM M V.WL)
    (ConLecheX86.F2.Compose.Bridge.PutLawsWM.putLawsWithEnvM M V.WL) (np := 65536) (by lia)
    (ConLecheX86.F2.Compose.F8.f8_kr_wcore_put (ro := RO) ConLecheX86.F2.Compose.F8.res_walk_in3 ConLecheX86.F2.Compose.F8.kr_fresh_in3
      ConLecheX86.F2.Compose.F8.kr_x_put_in3 ConLecheX86.F2.Compose.F8.lm_put_in3 ConLecheX86.F2.Compose.F8.kr_far_in3 p_wp)⟩

/-- **`kr_x_put` at the `whnf` slot.** -/
theorem xput_supply : ∃ np, np + 48 ≤ cStackSlack ∧
    (ConLecheX86.F2.Prove.F7.Whnf.putC (KView.withEnv (WV M V)) (fun fe e => putUMF2 V.L2 fe e .whnf) np).Meets 0 (Kraken.Labels.label! "kr_x_put") := by
  obtain ⟨_, p_xp⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_x_put
  obtain ⟨_, p_kf⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_fresh
  obtain ⟨_, p_rw⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_res_walk
  obtain ⟨_, p_lp⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_lm_put
  have h_lp : ConLecheX86.Prove.Kept.LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put") :=
    X86WP.Mech.Contract.Meets.mono_room (ConLecheX86.F2.Prove.Kept.LmPut.lm_put_meets_f2 p_lp) (Nat.zero_le _) (by lia)
  have h : (ConLecheX86.F2.Prove.F7.Whnf.putC (WV M V) (fun fe e => putUMF2 V.L2 fe e .whnf) 72).Meets 0 (Kraken.Labels.label! "kr_x_put") :=
    ConLecheX86.F2.Compose.F7Edges10.whnf_putC_of_xPutK
      (ConLecheX86.F2.Compose.Bridge.Kept.xPutK_meets p_xp p_kf p_rw h_lp (ConLecheX86.F2.Compose.F8.f8_far_x (ro := RO) ConLecheX86.F2.Compose.F8.kr_far_in3)
        (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL) (ConLecheX86.F2.Prove.View.InstancesM.wholeFreshEnvM M V.WL)
        (ConLecheX86.F2.Compose.Bridge.PutLawsWM.putLawsWholeM M V.WL) (Nat.le_refl 72))
  exact ⟨72, by unfold cStackSlack; lia, h⟩

theorem seen_supply (lr : EnvV → Handle → Handle → Array Handle → RM Handle) (ask : Handle → RM Bool) (n : Nat) :
    (seenK (WV M V) (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (wmC lr ask) 88 n).Meets 0 (Kraken.Labels.label! "asks_seen_by") := by
  obtain ⟨_, p_as⟩ := AsksSupply.at_seenBy
  exact ConLecheX86.F2.Compose.Bridge.Kept.asksSeenByK_of_meets (ConLecheX86.F2.Prove.View.WholeM.wholeStk M V.WL) (ConLecheX86.F2.Compose.Bridge.Kept.wholeAskUpM M V.WL) (by decide)
    (ConLecheX86.F2.Prove.F7.AsksSeenBy.asks_seen_by_meets p_as (ConLecheX86.F2.Compose.F8.f8_far_x (ro := ConLecheX86.Text.Version37.rodata) ConLecheX86.F2.Compose.F8.kr_far_in3))

omit [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] in
/-- **The value kept at a constant's node.** -/
theorem kept_supply : KeptOne (WV M V) := fun hr hv => keptVal_ok (ConLecheX86.Hand.Prove.F7.CvHit.cvT9_wholeM M V.WL) hr hv

/-- **What a projection's step calls**, from `whnf_core` at the rank. -/
theorem pk_supply (lr : EnvV → Handle → Handle → Array Handle → RM Handle) (ask : Handle → RM Bool) {n : Nat}
    (hwc : (ConLecheX86.F2.Prove.F7.whnfCoreC (KView.withEnv (WV M V)) (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) n).Meets 0 (Kraken.Labels.label! "whnf_core")) :
    ∃ ns, PkCallees (WV M V) (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (wmC lr ask) n ns :=
  ⟨88, hwc, seen_supply M V lr ask n, by unfold cStackSlack; lia, kept_supply M V⟩

end

end ConLecheX86.F2.Compose.Supply.RunSupplyKr
