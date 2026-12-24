import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.F11.G0.Alloc
import ConLecheX86.F2.Prove.F11.G0.Strip
import ConLecheX86.F2.Prove.F11.G0.StructUsedLater
import ConLecheX86.F2.Prove.F11.NestState.TblCuts
import ConLecheX86.F2.Prove.F11.NestState.KeyIn
import ConLecheX86.F2.Prove.F11.Nest.FrameMatesAtF2
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F5.HasLooseBVarStated2
import ConLecheX86.F2.Prove.F5.SpineText2
import ConLecheX86.F2.Prove.F11.G0.StructUsedLaterText
import ConLecheX86.F2.Prove.F11.G0.StripText
import ConLecheX86.F2.Prove.Env.EnvFindText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.F2.Prove.F11 (TierI)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed.Part261

/-! ## `ib_nest_tbl` -/

/-! ## `ib_nest_frame_mates` -/

/-! ## `ib_nest_container` -/

def NestContainerMeets [XHost] : Prop :=
  ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_nest_container k →
    ∀ (T : TierI) (W : ConLecheX86.F2.Prove.F7.KView), T.V = ConLecheX86.F2.Prove.F7.KView.withEnv W →
    ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V), ConLecheX86.F2.Prove.F11.Nest.TierTypes T →
    ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find") →
    ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
    (@ConLecheX86.F2.Prove.F11.G0.stripPisBodyC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body") →
    ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len") →
    (ConLecheX86.F2.Prove.F11.Nest.nestContainerC T L 80).Meets 0 (Kraken.Labels.label! "ib_nest_container")

theorem ib_nest_container_closed [XHost] (hNC : NestContainerMeets) : ∀ {k k_ef k_al k_sp k_sl : Nat},
    XInfixAt ConLecheX86.Text.F2.fn.ib_nest_container k →
    XInfixAt ConLecheX86.Text.F2.fn.env_find k_ef →
    XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k_al →
    XInfixAt ConLecheX86.Text.F2.fn.ib_strip_pis k_sp →
    XInfixAt ConLecheX86.Text.F2.fn.spine k_sl →
    ∀ (T : TierI) (W : ConLecheX86.F2.Prove.F7.KView), T.V = ConLecheX86.F2.Prove.F7.KView.withEnv W →
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V), ConLecheX86.F2.Prove.F11.Nest.TierTypes T →
        (ConLecheX86.F2.Prove.F11.Nest.nestContainerC T L 80).Meets 0
          (Kraken.Labels.label! "ib_nest_container") := by
  intro k k_ef k_al k_sp k_sl hk hef hal hsp hsl T W hT L hty
  letI : IndCtx RState := T.I
  exact hNC hk T W hT L hty
    (ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets hef)
    (ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 hal)
    (ConLecheX86.F2.Prove.F11.G0.Strip.ib_strip_pis_body_meets RState hsp)
    (ConLecheX86.F2.Prove.F5.Spine.spine_len_meets_f2 hsl)

/-- **The same at the checker's text, with all five placements discharged**, relative to `hNC`. -/
theorem ib_nest_container_closed_c3 {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro]
    (hNC : NestContainerMeets) :
    ∀ (T : TierI) (W : ConLecheX86.F2.Prove.F7.KView),
      T.V = ConLecheX86.F2.Prove.F7.KView.withEnv W → ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V),
        ConLecheX86.F2.Prove.F11.Nest.TierTypes T →
        (ConLecheX86.F2.Prove.F11.Nest.nestContainerC T L 80).Meets 0
          (Kraken.Labels.label! "ib_nest_container") := by
  intro T W hT L hty
  obtain ⟨k, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_nest_container
  obtain ⟨k_ef, hef⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_env_find
  obtain ⟨k_al, hal⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_alloc
  obtain ⟨k_sp, hsp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_strip_pis
  obtain ⟨k_sl, hsl⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_spine
  exact ib_nest_container_closed hNC hk hef hal hsp hsl T W hT L hty

/-! ## `ib_struct_used_later` -/

theorem ib_struct_used_later_closed : ∀ [XHost] {k k_sp k_hl : Nat},
    XInfixAt ConLecheX86.Text.F2.fn.ib_struct_used_later k →
    XInfixAt ConLecheX86.Text.F2.fn.ib_strip_pis k_sp →
    XInfixAt ConLecheX86.Text.F2.fn.has_loose_bvar k_hl →
    ∀ (σ : Type) [IndCtx σ],
      (ConLecheX86.F2.Prove.F11.G0.structUsedLaterC σ).Meets 0 (Kraken.Labels.label! "ib_struct_used_later") := by
  intro _ k k_sp k_hl hk hsp hhl σ _
  exact ConLecheX86.F2.Prove.F11.G0.StructUsedLater.ib_struct_used_later_meets σ hk
    (ConLecheX86.F2.Prove.F11.G0.Strip.ib_strip_pis_body_meets σ hsp)
    (ConLecheX86.F2.Prove.F5.HLB.has_loose_bvar_meets_f2 hhl)

/-- **The same at the checker's text, with all three placements discharged.** -/
theorem ib_struct_used_later_closed_c3 {ro : Program} :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (σ : Type) [IndCtx σ],
      (ConLecheX86.F2.Prove.F11.G0.structUsedLaterC σ).Meets 0 (Kraken.Labels.label! "ib_struct_used_later") := by
  intro _ _ σ _
  obtain ⟨k, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_struct_used_later
  obtain ⟨k_sp, hsp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_strip_pis
  obtain ⟨k_hl, hhl⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_has_loose_bvar
  exact ib_struct_used_later_closed hk hsp hhl σ

end ConLecheX86.F2.Compose.Closed.Part261
