import ConLecheX86Text.Version30
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Prove.F11.G0.FvarRange
import ConLecheX86.F2.Prove.F11.G0.RecTarget
import ConLecheX86.F2.Prove.F11.G0.Strip
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.F11.G0.RecTargetText
import ConLecheX86.F2.Prove.F11.G0.FvarRangeText
import ConLecheX86.F2.Prove.F11.G0.StripText

open Kraken.X64
open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Model.Ind (IndCtx)
namespace ConLecheX86.F2.Compose.Closed.G0C3
open ConLecheX86.Compose (HostOf)

theorem ib_fvar_range_closed_c3 {ro : Program} : ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ro]
    (σ : Type) [IndCtx σ],
    (ConLecheX86.F2.Prove.F11.G0.fvarRangeC σ).Meets 0 (Kraken.Labels.label! "ib_fvar_range") := by
  intro _ _ σ _
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_fvar_range
  obtain ⟨_, hkw⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
  exact ConLecheX86.F2.Prove.F11.G0.FvarRange.ib_fvar_range_meets hk
    (ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_f2 hkw)

theorem ib_rec_target_closed_c3 {ro : Program} : ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ro]
    (σ : Type) [IndCtx σ],
    (ConLecheX86.F2.Prove.F11.G0.recTargetC σ).Meets 0 (Kraken.Labels.label! "ib_rec_target") := by
  intro _ _ σ _
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_2_ib_rec_target
  obtain ⟨_, hks⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_strip_pis
  exact ConLecheX86.F2.Prove.F11.G0.RecTarget.ib_rec_target_meets hk
    (ConLecheX86.F2.Prove.F11.G0.Strip.ib_strip_pis_body_meets σ hks)

end ConLecheX86.F2.Compose.Closed.G0C3
