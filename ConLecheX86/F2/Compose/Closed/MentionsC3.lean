import ConLecheX86Text.Version29
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.MentionsAny
import ConLecheX86.F2.Prove.F11.MentionsGo
import ConLecheX86.F2.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Prove.F11.MentionsAnyCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed.MentionsC3

open ConLecheX86.Compose (HostOf)

theorem ib_mentions_any_closed_c3 {ro : Program} : ∀ [XHost] [HostOf ConLecheX86.Text.Version29.code ro],
    (ConLecheX86.F2.Prove.F11.MentionsGo.mentAnyC).Meets 0 (Kraken.Labels.label! "ib_mentions_any") := by
  intro _ _
  obtain ⟨k, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11Walk1_ib_mentions_any
  obtain ⟨kl, hkl⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Lps_lps_has
  obtain ⟨kw, hkw⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
  exact ConLecheX86.F2.Prove.F11.MentionsAny.mentAny_meets
    (ConLecheX86.F2.Prove.F11.MentionsAnyCode.code_eq_text ▸ hk)
    (ConLecheX86.F2.Prove.F9.LpsHas.lps_has_meets_f2 hkl)
    (ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_fn hkw)

end ConLecheX86.F2.Compose.Closed.MentionsC3
