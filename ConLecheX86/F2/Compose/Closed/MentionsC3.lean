import ConLecheX86.F2.Compose.Bridge.MentAnyDoor
import ConLecheX86Text.Version37
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.MentionsAny
import ConLecheX86.F2.Prove.F11.MentionsGo
import ConLecheX86.F2.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Prove.F11.MentionsAnyCodeText
import ConLecheX86.F2.Compose.Supply.BlockWalks
import ConLecheX86.F2.Compose.Supply.ZeroWordsText

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed.MentionsC3

open ConLecheX86.Compose (HostOf)

theorem ib_mentions_any_closed_c3 {ro : Program} : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro],
    ConLecheX86.F2.Compose.Bridge.MentAnyTwo.MentDoor := by
  intro _ _
  obtain ⟨k, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11Walk1_ib_mentions_any
  obtain ⟨kl, hkl⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Lps_lps_has
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  exact ConLecheX86.F2.Compose.Bridge.MentAnyTwo.mentDoor_of hk (ConLecheX86.F2.Prove.F9.LpsHas.lps_has_meets_f2 hkl)

end ConLecheX86.F2.Compose.Closed.MentionsC3
