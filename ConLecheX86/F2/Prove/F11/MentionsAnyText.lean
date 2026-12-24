import ConLecheX86.F2.Prove.F11.MentionsAny
import ConLecheX86.F2.Prove.F11.MentionsAnyCodeText
import ConLecheX86.F2.Prove.F11.MentionsCText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.MentionsAny

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.MentionsAny
open ConLecheX86.Prove.F11.MentionsGo (mentKind names bw area_top2 area_top4 wpS_open1)
open ConLecheX86.F2.Prove.F11.MentionsAnyCode
open ConLecheX86.F2.Prove.F11.MentionsGo (mentGoC mentAnyC MAArgs EntryAfter EntryOK MentAnyMeets mentGo_meets)
open_if_ns ConLecheX86.F2.Prove.F11
variable [XHost]

/-- The stated `MentAnyMeets` holds. -/
theorem mentAnyMeets : MentAnyMeets := fun _ hk hlh hwrap =>
  mentAny_meets (by rw [ConLecheX86.F2.Prove.F11.MentionsAnyCode.code_eq_text]; exact hk) hlh hwrap

end ConLecheX86.F2.Prove.F11.MentionsAny
