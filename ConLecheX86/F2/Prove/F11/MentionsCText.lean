import ConLecheX86.F2.Prove.F11.MentionsC
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.MentionsGo

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.MentionsGo
open_if_ns ConLecheX86.F2.Prove.F11
variable [XHost]

/-- `ib_mentions_any` meets `mentAnyC`, given `lps_has` and `walk_wrap`. -/
def MentAnyMeets : Prop :=
  ∀ k, XInfixAt ConLecheX86.Text.F2.fn.ib_mentions_any k → ConLecheX86.Prove.F9.LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has") →
    ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap") →
    mentAnyC.Meets 0 (Kraken.Labels.label! "ib_mentions_any")

end ConLecheX86.F2.Prove.F11.MentionsGo
