import ConLecheX86.F2.Prove.F1.Gap.NatListId
import ConLecheX86Text.Version29

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F1.Gap.NatListId

/-- The blocks are the reader's reading of `pi_natlist.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version29.fn.pi_natlist := by rfl

/-- **`pi_natlist` meets its contract**: the code the reader reads from `pi_natlist.s`, placed anywhere in any host program, from the contracts of `ps_skip_ws` and of `ps_id` at an operand. -/
theorem pi_natlist_meets [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.pi_natlist k)
    (hws : ConLecheX86.Prove.F1.SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws")) (hn : opIdC.Meets 56 (Kraken.Labels.label! "ps_id")) :
    idListC.Meets 88 (Kraken.Labels.label! "pi_natlist") := natList_meets_code (code_eq_text ▸ hk) hws hn

end ConLecheX86.F2.Prove.F1.Gap.NatListId
