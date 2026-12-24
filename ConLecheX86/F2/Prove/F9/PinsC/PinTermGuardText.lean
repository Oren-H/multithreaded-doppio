import ConLecheX86.F2.Prove.F9.PinsC.PinTermGuard
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of outcome_tail ends_tail)

namespace ConLecheX86.F2.Prove.F9.PinsC.PinTermGuard

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.PinTermGuard

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.pin_term_guard := by rfl

variable [XHost]

theorem pin_term_guard_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.pin_term_guard k) (T : Tables2)
    (hcr : (crC T).Meets 0 (Kraken.Labels.label! "consts_resolve")) :
    (termGuardC T).Meets 0 (Kraken.Labels.label! "pin_term_guard") :=
  pinTermGuard_meets_code (code_eq_text ▸ hk) T hcr

end ConLecheX86.F2.Prove.F9.PinsC.PinTermGuard
