import ConLecheX86.F2.Prove.F9.PinsB.QuotForm
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.F9.Decl (giveUpAt_of any_frame any_absorb wpS_open1)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.PinsB.QuotPin (QK)
open ConLecheX86.F2.Prove.F9.PinsB.QuotPin (qkSig liftedC formC)
open ConLecheX86.Model.Builtin (recBase)

namespace ConLecheX86.F2.Prove.F9.PinsB.QuotForm

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsB ConLecheX86.Prove.F9.PinsB.QuotForm

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.quot_form_ok := by rfl

end ConLecheX86.F2.Prove.F9.PinsB.QuotForm

namespace ConLecheX86.F2.Prove.F9.PinsB.QuotPin

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsB ConLecheX86.Prove.F9.PinsB.QuotPin
variable [XHost]

/-- **`quot_form_ok` meets `formC`** (`rax` = M4a's `quotFormOkH st V k cv`): the code read from the pinned text, placed anywhere, for every input, every caller's frame and return address.
Relative to `env_find`'s contract (`envFindC`), `pin_eqe`'s and `quot_lifted`'s (`liftedC`). -/
theorem quot_form_ok_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.quot_form_ok k)
    (hF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hE : ConLecheX86.F2.Prove.F9.PinEq.eqeC.Meets 0 (Kraken.Labels.label! "pin_eqe"))
    (hL : liftedC.Meets 0 (Kraken.Labels.label! "quot_lifted")) :
    formC.Meets 0 (Kraken.Labels.label! "quot_form_ok") :=
  ConLecheX86.F2.Prove.F9.PinsB.QuotForm.form_meets_code (ConLecheX86.F2.Prove.F9.PinsB.QuotForm.code_eq_text ▸ hk) hF hE hL

end ConLecheX86.F2.Prove.F9.PinsB.QuotPin
