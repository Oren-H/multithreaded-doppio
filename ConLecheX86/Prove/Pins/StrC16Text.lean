import ConLecheX86.Prove.Pins.StrC16
import ConLecheX86Text.Checker3C16

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.Pins.StrC16

open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PsStr (clsBytes)
open ConLecheX86.Prove.F1.PsStrC16 (clsAddr)
open ConLecheX86.Prove.Pins.Str (code ro_split1 byte0_eq lineInv_drop1 strAt_of ro_rw_false wpS_open2 kept_trans
  any_frame3 drop3 wpS_rdw any_of)

set_option maxRecDepth 8192 in
/-- The capped cut's text holds `pn_str`'s block (`pn_str.s` is not one of the eight changed texts). -/
theorem code_eq_text : code = ConLecheX86.Text.Checker3C16.fn.pn_str := by rfl

variable [XHost]

theorem pn_str_meets {k : Nat}
    (hps : ConLecheX86.Prove.F1.PsStrC16.psStrC.Meets 0 (Kraken.Labels.label! "ps_str"))
    (hk : XInfixAt ConLecheX86.Text.Checker3C16.fn.pn_str k) : pnStrC.Meets D (Kraken.Labels.label! "pn_str") :=
  pn_str_meets_code (code_eq_text ▸ hk) hps

end ConLecheX86.Prove.Pins.StrC16
