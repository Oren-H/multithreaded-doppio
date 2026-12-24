import ConLecheX86.Hand.Prove.F1.PsStrFast
import ConLecheX86Text.Version30

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Hand.Prove.F1.PsStrFast

open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PsStr
open ConLecheX86.Prove.F1.PsStrC16 (StrArgs StrOut StrWhere StrRes clsAddr psStrC)
variable [XHost]

set_option maxRecDepth 8192 in
omit [XHost] in
theorem code_eq_text : code = ConLecheX86.Text.Version30.fn.ps_str := by rfl

theorem ps_str_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.ps_str k) :
    psStrC.Meets 0 (Kraken.Labels.label! "ps_str") :=
  psStr_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Hand.Prove.F1.PsStrFast
