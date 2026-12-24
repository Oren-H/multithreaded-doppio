import ConLecheX86.F2.Prove.F9.PinsB.TrustCompiler
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F9.Pin
open_if_ns ConLecheX86.Prove.F9.PinCrec
open_if_ns ConLecheX86.F2.Prove.F9.PinCrec
open ConLecheX86.Prove.F9.Decl (giveUpAt_of any_frame any_absorb wpS_open1 exit_tail)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F9.PinsB.TrustCompiler

open_if_ns ConLecheX86.Prove.F9.PinsB.TrustCompiler
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsB ConLecheX86.Prove.F9.PinsB.TrustCompiler
open ConLecheX86.Prove.F9.PinsB.CrecV
open ConLecheX86.F2.Prove.F9.PinsB.CrecV (sigV pinCrecVC meets_pinCrecC)

theorem code_eq_text : ConLecheX86.Prove.F9.PinsB.TrustCompiler.code = ConLecheX86.Text.F2.fn.trust_compiler_ok := by rfl

variable [XHost]

theorem trust_compiler_ok_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.trust_compiler_ok k)
    (hC : pinCrecVC.Meets 0 (Kraken.Labels.label! "pin_crec_ok"))
    (hV : PinCv.pinCvC.Meets 0 (Kraken.Labels.label! "pin_cv_ok")) :
    trustCompilerC.Meets 0 (Kraken.Labels.label! "trust_compiler_ok") :=
  trust_compiler_ok_meets_code (code_eq_text ▸ hk) hC hV

end ConLecheX86.F2.Prove.F9.PinsB.TrustCompiler
