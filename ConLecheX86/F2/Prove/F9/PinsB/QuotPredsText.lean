import ConLecheX86.F2.Prove.F9.PinsB.QuotPreds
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
open ConLecheX86.Prove.F1.Decl (quotCode)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F9.PinsB.QuotPreds

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsB ConLecheX86.Prove.F9.PinsB.QuotPreds

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.quot_preds_ok := by rfl

variable [XHost]

theorem quot_preds_ok_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.quot_preds_ok k)
    (hF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) :
    quotPredsC.Meets 0 (Kraken.Labels.label! "quot_preds_ok") :=
  quotPreds_meets_code (code_eq_text ▸ hk) hF

end ConLecheX86.F2.Prove.F9.PinsB.QuotPreds
