import ConLecheX86.F2.Prove.F1.PvTele
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F1.PvTele

open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PvTele (TeleRes viewE_entry tag_eq7 tag_ne7 forall_kids tele_step sort_step tele_end Cut)

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.pv_tele := by rfl

variable [XHost]

theorem pv_tele_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.pv_tele k) :
    pvTeleC.Meets 0 (Kraken.Labels.label! "pv_tele") :=
  pvTele_meets_code (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.F1.PvTele
