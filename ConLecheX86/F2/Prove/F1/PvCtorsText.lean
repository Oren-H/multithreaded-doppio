import ConLecheX86.F2.Prove.F1.PvCtors
import ConLecheX86.F2.Prove.F1.PvTeleText

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F1.PvCtors

open ConLecheX86.Prove.F1

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.pv_ctors := by rfl

variable [XHost]

/-- **`pv_ctors`, the pinned text**, with `pv_tele`'s pinned text, placed anywhere. -/
theorem pv_ctors_meets {k k' : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.pv_ctors k)
    (hk' : XInfixAt ConLecheX86.Text.F2.fn.pv_tele k') :
    pvCtorsC.Meets D (Kraken.Labels.label! "pv_ctors") :=
  pvCtors_meets_code (code_eq_text ▸ hk) (ConLecheX86.F2.Prove.F1.PvTele.pv_tele_meets hk')

end ConLecheX86.F2.Prove.F1.PvCtors
