import ConLecheX86.Hand.Prove.F5c.ILPXMeets2
import ConLecheX86.Hand.Prove.F5c.ILPXCode2Text

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Hand.Lx ConLecheX86.F2.Prove.F5c

namespace ConLecheX86.Hand.Prove.F5c.ILPX

variable [XHost]

/-- **The same, on the text of `inst_lparams_x`** (the function holds `inst_lparams_gx`). -/
theorem inst_lparams_gx_meets {V : Tables2} {dm k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.inst_lparams_x k)
    (cal : Callees V dm) : (ilpGXC V).Meets 0 (Kraken.Labels.label! "inst_lparams_gx") :=
  ilpGX_meets_code (ConLecheX86.Hand.Prove.F5c.ILPXCode2.code_eq_text ▸ hk) cal

/-- **The same, on the text of `inst_lparams_x`** (the function holds `inst_lparams_ask`). -/
theorem inst_lparams_ask_meets {V : Tables2} {dm k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.inst_lparams_x k)
    (cal : Callees V dm) : (ilpAskC V).Meets 0 (Kraken.Labels.label! "inst_lparams_ask") :=
  ilpAsk_meets_code (ConLecheX86.Hand.Prove.F5c.ILPXCode2.code_eq_text ▸ hk) cal

end ConLecheX86.Hand.Prove.F5c.ILPX
