import ConLecheX86.Prove.F5.InstList
import ConLecheX86Text.F2

open Kraken.X64

open X86WP X86WP.Mech X86WP.Loop

namespace ConLecheX86.F2.Prove.F5.InstList

theorem code_eq_text : ConLecheX86.Prove.F5.InstList.code = ConLecheX86.Text.F2.fn.inst_list := by rfl

variable [XHost]

/-- The same without the bound on `d` (the jump splits off no stack). -/
theorem inst_list_meets_any {α : Type} {c : Contract α} {d : Nat} {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.inst_list k)
    (hc : c.Meets d (Kraken.Labels.label! "inst_rev_range_m")) :
    c.Meets d (Kraken.Labels.label! "inst_list") :=
  ConLecheX86.Prove.F5.InstList.tail_meets_any (code_eq_text ▸ hk) hc

end ConLecheX86.F2.Prove.F5.InstList
