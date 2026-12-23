import ConLecheX86.F2.Compose.Supply.LrSupply
import ConLecheX86.F2.Prove.Walk.GoMeets

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Supply.LrSupply

variable [XHost]

/-- **`inst_rev_go_m` and `inst_rev_range_m` from their text.** -/
theorem walks_of_place {k : Nat} (h : XInfixAt ConLecheX86.Text.Version14.fn.inst_rev_m k) : Walks where
  go cal dd := let ⟨_, _, hkm, hkp⟩ := ConLecheX86.F2.Prove.Walk.go_infix h
    (ConLecheX86.F2.Prove.Walk.go_meets cal hkm hkp dd).1
  range cal g dd := ConLecheX86.F2.Prove.Walk.rangeM_meets_checker2 h cal g dd

end ConLecheX86.F2.Compose.Supply.LrSupply
