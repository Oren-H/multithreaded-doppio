import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.F10.HoistKC16

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech
open ConLecheX86.F2.Prove.F10.Prep

namespace ConLecheX86.F2.Prove.F10.HoistC16

open ConLecheX86.F2.Prove.F10.PrepTwinC16 (hoistTC)

set_option maxRecDepth 100000 in
theorem code_eq_text : code = ConLecheX86.Text.Version26.fn.pr_hoist := by rfl

variable [XHost]

/-- **`pr_hoist` meets the keep contract `hoistTC`** (reservation 664: four saves and 632 bytes of locals; it calls
nothing) at every placement of the text's `pr_hoist`: for a store image that stands for an M1 store, DECL records
`all` (at most `2^28` of them in a capacity of at most `2^28`, BLOCK's capacity at most `2^30` words), ORDER naming `M`
of them, the hoist area of `hx ≤ 2^34` bytes zero and the name flags of the records' names, the call returns with the
System V registers kept and ORDER[0, M) holding an order `ord` with
`ofOrder all ord = hoistH st (ofOrder all ORDER[0, M))` (M5's ground hoist), the store, DECL and BLOCK as they were; or
it ends at a give-up (`GiveUpAt`: fewer than five records, an exhausted room or table, more than 15 op records) with
r14, r15, DF and the machine constants as at the call. At the return the hoist area has the base word, the byte length
and the size word it was given (`hiKeep16`). -/
theorem pr_hoist_meetsK {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pr_hoist k) :
    hoistTC.Meets 664 (Kraken.Labels.label! "pr_hoist") :=
  pr_hoist_meets_codeK (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.F10.HoistC16
