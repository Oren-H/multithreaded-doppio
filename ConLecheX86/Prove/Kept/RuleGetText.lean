import ConLecheX86.Prove.Kept.RuleGet
import ConLecheX86Text.F8BMemo1

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt RdOK WrOK)

namespace ConLecheX86.Prove.Kept

variable [XHost]

omit [XHost] in
/-- The blocks above are the reader's reading of the pinned text. -/
theorem ruleGetCode_eq_text : ruleGetCode = ConLecheX86.Text.F8BMemo1.fn.rule_get := by rfl

/-- **`rule_get` meets its contract.** The code the reader reads from the pinned text of `rule_get`, placed
anywhere in any host program, meets `ruleGetC`: for every direct-mapped table image `tab` (shape `DOK`, cells
`DCells` at `r14` + 904 / 608 / 616) and every rule key `c` (`rdi`), `cj` (`rsi`), `us` (`rdx`) below `2^32`,
the call returns with the System V registers kept, `rax` = `ruleRead tab c cj us` (the high half of the value
word of the key's slot when the slot's key word is `c + 2^32 us` and the value word's low half is `cj`, else 0),
the table and the caller's frame unchanged. -/
theorem rule_get_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F8BMemo1.fn.rule_get k) :
    ruleGetC.Meets 0 (Kraken.Labels.label! "rule_get") :=
  ruleGet_meets_code (ruleGetCode_eq_text ▸ hk)

end ConLecheX86.Prove.Kept
