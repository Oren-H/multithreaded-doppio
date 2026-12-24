import ConLecheX86.F2.Prove.Kept.RulePut
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt RdOK WrOK)
open ConLecheX86.Prove.Kit
open ConLecheX86.Prove.Kept (DImg DCells DOK keyW ruleHash slotOf_lt key_regs bv_of_nat rule_off leaf_ret)

namespace ConLecheX86.F2.Prove.Kept

variable [XHost]

omit [XHost] in
/-- The blocks above are the reader's reading of the pinned text. -/
theorem rulePutCode_eq_text : rulePutCode = ConLecheX86.Text.F2.fn.rule_put := by rfl

/-- **`rule_put` meets its contract.** The code the reader reads from the pinned text of `rule_put`, placed
anywhere in any host program, meets `rulePutC`: for every direct-mapped table image `tab` (shape `DOK`, cells
`DCells` at `r14` + 904 / 608 / 616), every node arena `au` (4-byte units) at `r15` and every key `c` (`rdi`), `cj` (`rsi`),
`us` (`rdx`) and body `body` (`rcx`) below `2^32` (unit `c + 4` inside the arena), the call returns with the
System V registers kept, the arena and the caller's frame unchanged, and the table image `ruleNew`: unchanged
when unit `c + 4` is 0, else the key's slot set to the key word `c + 2^32 us` and the value word
`cj + 2^32 body`. -/
theorem rule_put_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.rule_put k) :
    rulePutC.Meets 0 (Kraken.Labels.label! "rule_put") :=
  rulePut_meets_code (rulePutCode_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Kept
