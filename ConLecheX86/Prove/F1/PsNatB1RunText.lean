import ConLecheX86.Prove.F1.PsNatB1Run
import ConLecheX86.Prove.F1.PsNatB1Text

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.F1.PsNatB1

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Swar
variable [XHost]
open ConLecheX86.Prove.F1.PsNat (Cut Frame LongRegs NoDigitRegs TestRegs dist pn_end pn_ret entry_n psNatC NatRes
  parse_pos parse_negzero not_isD_of_ult isD_of_ult digits_le_lf digit_val step_val val_lt val_succ first_nd
  isD_ne_lf isD_ne_minus isDigit_of not_isDigit_of)

/-- **`ps_nat`, the pinned text.** The code the reader reads from the pinned text of `ps_nat`
(`ConLecheX86Text/F1LeafB1`),
placed anywhere in any host program, meets `psNatC`: for every cursor `p` and bytes `L` with the line invariant,
every caller's frame and return address, the call either returns with the System V registers kept, memory
unchanged, `rsi`, `rdi`, `r8`-`r11` kept, and `rdx = p + n`, `rax = v` where con-leche's `parseNumber` of the line
reads the natural number `v < 10^19` from its first `n` bytes; or it jumps to a give-up exit with the caller's frame
unchanged. -/
theorem ps_nat_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.ps_nat k) :
    psNatC.Meets 0 (Kraken.Labels.label! "ps_nat") :=
  psNat_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F1.PsNatB1
