import ConLecheX86.Prove.F11.NestState.KeyIn
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie
import ConLecheX86.Prove.F11.NestState.CodeText

open Kraken.X64

open X86WP

namespace ConLecheX86.F2.Prove.F11.NestSt

variable [XHost]

omit [XHost] in
theorem code_eq_f2 : ConLecheX86.Prove.F11.NestState.Code.code = ConLecheX86.Text.F2.fn.ib_nest_state := by
  rw [ConLecheX86.Prove.F11.NestState.Code.code_eq_text, ← ConLecheX86.Compose.CutTieC3.F11Nest1_ib_nest_state_c3,
    ConLecheX86.F2.Tie.Checker5_ib_nest_state_f2]

theorem ib_key_in_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_state k) :
    ConLecheX86.Prove.F11.NestSt.keyInC.Meets 0 (Kraken.Labels.label! "ib_key_in") :=
  ConLecheX86.Prove.F11.NestSt.ib_key_in_meets (k := k) (code_eq_f2 ▸ hk)

end ConLecheX86.F2.Prove.F11.NestSt
