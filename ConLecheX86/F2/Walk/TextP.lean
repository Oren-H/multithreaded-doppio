import ConLecheX86.F2.Walk.Text
import ConLecheX86.F2.Entries.ClCheckPrefix

open Kraken.X64

open X86WP (XInfixAt)

namespace ConLecheX86.F2.Walk

theorem tail_eqP : ConLecheX86.F2.Entries.tail = codeP ++ ConLecheX86.F2.Entries.tail.drop codeP.length := by rfl

variable [X86WP.XHost]

/-- A placement of the file places `cl_parse` at its index. -/
theorem infixP_of_tail {k : Nat} (hk : XInfixAt ConLecheX86.F2.Entries.tail k) : XInfixAt codeP k := by
  rw [tail_eqP] at hk
  exact X86WP.XInfixAt.append_left hk

end ConLecheX86.F2.Walk
