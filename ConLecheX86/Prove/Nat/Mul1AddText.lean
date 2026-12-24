import ConLecheX86.Prove.Nat.Mul1Add
import ConLecheX86Text.Nat6

open Kraken.X64

open ConLecheX86 ConLecheX86.Limbs Kraken.X64.Parser X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.Nat.Mul1Add

/-- The hand-written blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Nat6.fn.nat_mul1add := by rfl

variable [XHost]

/-- The code the reader reads from the pinned text of `nat_mul1add` meets `mulIPC` (in place, `po = pa`). -/
theorem nat_mul1add_inplace_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Nat6.fn.nat_mul1add k) :
    mulIPC.Meets 0 (Kraken.Labels.label! "nat_mul1add") :=
  nat_mul1add_inplace_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.Nat.Mul1Add
