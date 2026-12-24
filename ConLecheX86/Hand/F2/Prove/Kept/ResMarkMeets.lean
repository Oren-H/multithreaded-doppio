import ConLecheX86Text.Version37
import ConLecheX86.Hand.F2.Prove.Kept.ResMark.All

open Kraken.X64

open X86WP X86WP.Mech

namespace ConLecheX86.F2.Prove.Kept.Fresh.X

variable [XHost]

/-- The blocks are the text of `res_mark.s`. -/
theorem res_mark_eq_text : ConLecheX86.Hand.F2.Prove.Kept.ResMark.code = ConLecheX86.Text.Version37.fn.res_mark := by rfl

/-- **`res_mark` meets its contract.** The text of `res_mark`, placed anywhere in any host program: from a decoded expression node `h` (`rdi`), the arena's units at `r15` standing for the store with the R set
`vis`, the name test and the literal flags at `r14 + 704`, every run either returns with the System V registers kept, `rax = 1` and the R set that `crGo` gives, or `rax = 0` where `crGo` says no, with some
marks made; or it ends at `cl_exhausted`, below the stack's limit. -/
theorem resMarkX_meets_text {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.res_mark k) : resMarkX.Meets 0 (Kraken.Labels.label! "res_mark") :=
  ConLecheX86.Hand.F2.Prove.Kept.ResMark.res_mark_meets_code (res_mark_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Kept.Fresh.X
