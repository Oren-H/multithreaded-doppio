module

public import Doppio.Headline.Proof
public import ConLecheX86.Check.TwoStepStatement

open Kraken.X64

/-!
# The theorem about a program file, from the statement about its checker's two calls

`Layer.soundness_of_own` takes the statement about the two calls exactly as the proof about the checker's text has it
(`ConLecheX86/Check/TwoStepStatement.lean`), for any program file that holds the start code and that text (`Layer`): an
ACCEPT means that con-leche's plain checking function accepts the file at con-leche's own prelude and pin list. It gives
`Soundness`, which says the same of the bytes that the process read.
-/

public section

namespace Doppio

open ConLecheX86.Check

/-- **From the statement with con-leche's own prelude and pin list.** -/
theorem Layer.soundness_of_own.{w} {f : File} {code ro : Program} (Λ : Layer f code ro) {digest : Nat}
    (hsha : f.sha256 = digest) (h64 : System.Platform.numBits = 64)
    (h : Strong.TwoStepStatementOf code ro) : Soundness.{w} f digest :=
  Λ.soundness_of hsha h64 h.1.base h.2.1 h.2.2.1 h.2.2.2.1 fun _ hb => hb

end Doppio
