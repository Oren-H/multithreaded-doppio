import ConLecheX86.Prove.Store.GenVarLemmas

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Store.GenVar

namespace ConLecheX86.F2.Prove.Store.KeyLoop

variable {v : Node} {j : Nat} {a b c d m : BitVec 64}

/-- One word by the loop of one word. -/
theorem one (h : KeyRest v j a) (hj : j < (genKeyWords v).length) (hm : m = 11400714819323198485#64) : KeyRest v (j + 1) ((a ^^^ (genKeyWords v).getD j 0#64) * m) := by
  subst hm; exact h.step hj

/-- Four words by the four chains. -/
theorem four (h : KeyRest4 v j a b c d) (hj : j + 4 ≤ (genKeyWords v).length) (hm : m = 11400714819323198485#64) :
    KeyRest4 v (j + 4) ((a ^^^ (genKeyWords v).getD j 0#64) * m) ((b ^^^ (genKeyWords v).getD (j + 1) 0#64) * m) ((c ^^^ (genKeyWords v).getD (j + 2) 0#64) * m)
      ((d ^^^ (genKeyWords v).getD (j + 3) 0#64) * m) := by
  subst hm; exact h.step hj

/-- Behind the last round: the four chains into one. -/
theorem fold (h : KeyRest4 v j a b c d) (hj : (genKeyWords v).length < j + 4) (hm : m = 11400714819323198485#64) :
    KeyRest v j ((((a ^^^ b) * m ^^^ c) * m ^^^ d) * m) := by
  subst hm; exact h.fold hj

end ConLecheX86.F2.Prove.Store.KeyLoop
