import ConLecheX86.Prove.F0.Exits
import ConLecheX86.Check.Statement2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check
open X86WP (XHost)

namespace ConLecheX86.Prove.Exit

/-- An exit's answer is not ACCEPT: the claim holds and the code is below 4. -/
theorem exit_claim (a : CallArgs) {v : BitVec 64} (hv : v = 1#64 ∨ v = 2#64 ∨ v = 3#64) :
    v.toNat < 4 ∧ ClaimAcc a v := by
  refine ⟨by rcases hv with rfl | rfl | rfl <;> decide, fun h => ?_⟩
  rcases hv with rfl | rfl | rfl <;> exact absurd h (by decide)

end ConLecheX86.Prove.Exit
