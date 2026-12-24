import ConLecheX86.Prove.F7.KEnv
import ConLecheX86.Prove.Store.Acc
import ConLecheX86.M3a.RedBase
import X86WP.Heap.Store
import X86WP.Mech.Contract
import ConLecheX86.Prove.Store.WordsAt

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.Prove.F7

/-- The two 32-bit cell lists are one: the heap layer's and the store layer's `↦₃₂*`. -/
theorem p32_eq (a : BitVec 64) (vs : List (BitVec 32)) :
    X86WP.Heap.pointsToWords32 a vs = ConLecheX86.Prove.Store.pointsToWords32 a vs := by
  induction vs generalizing a with
  | nil => rfl
  | cons v vs ih =>
    show (X86WP.Heap.pointsTo32 a v ∗ X86WP.Heap.pointsToWords32 (a + 4#64) vs) =
      (X86WP.Heap.pointsTo32 a v ∗ ConLecheX86.Prove.Store.pointsToWords32 (a + 4#64) vs)
    rw [ih]

variable (V : KView) [XHost]

end ConLecheX86.Prove.F7
