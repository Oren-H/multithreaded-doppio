import X86WP.Heap.Store
import ConLecheX86.Prove.Store.WordsAt

open Kraken.X64

namespace ConLecheX86.Prove.F9.Pin

theorem words32_eq (a : BitVec 64) (vs : List (BitVec 32)) :
    ConLecheX86.Prove.Store.pointsToWords32 a vs = X86WP.Heap.pointsToWords32 a vs := by
  induction vs generalizing a with
  | nil => rfl
  | cons v vs ih =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons, X86WP.Heap.pointsToWords32_cons, ih]

end ConLecheX86.Prove.F9.Pin
