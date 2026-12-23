import ConLecheX86.Prove.F5c.Contracts
import X86WP.Heap.Lend

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.Prove.F5c.LPLend

open ConLecheX86.Prove.F5c

/-- A caller's u32 buffer lends as the read-only list. -/
theorem lends_words32 (a : BitVec 64) (cs : List (BitVec 32)) :
    Lends (ConLecheX86.Prove.Store.pointsToWords32 a cs) (ConLecheX86.Prove.F9.pointsToWords32RO a cs) := by
  induction cs generalizing a with
  | nil => exact Lends.emp
  | cons c cs ih => exact Lends.sepConj (Lends.pointsTo32 a c) (ih (a + 4#64))

/-- A list's owned cells lend as its read-only cells. -/
theorem lends_own : ∀ l : ULoc, Lends l.own l.cells
  | .arena _ => Lends.emp
  | .ext _ => Lends.emp
  | .ro a ws _ => Lends.pointsToWords64 a ws
  | .buf a cs => lends_words32 a cs

/-- The owned extra word list and the lists' owned cells lend as `LPLists.cells`. -/
theorem lends_lists (L : LPLists) :
    Lends ((L.xb ↦₆₄* L.xws) ∗ (L.ks.own ∗ L.vs.own)) L.cells :=
  Lends.sepConj (Lends.pointsToWords64 _ _) (Lends.sepConj (lends_own _) (lends_own _))

end ConLecheX86.Prove.F5c.LPLend
