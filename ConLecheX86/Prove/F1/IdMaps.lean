import ConLecheX86.M5.Parse
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Policy

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F1.Apply

/-! ## The id maps -/

/-- The image of one id map: the address of its u32 array and the array's cells over the whole capacity. -/
structure MapImg where
  base : BitVec 64
  cells : List (BitVec 32)

/-- The image of the three id maps: the arrays, the counts (the next id of each kind), the capacity. -/
structure IdImg where
  nm : MapImg
  lv : MapImg
  ex : MapImg
  nn : Nat
  nl : Nat
  ne : Nat
  cap : Nat

/-- The cells of the id maps: seven state words at literal offsets of `S` and the three arrays. -/
def IdCells (S : BitVec 64) (m : IdImg) : SepProp :=
  ((S + 1024#64) ↦₆₄ m.nm.base) ∗ ((S + 1032#64) ↦₆₄ m.lv.base) ∗ ((S + 1040#64) ↦₆₄ m.ex.base) ∗
    ((S + 1048#64) ↦₆₄ BitVec.ofNat 64 m.nn) ∗ ((S + 1056#64) ↦₆₄ BitVec.ofNat 64 m.nl) ∗
    ((S + 1064#64) ↦₆₄ BitVec.ofNat 64 m.ne) ∗ ((S + 1072#64) ↦₆₄ BitVec.ofNat 64 m.cap) ∗
    (m.nm.base ↦₃₂* m.nm.cells) ∗ (m.lv.base ↦₃₂* m.lv.cells) ∗ (m.ex.base ↦₃₂* m.ex.cells)

/-- The equation lemma of `IdCells` is made here, once, so that two modules that unfold `IdCells` can be imported
together (each would otherwise make its own copy of `IdCells.eq_1`). -/
example : True := by have := @IdCells.eq_1; trivial

/-- One map stands for the array `a`: the count `n` is its size, the cells cover the capacity, cell `k` holds the
handle `a[k]`. -/
structure MapOK (a : Array Handle) (m : MapImg) (n cap : Nat) : Prop where
  size : n = a.size
  len : m.cells.length = cap
  le : n ≤ cap
  cell : ∀ k (hk : k < a.size), (m.cells.getD k 0#32).toNat = a[k]

theorem MapOK.lt_cap {a : Array Handle} {m : MapImg} {n cap : Nat} (h : MapOK a m n cap) {k : Nat}
    (hk : k < n) : k < m.cells.length := by
  have := h.le; have := h.len; omega

theorem MapOK.getD_lt {a : Array Handle} {m : MapImg} {n cap : Nat} (h : MapOK a m n cap) {k : Nat}
    (hk : k < a.size) : a[k] < 2 ^ 32 := by
  rw [← h.cell k hk]; exact (m.cells.getD k 0#32).isLt

variable [XHost]

/-- The access facts of the id maps: the three u32 arrays may be written over the capacity. The
seven state words lie in the state block (`StoreAcc`'s `WrOK S 4096`). -/
def IdAcc (m : IdImg) : Prop :=
  WrOK m.nm.base (4 * m.cap) ∧ WrOK m.lv.base (4 * m.cap) ∧ WrOK m.ex.base (4 * m.cap)

end ConLecheX86.Prove.F1.Apply
