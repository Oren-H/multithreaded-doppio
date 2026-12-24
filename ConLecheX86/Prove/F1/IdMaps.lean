import ConLecheX86.M5.Parse
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.F2.Prove.F1.MaskImg
import X86WP.Policy

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.Masks (NTab packs)

namespace ConLecheX86.Prove.F1.Apply

/-! ## The id maps -/

/-- The image of one id map: the address of its u32 array and the array's cells over the whole capacity. -/
structure MapImg where
  base : BitVec 64
  cells : List (BitVec 32)

/-- The image of the three id maps: the arrays, the counts (the next id of each kind), the capacity; the masks of the expressions, those of the levels, the table of the level
names. -/
structure IdImg where
  nm : MapImg
  lv : MapImg
  ex : MapImg
  nn : Nat
  nl : Nat
  ne : Nat
  cap : Nat
  exm : List (BitVec 32)
  lvm : List (BitVec 32)
  tab : NTab
  xl : Nat

/-- **Where the expressions' masks begin**: `4 * 134217200` bytes below the base `e` of the expressions' map. The number is a little below `2 ^ 27`, so that a mask and its expression's place
are not a power of two apart. -/
def xmB (e : BitVec 64) : BitVec 64 := e - 536868800#64

example : True := by have := @xmB.eq_1; trivial

/-- **Where the levels' masks begin.** -/
def lmB (S : BitVec 64) : BitVec 64 := S + 57741376#64

example : True := by have := @lmB.eq_1; trivial

def MaskCells (S e : BitVec 64) (xm lm : List (BitVec 32)) (T : NTab) (xl : Nat) : SepProp :=
  (xmB e ↦₃₂* xm) ∗ (lmB S ↦₃₂* lm) ∗ ((S + 4036#64) ↦₃₂ BitVec.ofNat 32 T.n) ∗ ((S + 3133440#64) ↦₆₄* packs T.keys T.bits) ∗
    ((S + 4048#64) ↦₆₄ BitVec.ofNat 64 xl)

example : True := by have := @MaskCells.eq_1; trivial

def MaskScr (S : BitVec 64) : SepProp := memRegion (S + 4032#64) 4 ∗ memRegion (S + 4040#64) 8

example : True := by have := @MaskScr.eq_1; trivial

/-- The cells of the id maps: seven state words at literal offsets of `S` and the three arrays. -/
def IdCells (S : BitVec 64) (m : IdImg) : SepProp :=
  ((S + 1024#64) ↦₆₄ m.nm.base) ∗ ((S + 1032#64) ↦₆₄ m.lv.base) ∗ ((S + 1040#64) ↦₆₄ m.ex.base) ∗
    ((S + 1048#64) ↦₆₄ BitVec.ofNat 64 m.nn) ∗ ((S + 1056#64) ↦₆₄ BitVec.ofNat 64 m.nl) ∗
    ((S + 1064#64) ↦₆₄ BitVec.ofNat 64 m.ne) ∗ ((S + 1072#64) ↦₆₄ BitVec.ofNat 64 m.cap) ∗
    (m.nm.base ↦₃₂* m.nm.cells) ∗ (m.lv.base ↦₃₂* m.lv.cells) ∗ (m.ex.base ↦₃₂* m.ex.cells) ∗
    MaskCells S m.ex.base m.exm m.lvm m.tab m.xl

/-- The equation lemma of `IdCells` is made here, once, so that two modules that unfold `IdCells` can be imported
together (each would otherwise make its own copy of `IdCells.eq_1`). -/
example : True := by have := @IdCells.eq_1; trivial

/-- **The maps' lengths**: the names' and the expressions' arrays have `cap + xl` words, the levels' has `cap`: the `xl` masks of the expressions stand on its last words. -/
structure Rooms (m : IdImg) : Prop where
  nm : m.nm.cells.length = m.cap + m.xl
  lv : m.lv.cells.length = m.cap
  ex : m.ex.cells.length = m.cap + m.xl
  le : m.cap + m.xl ≤ 2 ^ 32
  two : m.xl = 0 ∨ m.xl = 134217200

/-- A word written leaves the lengths: in the names' map, the levels', the expressions'. -/
theorem Rooms.setN {m : IdImg} (h : Rooms m) (i : Nat) (v : BitVec 32) (n : Nat) : Rooms { m with nm := ⟨m.nm.base, m.nm.cells.set i v⟩, nn := n } :=
  ⟨by rw [List.length_set]; exact h.nm, h.lv, h.ex, h.le, h.two⟩

theorem Rooms.setL {m : IdImg} (h : Rooms m) (i : Nat) (v : BitVec 32) (n : Nat) (l : List (BitVec 32)) :
    Rooms { m with lv := ⟨m.lv.base, m.lv.cells.set i v⟩, nl := n, lvm := l } :=
  ⟨h.nm, by rw [List.length_set]; exact h.lv, h.ex, h.le, h.two⟩

theorem Rooms.setE {m : IdImg} (h : Rooms m) (i : Nat) (v : BitVec 32) (n : Nat) (l : List (BitVec 32)) :
    Rooms { m with ex := ⟨m.ex.base, m.ex.cells.set i v⟩, ne := n, exm := l } :=
  ⟨h.nm, h.lv, by rw [List.length_set]; exact h.ex, h.le, h.two⟩

/-- One map stands for the array `a`: the count `n` is its size, the cells reach at least to the capacity, cell `k` holds the
handle `a[k]`, and the cells from the count on are 0 (an id that nothing has bound). -/
structure MapOK (a : Array Handle) (m : MapImg) (n cap : Nat) : Prop where
  size : n = a.size
  len : cap ≤ m.cells.length
  le : n ≤ cap
  cell : ∀ k (hk : k < a.size), (m.cells.getD k 0#32).toNat = a[k]
  zero : ∀ k, n ≤ k → m.cells.getD k 0#32 = 0#32

theorem MapOK.getD_lt {a : Array Handle} {m : MapImg} {n cap : Nat} (h : MapOK a m n cap) {k : Nat}
    (hk : k < a.size) : a[k] < 2 ^ 32 := by
  rw [← h.cell k hk]; exact (m.cells.getD k 0#32).isLt

/-- **The masks of the expressions are taken away**: the levels' list has its tail back, zeros, and an id may be any below the maps' whole length. At `xl = 0` this is the image itself. -/
def offIds (m : IdImg) : IdImg :=
  { m with cap := m.cap + m.xl, xl := 0, exm := [], lv := { m.lv with cells := m.lv.cells ++ List.replicate m.xl 0#32 } }

theorem offIds_zero {m : IdImg} (h : m.xl = 0) (hx : m.exm.length = m.xl) : offIds m = m := by
  obtain ⟨nm, ⟨lb, lc⟩, ex, nn, nl, ne, cap, exm, lvm, tab, xl⟩ := m
  cases h
  obtain rfl := List.eq_nil_of_length_eq_zero hx
  simp only [offIds, List.replicate_zero, List.append_nil, Nat.add_zero]

/-- With the masks taken away all three maps end at the capacity. -/
theorem Rooms.off {m : IdImg} (h : Rooms m) : Rooms (offIds m) :=
  ⟨h.nm, by show (m.lv.cells ++ List.replicate m.xl 0#32).length = m.cap + m.xl; rw [List.length_append, List.length_replicate, h.lv], h.ex, h.le, .inl rfl⟩

/-- **The two words during a reading**: they are what they were, or the masks have been taken away. -/
def XlKeep (a b : IdImg) : Prop := (b.xl = a.xl ∧ b.cap = a.cap) ∨ (b.xl = 0 ∧ b.cap = a.cap + a.xl)

theorem XlKeep.same {a b : IdImg} (h1 : b.xl = a.xl) (h2 : b.cap = a.cap) : XlKeep a b := .inl ⟨h1, h2⟩

theorem XlKeep.refl (a : IdImg) : XlKeep a a := .inl ⟨rfl, rfl⟩

theorem XlKeep.off (a : IdImg) : XlKeep a (offIds a) := .inr ⟨rfl, rfl⟩

theorem XlKeep.trans {a b c : IdImg} (h1 : XlKeep a b) (h2 : XlKeep b c) : XlKeep a c := by
  unfold XlKeep at *; omega

/-- The maps' whole length never changes. -/
theorem XlKeep.places {a b : IdImg} (h : XlKeep a b) : b.cap + b.xl = a.cap + a.xl := by
  unfold XlKeep at h; omega

theorem XlKeep.cap_le {a b : IdImg} (h : XlKeep a b) : a.cap ≤ b.cap := by
  unfold XlKeep at h; omega

/-- As many masks as before, or none. -/
theorem XlKeep.sw {a b : IdImg} (h : XlKeep a b) : b.xl = a.xl ∨ b.xl = 0 := by
  unfold XlKeep at h; omega

theorem XlKeep.xl_le {a b : IdImg} (h : XlKeep a b) : b.xl ≤ a.xl := by
  unfold XlKeep at h; omega

variable [XHost]

/-- What taking the masks away asks: where there are masks, they begin where the levels' list ends, and each map may be written over all its `cap + xl` places. -/
def OffAcc (m : IdImg) : Prop :=
  m.xl ≠ 0 → xmB m.ex.base = m.lv.base + BitVec.ofNat 64 (4 * m.cap) ∧
    WrOK m.nm.base (4 * (m.cap + m.xl)) ∧ WrOK m.lv.base (4 * (m.cap + m.xl)) ∧ WrOK m.ex.base (4 * (m.cap + m.xl))

/-- The access facts of the id maps: the three u32 arrays may be written over the capacity, and the expressions' masks in front of the third; and `OffAcc`. The
state words lie in the state block (`StoreAcc`'s `WrOK S 4096`); the names' table and the levels' masks: `NamAcc`. -/
def IdAcc (m : IdImg) : Prop :=
  WrOK m.nm.base (4 * m.cap) ∧ WrOK m.lv.base (4 * m.cap) ∧ WrOK m.ex.base (4 * m.cap) ∧ WrOK (xmB m.ex.base) (4 * m.xl) ∧ OffAcc m

theorem IdAcc.nm {m : IdImg} (h : IdAcc m) : WrOK m.nm.base (4 * m.cap) := h.1
theorem IdAcc.lv {m : IdImg} (h : IdAcc m) : WrOK m.lv.base (4 * m.cap) := h.2.1
theorem IdAcc.ex {m : IdImg} (h : IdAcc m) : WrOK m.ex.base (4 * m.cap) := h.2.2.1
theorem IdAcc.xm {m : IdImg} (h : IdAcc m) : WrOK (xmB m.ex.base) (4 * m.xl) := h.2.2.2.1
theorem IdAcc.off {m : IdImg} (h : IdAcc m) : OffAcc m := h.2.2.2.2

/-- The access to the names' table and to the levels' masks. -/
def NamAcc (S : BitVec 64) : Prop := WrOK (S + 3133440#64) 2048 ∧ WrOK (lmB S) (4 * 2 ^ 17)

end ConLecheX86.Prove.F1.Apply
