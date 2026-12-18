module

public import Kraken.Mem

/-!
# ConLecheStatement.Heap: the memory predicates of the statements

The statements (`ConLecheX86/Check/Statement2.lean`, `ConLecheX86.Check.V2.AcceptStatementOf`) say what
memory looks like at the call and at the return with these definitions: partial byte heaps, separation-logic
assertions over them, the points-to of byte lists, the owned region, and `SepProp.Satisfies`, the one link to
Kraken's memory. They are a module of their own (namespace `X86WP.Heap`) that imports Kraken only, so that the
statements name no constant of a proof library.
-/

@[expose] public section

namespace X86WP.Heap
/-! ## Partial byte-granular heaps -/
/-! A range of addresses, a heap cell, and the heap structure. -/

/-- `a` lies in `[base, base + len)` (wrapping). -/
def InRegion (base : BitVec 64) (len : Nat) (a : BitVec 64) : Prop :=
  (a - base).toNat < len

instance instDecidableInRegion (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    Decidable (InRegion base len a) := inferInstanceAs (Decidable ((a - base).toNat < len))

/-- A cell of a partial heap: exclusive read-write (`rw`) or duplicable read-only (`ro`). -/
inductive HeapCell where
  | rw (b : BitVec 8)
  | ro (b : BitVec 8)
  deriving DecidableEq, Repr, Inhabited

/-- The byte a cell holds. -/
def HeapCell.byte : HeapCell → BitVec 8
  | .rw b => b
  | .ro b => b

/-- A partial byte-granular heap: byte cells at 64-bit addresses and the mapping tokens. -/
@[ext]
structure Heap where
  /-- Byte cells (`rw` or `ro`) at 64-bit addresses. -/
  phys : BitVec 64 → Option HeapCell
  /-- Mapping token: `mapped a = true` says that byte `a` is data memory, owned
      exclusively, independent of a byte cell at `a`. -/
  mapped : BitVec 64 → Bool := fun _ => false

namespace Heap

/-! The empty heap, singletons, disjointness and union; the link to Kraken's memory. -/
/-- The empty partial heap. -/
def empty : Heap := { phys := fun _ => none }

/-- Singleton read-write heap at `a` holding `b`. -/
def singleton (a : BitVec 64) (b : BitVec 8) : Heap :=
  { phys := fun x => if x = a then some (.rw b) else none }

/-- Singleton read-only heap at `a` holding `b`. -/
def singletonRO (a : BitVec 64) (b : BitVec 8) : Heap :=
  { phys := fun x => if x = a then some (.ro b) else none }

/-- Two cells may sit side by side in a union: one is absent, or both are the same read-only byte. -/
def CellDisjoint (c₁ c₂ : Option HeapCell) : Prop :=
  c₁ = none ∨ c₂ = none ∨ ∃ b, c₁ = some (.ro b) ∧ c₂ = some (.ro b)

/-- Two heaps are disjoint when at every address at least one has no cell (or both hold the same
    read-only byte), and their mapping tokens are disjoint. -/
def Disjoint (h₁ h₂ : Heap) : Prop :=
  (∀ a, CellDisjoint (h₁.phys a) (h₂.phys a)) ∧
  (∀ a, h₁.mapped a = false ∨ h₂.mapped a = false)

/-- Left-biased union of two partial heaps (commutative when `h₁.Disjoint h₂`). -/
def union (h₁ h₂ : Heap) : Heap where
  phys a := (h₁.phys a).or (h₂.phys a)
  mapped a := h₁.mapped a || h₂.mapped a

/-- **The one link to Kraken's memory.** Every read-write and every read-only cell of `h` holds its byte in
    the data memory `m`. Nothing is said of the bytes of `m` that `h` has no cell for, and nothing of the
    mapping tokens: Kraken's memory has no mapping state, so `mapped` is a token of the logic only. -/
def KMatches (h : Heap) (m : Mem 64) : Prop :=
  ∀ a c, h.phys a = some c → m.get? a = some (UInt8.ofBitVec c.byte)

end Heap

/-! ## Separation-logic assertions -/
/-- A separation-logic assertion over partial heaps. -/
@[ext]
structure SepProp where
  /-- The heaps the assertion holds of. -/
  holds : Heap → Prop

namespace SepProp

/-! Satisfaction by a memory. -/
/-- Memory `m` satisfies `P` (`m ⊨ P`): some partial heap satisfies `P` and is matched by `m`. -/
def Satisfies (P : SepProp) (m : Mem 64) : Prop :=
  ∃ h : Heap, P.holds h ∧ h.KMatches m

/-! The empty assertion. -/
/-- The empty heap. -/
def emp : SepProp := ⟨fun h => h = Heap.empty⟩

/-! Separating conjunction. -/
/-- Separating conjunction (`P ∗ Q`). -/
def sepConj (P Q : SepProp) : SepProp :=
  ⟨fun h => ∃ h₁ h₂ : Heap, h₁.Disjoint h₂ ∧ h = h₁.union h₂ ∧ P.holds h₁ ∧ Q.holds h₂⟩

/-! Existential quantification. -/
universe u

/-- Existential quantification (`∃∗ x, P x`). -/
def sepExists {α : Sort u} (P : α → SepProp) : SepProp :=
  ⟨fun h => ∃ x : α, (P x).holds h⟩

end SepProp

export SepProp (Satisfies emp sepConj sepExists)

/-! Notation for the separating conjunction. -/
infixr:60 " ∗ " => SepProp.sepConj
/-! Notation for the existential quantification. -/
notation:65 "∃∗ " x ", " P => SepProp.sepExists (fun x => P)
notation:65 "∃∗ " x " : " α ", " P => SepProp.sepExists (fun (x : α) => P)

/-! ## Points-to assertions -/
/-- Single-byte points-to (`a ↦₈ v`). -/
def pointsTo8 (a : BitVec 64) (v : BitVec 8) : SepProp :=
  ⟨fun h => h = Heap.singleton a v⟩

/-- Contiguous byte-list points-to (`a ↦ₛ bs`). -/
def pointsToBytes (a : BitVec 64) : List (BitVec 8) → SepProp
  | []      => emp
  | b :: bs => pointsTo8 a b ∗ pointsToBytes (a + 1#64) bs

/-- Single-byte read-only points-to (`a ↦₈ᵣ v`), duplicable. -/
def pointsTo8RO (a : BitVec 64) (v : BitVec 8) : SepProp :=
  ⟨fun h => h = Heap.singletonRO a v⟩

/-- Contiguous byte-list read-only points-to (`a ↦ᵣ bs`). -/
def pointsToBytesRO (a : BitVec 64) : List (BitVec 8) → SepProp
  | []      => emp
  | b :: bs => pointsTo8RO a b ∗ pointsToBytesRO (a + 1#64) bs

/-! ## Owned regions -/
/-- The partial heap owning `[base, base + len)` read-write with the bytes of `f`. -/
def regionHeap (base : BitVec 64) (len : Nat) (f : BitVec 64 → BitVec 8) : Heap :=
  { phys := fun a => if InRegion base len a then some (.rw (f a)) else none }

/-- Owned read-write bytes `[base, base + len)` matching the bytes of `f`. -/
def regionBlock (base : BitVec 64) (len : Nat) (f : BitVec 64 → BitVec 8) : SepProp :=
  ⟨fun h => h = regionHeap base len f⟩

/-- Owned read-write bytes `[base, base + len)` with any contents. -/
def memRegion (base : BitVec 64) (len : Nat) : SepProp :=
  ∃∗ f : BitVec 64 → BitVec 8, regionBlock base len f

end X86WP.Heap
