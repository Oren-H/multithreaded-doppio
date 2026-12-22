module

public import Kraken.Mem
public import ConLecheStatement.Heap

@[expose] public section

namespace X86WP.Heap

namespace Heap

end Heap

/-! ## Separation-logic assertions -/

namespace SepProp

/-- Entailment (`P ⊢ Q`). -/
def Entails (P Q : SepProp) : Prop :=
  ∀ h : Heap, P.holds h → Q.holds h

/-- Every heap. -/
def anyHeap : SepProp := ⟨fun _ => True⟩

/-- A fact and the empty heap (`⌜φ⌝`). -/
def pure (φ : Prop) : SepProp := ⟨fun h => h = Heap.empty ∧ φ⟩

/-- Separating implication (`P -∗ Q`). -/
def sepImp (P Q : SepProp) : SepProp :=
  ⟨fun h₁ => ∀ h₂ : Heap, h₁.Disjoint h₂ → P.holds h₂ → Q.holds (h₁.union h₂)⟩

/-- `P` holds no read-only cell (ARM: `SepProp.NoRO`). -/
def NoRO (P : SepProp) : Prop :=
  ∀ h, P.holds h → ∀ a b, h.phys a ≠ some (.ro b)

end SepProp

export SepProp (Satisfies Entails emp anyHeap sepConj sepImp sepExists)

notation:50 m:50 " ⊨ " P:51 => SepProp.Satisfies P m
infix:50 " ⊢ " => SepProp.Entails
notation "⌜" φ "⌝" => SepProp.pure φ
infixr:55 " -∗ " => SepProp.sepImp

/-! ## Points-to assertions (ARM text) -/

/-- 16-bit little-endian points-to (`a ↦₁₆ v`). -/
def pointsTo16 (a : BitVec 64) (v : BitVec 16) : SepProp :=
  pointsTo8 (a + 0#64) (v.extractLsb' 0 8) ∗
  pointsTo8 (a + 1#64) (v.extractLsb' 8 8)

/-- 32-bit little-endian points-to (`a ↦₃₂ v`). -/
def pointsTo32 (a : BitVec 64) (v : BitVec 32) : SepProp :=
  pointsTo8 (a + 0#64) (v.extractLsb' 0 8) ∗
  pointsTo8 (a + 1#64) (v.extractLsb' 8 8) ∗
  pointsTo8 (a + 2#64) (v.extractLsb' 16 8) ∗
  pointsTo8 (a + 3#64) (v.extractLsb' 24 8)

/-- 64-bit little-endian points-to (`a ↦₆₄ v`). -/
def pointsTo64 (a : BitVec 64) (v : BitVec 64) : SepProp :=
  pointsTo8 (a + 0#64) (v.extractLsb' 0 8) ∗
  pointsTo8 (a + 1#64) (v.extractLsb' 8 8) ∗
  pointsTo8 (a + 2#64) (v.extractLsb' 16 8) ∗
  pointsTo8 (a + 3#64) (v.extractLsb' 24 8) ∗
  pointsTo8 (a + 4#64) (v.extractLsb' 32 8) ∗
  pointsTo8 (a + 5#64) (v.extractLsb' 40 8) ∗
  pointsTo8 (a + 6#64) (v.extractLsb' 48 8) ∗
  pointsTo8 (a + 7#64) (v.extractLsb' 56 8)

/-- 128-bit little-endian points-to (`a ↦₁₂₈ v`). -/
def pointsTo128 (a : BitVec 64) (v : BitVec 128) : SepProp :=
  pointsTo64 a (v.extractLsb' 0 64) ∗ pointsTo64 (a + 8#64) (v.extractLsb' 64 64)

/-- Contiguous 64-bit word-list points-to (`a ↦₆₄* ws`). -/
def pointsToWords64 (a : BitVec 64) : List (BitVec 64) → SepProp
  | []      => emp
  | w :: ws => pointsTo64 a w ∗ pointsToWords64 (a + 8#64) ws

infix:70 " ↦₈ " => pointsTo8
infix:70 " ↦ₛ " => pointsToBytes
infix:70 " ↦₁₆ " => pointsTo16
infix:70 " ↦₃₂ " => pointsTo32
infix:70 " ↦₆₄ " => pointsTo64
infix:70 " ↦₁₂₈ " => pointsTo128
infix:70 " ↦₆₄* " => pointsToWords64

/-- 16-bit little-endian read-only points-to (`a ↦₁₆ᵣ v`). -/
def pointsTo16RO (a : BitVec 64) (v : BitVec 16) : SepProp :=
  pointsTo8RO (a + 0#64) (v.extractLsb' 0 8) ∗
  pointsTo8RO (a + 1#64) (v.extractLsb' 8 8)

/-- 32-bit little-endian read-only points-to (`a ↦₃₂ᵣ v`). -/
def pointsTo32RO (a : BitVec 64) (v : BitVec 32) : SepProp :=
  pointsTo8RO (a + 0#64) (v.extractLsb' 0 8) ∗
  pointsTo8RO (a + 1#64) (v.extractLsb' 8 8) ∗
  pointsTo8RO (a + 2#64) (v.extractLsb' 16 8) ∗
  pointsTo8RO (a + 3#64) (v.extractLsb' 24 8)

/-- 64-bit little-endian read-only points-to (`a ↦₆₄ᵣ v`). -/
def pointsTo64RO (a : BitVec 64) (v : BitVec 64) : SepProp :=
  pointsTo8RO (a + 0#64) (v.extractLsb' 0 8) ∗
  pointsTo8RO (a + 1#64) (v.extractLsb' 8 8) ∗
  pointsTo8RO (a + 2#64) (v.extractLsb' 16 8) ∗
  pointsTo8RO (a + 3#64) (v.extractLsb' 24 8) ∗
  pointsTo8RO (a + 4#64) (v.extractLsb' 32 8) ∗
  pointsTo8RO (a + 5#64) (v.extractLsb' 40 8) ∗
  pointsTo8RO (a + 6#64) (v.extractLsb' 48 8) ∗
  pointsTo8RO (a + 7#64) (v.extractLsb' 56 8)

/-- 128-bit little-endian read-only points-to (`a ↦₁₂₈ᵣ v`). -/
def pointsTo128RO (a : BitVec 64) (v : BitVec 128) : SepProp :=
  pointsTo64RO a (v.extractLsb' 0 64) ∗ pointsTo64RO (a + 8#64) (v.extractLsb' 64 64)

/-- Contiguous 64-bit word-list read-only points-to (`a ↦₆₄ᵣ* ws`). -/
def pointsToWords64RO (a : BitVec 64) : List (BitVec 64) → SepProp
  | []      => emp
  | w :: ws => pointsTo64RO a w ∗ pointsToWords64RO (a + 8#64) ws

infix:70 " ↦₈ᵣ " => pointsTo8RO
infix:70 " ↦ᵣ " => pointsToBytesRO
infix:70 " ↦₁₆ᵣ " => pointsTo16RO
infix:70 " ↦₃₂ᵣ " => pointsTo32RO
infix:70 " ↦₆₄ᵣ " => pointsTo64RO
infix:70 " ↦₁₂₈ᵣ " => pointsTo128RO
infix:70 " ↦₆₄ᵣ* " => pointsToWords64RO

/-- Exactly the partial heap `h` (ARM: `Lend.exactly`). -/
def exactly (h : Heap) : SepProp := ⟨fun h' => h' = h⟩

end X86WP.Heap
