import ConLecheX86.F2.Prove.Kept.PairHomeC
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Hand.Prove.F0.Pair2Layout

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Prove.Kept.PairHome (HImg HCells HRel hBound hLg)

namespace ConLecheX86.Hand.Kept.FrHome

abbrev Img := HImg

instance : Inhabited HImg := ⟨⟨0#64, [], 0, 0⟩⟩

/-- Its cells at the state block `S`. -/
def cells (S : BitVec 64) (h : Img) : SepProp := HCells S h

theorem cells_noro (S : BitVec 64) (h : Img) : (cells S h).NoRO :=
  NoRO.sepConj (NoRO.pointsTo32 _ _) (NoRO.sepConj (NoRO.pointsTo32 _ _) (NoRO.sepConj (NoRO.pointsTo64 _ _) (NoRO.pointsToWords64 _ _)))

/-- What a knot call keeps: the place. -/
def Same (a b : Img) : Prop := b.base = a.base ∧ b.ws.length = a.ws.length

theorem Same.refl (h : Img) : Same h h := ⟨rfl, rfl⟩

theorem Same.trans {a b c : Img} (h1 : Same a b) (h2 : Same b c) : Same a c := ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-- The area's words: two for each of its places. -/
@[irreducible] def HOME_WORDS : Nat := 2 * 2 ^ 24

theorem HOME_WORDS_eq : HOME_WORDS = 2 * 2 ^ hLg := by unfold HOME_WORDS hLg; rfl

/-- They are the area's bytes. -/
theorem home_bytes : ConLecheX86.Hand.Prove.F0.Pair2Layout.C_PAIR2_BYTES = 8 * HOME_WORDS := by rw [HOME_WORDS_eq]; decide

def NUM_LIMIT : Nat := 2147483648

/-- The entry's image at the area's base `b`: zero words, the number 1, the whole room. -/
def entry (b : BitVec 64) : Img := ⟨b, List.replicate HOME_WORDS 0#64, 1, hBound⟩

/-- The three words that the entry writes. -/
def entryExtra (S b : BitVec 64) : SepProp := ((S + 3856#64) ↦₃₂ BitVec.ofNat 32 hBound) ∗ ((S + 3860#64) ↦₃₂ 1#32) ∗ ((S + 3864#64) ↦₆₄ b)

/-- They and the zero area are the image's cells. -/
theorem cells_entry (S b : BitVec 64) : (b ↦₆₄* List.replicate HOME_WORDS 0#64) ∗ entryExtra S b ⊢ cells S (entry b) ∗ anyHeap := by
  have he : cells S (entry b) = (b ↦₆₄* List.replicate HOME_WORDS 0#64) ∗ entryExtra S b := by
    show ((S + 3856#64) ↦₃₂ BitVec.ofNat 32 hBound) ∗ ((S + 3860#64) ↦₃₂ BitVec.ofNat 32 1) ∗ ((S + 3864#64) ↦₆₄ b) ∗ (b ↦₆₄* List.replicate HOME_WORDS 0#64) =
      (b ↦₆₄* List.replicate HOME_WORDS 0#64) ∗ ((S + 3856#64) ↦₃₂ BitVec.ofNat 32 hBound) ∗ ((S + 3860#64) ↦₃₂ 1#32) ∗ ((S + 3864#64) ↦₆₄ b)
    ac_rfl
  rw [he]
  exact entails_trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right (entails_anyHeap _))

/-- **At the entry it holds the empty map.** -/
theorem entry_rel {b : BitVec 64} (hb : b.toNat + 8 * HOME_WORDS < 2 ^ 64) : HRel (entry b) (∅ : Std.HashMap ConLecheX86.F2.Prove.Kept.PairHome.Key Bool) where
  len := List.length_replicate.trans HOME_WORDS_eq
  wrap := by show b.toNat + 8 * (List.replicate HOME_WORDS 0#64).length < 2 ^ 64; rw [List.length_replicate]; exact hb
  num_pos := Nat.le_refl 1
  num_lt := by show 1 < 2 ^ 32; decide
  stamps := ConLecheX86.F2.Prove.Kept.PairHome.StampLe.zero 1 _
  byte := ConLecheX86.F2.Prove.Kept.PairHome.ByteLe.zero _
  keep := ConLecheX86.F2.Prove.Kept.PairHome.rel_rise (lg := hLg) (g := 0) (List.length_replicate.trans HOME_WORDS_eq) (ConLecheX86.F2.Prove.Kept.PairHome.StampLe.zero 0 _) Nat.one_pos
  room := by show hBound + (∅ : Std.HashMap ConLecheX86.F2.Prove.Kept.PairHome.Key Bool).size = hBound; rw [Std.HashMap.size_empty]; rfl

variable [XHost]

/-- Its access facts: the area is writable. -/
def Acc (_S : BitVec 64) (h : Img) : Prop := WrOK h.base (8 * h.ws.length)

theorem Acc.same {S : BitVec 64} {a b : Img} (hs : Same a b) (h : Acc S a) : Acc S b := by
  unfold Acc; rw [hs.1, hs.2]; exact h

theorem Acc.entry {S b : BitVec 64} (hw : WrOK b (8 * HOME_WORDS)) : Acc S (entry b) := by
  show WrOK b (8 * (List.replicate HOME_WORDS 0#64).length)
  rw [List.length_replicate]; exact hw

end ConLecheX86.Hand.Kept.FrHome
