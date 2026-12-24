import ConLecheX86.M3k.Model
import ConLecheX86.Prove.F0.LayoutCells
import X86WP.Heap.Store
import X86WP.Heap.Words

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model

namespace ConLecheX86.Hand.Kept.FrRk

/-- **What a place's two words say.** -/
def RkAt (k v : BitVec 64) : Option RkSlot → Prop
  | none => k = 0#64
  | some (.rule r c b nf na) => 0 < r ∧ r < 2 ^ 32 ∧ 0 < c ∧ c < 2 ^ 32 ∧ b < 2 ^ 32 ∧ nf < 2 ^ 16 ∧ na < 2 ^ 16 ∧ k.toNat = r + c * 2 ^ 32 ∧
      v.toNat = b + nf * 2 ^ 32 + na * 2 ^ 48 ∧ nf ≤ na
  | some (RkSlot.short r) => 0 < r ∧ r < 2 ^ 32 ∧ k.toNat = r

/-- The number of places, and the table's words of eight bytes. -/
@[irreducible] def PLACES : Nat := 65536
theorem PLACES_eq : PLACES = 65536 := by unfold PLACES; rfl
@[irreducible] def RK_WORDS : Nat := 131072
theorem RK_WORDS_eq : RK_WORDS = 131072 := by unfold RK_WORDS; rfl

/-- **The words stand for the map `g`.** -/
structure RkTab (g : Nat → Option RkSlot) (ws : List (BitVec 64)) : Prop where
  len : ws.length = RK_WORDS
  slot : ∀ p, p < PLACES → RkAt (ws.getD (2 * p) 0#64) (ws.getD (2 * p + 1) 0#64) (g p)

/-- **The key's comparison for a rule**: the place holds the rule of this node and this constructor. -/
theorem RkAt.rule_iff {k v : BitVec 64} {o : Option RkSlot} (h : RkAt k v o) {r c : Nat} (hr : 0 < r) (hr2 : r < 2 ^ 32) (hc : 0 < c) :
    k.toNat = r + c * 2 ^ 32 ↔ ∃ b nf na, o = some (.rule r c b nf na) := by
  constructor
  · intro hk
    cases o with
    | none => rw [show k = 0#64 from h] at hk; simp at hk; omega
    | some s =>
      cases s with
      | rule r' c' b nf na =>
        obtain ⟨-, h1, -, -, -, -, -, h2, -⟩ := h
        rw [h2] at hk
        obtain ⟨rfl, rfl⟩ : r' = r ∧ c' = c := by omega
        exact ⟨b, nf, na, rfl⟩
      | short r' =>
        obtain ⟨-, h1, h2⟩ := h
        rw [h2] at hk; omega
  · rintro ⟨b, nf, na, rfl⟩
    exact h.2.2.2.2.2.2.2.1

/-- **The key's comparison for the short way.** -/
theorem RkAt.short_iff {k v : BitVec 64} {o : Option RkSlot} (h : RkAt k v o) {r : Nat} (hr : 0 < r) (hr2 : r < 2 ^ 32) :
    k.toNat = r ↔ o = some (RkSlot.short r) := by
  constructor
  · intro hk
    cases o with
    | none => rw [show k = 0#64 from h] at hk; simp at hk; omega
    | some s =>
      cases s with
      | rule r' c' b nf na =>
        obtain ⟨-, h1, h3, -, -, -, -, h2, -⟩ := h
        rw [h2] at hk; omega
      | short r' =>
        rw [h.2.2] at hk; rw [hk]
  · rintro rfl
    exact h.2.2

/-- A kept rule has no more fields than arguments. -/
theorem RkAt.le {k v : BitVec 64} {r c b nf na : Nat} (h : RkAt k v (some (.rule r c b nf na))) : nf ≤ na := h.2.2.2.2.2.2.2.2.2

/-- The parts of a rule's value. -/
theorem RkAt.value {k v : BitVec 64} {r c b nf na : Nat} (h : RkAt k v (some (.rule r c b nf na))) :
    v.toNat % 2 ^ 32 = b ∧ v.toNat / 2 ^ 32 % 2 ^ 16 = nf ∧ v.toNat / 2 ^ 48 = na := by
  obtain ⟨-, -, -, -, h1, h2, h3, -, h4⟩ := h
  omega

/-- The map at the same places. -/
theorem RkTab.congr {g g' : Nat → Option RkSlot} {ws : List (BitVec 64)} (h : RkTab g ws) (hg : ∀ p, p < PLACES → g' p = g p) : RkTab g' ws :=
  ⟨h.len, fun p hp => by rw [hg p hp]; exact h.slot p hp⟩

/-- **One place written.** -/
theorem RkTab.put {g : Nat → Option RkSlot} {ws : List (BitVec 64)} (h : RkTab g ws) {p : Nat} (hp : p < PLACES) {k v : BitVec 64} {s : RkSlot}
    (hs : RkAt k v (some s)) : RkTab (fun q => if q = p then some s else g q) ((ws.set (2 * p) k).set (2 * p + 1) v) where
  len := by rw [List.length_set, List.length_set]; exact h.len
  slot q hq := by
    have hl := h.len
    rw [RK_WORDS_eq] at hl
    rw [PLACES_eq] at hp hq
    have hne : ∀ j, j ≠ 2 * p → j ≠ 2 * p + 1 → ((ws.set (2 * p) k).set (2 * p + 1) v).getD j 0#64 = ws.getD j 0#64 := fun j h1 h2 => by
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    by_cases he : q = p
    · subst he
      have e1 : ((ws.set (2 * q) k).set (2 * q + 1) v).getD (2 * q) 0#64 = k := by
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]; rfl
      have e2 : ((ws.set (2 * q) k).set (2 * q + 1) v).getD (2 * q + 1) 0#64 = v := by
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_set_self (by rw [List.length_set]; omega)]; rfl
      simp only [ite_true, e1, e2]; exact hs
    · simp only [he, ite_false]
      rw [hne _ (by omega) (by omega), hne _ (by omega) (by omega)]
      exact h.slot q (by rw [PLACES_eq]; exact hq)

/-- **The empty table**: every word 0. -/
theorem RkTab.empty : RkTab (fun _ => none) (List.replicate RK_WORDS 0#64) where
  len := List.length_replicate ..
  slot p _ := by
    show (List.replicate RK_WORDS 0#64).getD (2 * p) 0#64 = 0#64
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl

/-- The table's place from the state block on. -/
def W_RK : Nat := 56623104

end ConLecheX86.Hand.Kept.FrRk
