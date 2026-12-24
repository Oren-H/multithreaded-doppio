import ConLecheX86.Hand.Prove.F0.FarLayout
import ConLecheX86.Pilot.WordArrays
import ConLecheX86.Prove.F0.LayoutCells
import X86WP.Heap.Store
import X86WP.Heap.Words
import X86WP.Mech.Contract
import X86WP.Mech.Rules

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)

namespace ConLecheX86.Hand.Prove.F1.Far

variable {α : Type} {dec : BitVec 64 → BitVec 64 → Option α} {ws : List (BitVec 64)} {N s : Nat}

/-- **The table that the words stand for.** -/
def slots (dec : BitVec 64 → BitVec 64 → Option α) : List (BitVec 64) → List (Option α)
  | a :: b :: r => dec a b :: slots dec r
  | _ => []

theorem slots_length : ∀ {N : Nat} {ws : List (BitVec 64)}, ws.length = 2 * N → (slots dec ws).length = N
  | 0, [], _ => rfl
  | N + 1, [], h => absurd h (by simp only [List.length_nil]; omega)
  | _, [_], h => absurd h (by simp only [List.length_singleton]; omega)
  | 0, _ :: _ :: _, h => absurd h (by simp only [List.length_cons]; omega)
  | N + 1, _ :: _ :: r, h => by
    simp only [slots, List.length_cons]
    rw [slots_length (N := N) (ws := r) (by simp only [List.length_cons] at h; omega)]

/-- One slot. -/
theorem slots_getD : ∀ {s : Nat} {ws : List (BitVec 64)}, 2 * s + 1 < ws.length → (slots dec ws).getD s none = dec (ws.getD (2 * s) 0#64) (ws.getD (2 * s + 1) 0#64)
  | _, [], h => absurd h (by simp only [List.length_nil]; omega)
  | _, [_], h => absurd h (by simp only [List.length_singleton]; omega)
  | 0, _ :: _ :: _, _ => rfl
  | s + 1, _ :: _ :: r, h => by
    have := slots_getD (s := s) (ws := r) (by simp only [List.length_cons] at h; omega)
    rw [show 2 * (s + 1) = 2 * s + 1 + 1 by omega, show 2 * s + 1 + 1 + 1 = 2 * s + 1 + 1 + 1 from rfl]
    simp only [slots, List.getD_cons_succ]
    exact this

/-- **One slot written.** -/
theorem slots_set (a b : BitVec 64) : ∀ {s : Nat} {ws : List (BitVec 64)}, 2 * s + 1 < ws.length →
    slots dec ((ws.set (2 * s) a).set (2 * s + 1) b) = (slots dec ws).set s (dec a b)
  | _, [], h => absurd h (by simp only [List.length_nil]; omega)
  | _, [_], h => absurd h (by simp only [List.length_singleton]; omega)
  | 0, _ :: _ :: _, _ => rfl
  | s + 1, _ :: _ :: r, h => by
    have := slots_set a b (s := s) (ws := r) (by simp only [List.length_cons] at h; omega)
    rw [show 2 * (s + 1) = 2 * s + 1 + 1 by omega]
    simp only [slots, List.set_cons_succ]
    rw [this]

/-! ## The cells -/

/-- **The cells around slot `s`.** -/
theorem slot_split (a : BitVec 64) (h : 2 * s + 1 < ws.length) :
    (a ↦₆₄* ws) = (a ↦₆₄* ws.take (2 * s)) ∗ ((a + BitVec.ofNat 64 (16 * s)) ↦₆₄ ws.getD (2 * s) 0#64) ∗
      ((a + BitVec.ofNat 64 (16 * s) + 8#64) ↦₆₄ ws.getD (2 * s + 1) 0#64) ∗ ((a + BitVec.ofNat 64 (16 * s) + 16#64) ↦₆₄* ws.drop (2 * s + 2)) := by
  rw [ConLecheX86.WordArrays.words_split a ws (2 * s) (by omega), List.drop_eq_getElem_cons h, pointsToWords64_cons, ConLecheX86.WordArrays.ofNat_mul8,
    show 8 * (2 * s) = 16 * s by omega, List.getD_eq_getElem?_getD (l := ws) (i := 2 * s + 1), List.getElem?_eq_getElem h, Option.getD_some,
    show a + BitVec.ofNat 64 (16 * s) + 8#64 + 8#64 = a + BitVec.ofNat 64 (16 * s) + 16#64 by rw [BitVec.add_assoc]; rfl]

theorem set2_take (v w : BitVec 64) : ((ws.set (2 * s) v).set (2 * s + 1) w).take (2 * s) = ws.take (2 * s) := by
  rw [List.take_set_of_le (by omega), List.take_set_of_le (Nat.le_refl _)]

theorem set2_drop (v w : BitVec 64) : ((ws.set (2 * s) v).set (2 * s + 1) w).drop (2 * s + 2) = ws.drop (2 * s + 2) := by
  rw [List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega)]

/-- **After slot `s` is written.** -/
theorem slot_fold (a v w : BitVec 64) (h : 2 * s + 1 < ws.length) :
    (a ↦₆₄* ws.take (2 * s)) ∗ ((a + BitVec.ofNat 64 (16 * s)) ↦₆₄ v) ∗ ((a + BitVec.ofNat 64 (16 * s) + 8#64) ↦₆₄ w) ∗
      ((a + BitVec.ofNat 64 (16 * s) + 16#64) ↦₆₄* ws.drop (2 * s + 2)) = (a ↦₆₄* (ws.set (2 * s) v).set (2 * s + 1) w) := by
  have hl : 2 * s + 1 < ((ws.set (2 * s) v).set (2 * s + 1) w).length := by rw [List.length_set, List.length_set]; exact h
  rw [slot_split (s := s) a hl, set2_take, set2_drop]
  have e0 : ((ws.set (2 * s) v).set (2 * s + 1) w).getD (2 * s) 0#64 = v := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]; rfl
  have e1 : ((ws.set (2 * s) v).set (2 * s + 1) w).getD (2 * s + 1) 0#64 = w := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [List.length_set]; exact h)]; rfl
  rw [e0, e1]

theorem set2_length (v w : BitVec 64) : ((ws.set (2 * s) v).set (2 * s + 1) w).length = ws.length := by rw [List.length_set, List.length_set]

/-- The access to one slot. -/
theorem slot_wr [XHost] {a : BitVec 64} (h : WrOK a (16 * N)) (hs : s < N) (hN : 16 * N < 2 ^ 64) : WrOK (a + BitVec.ofNat 64 (16 * s)) 16 :=
  h.within (by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega)

/-! ## A slot's number and address in the text -/

/-- The number of a slot: what the mask leaves. -/
theorem slot_index {m : Nat} (hm : m ≤ 63) (r : BitVec 64) : (r &&& BitVec.ofNat 64 (2 ^ m - 1)).toNat = r.toNat % 2 ^ m := by
  have h : 2 ^ m ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) hm
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]

/-- A slot's address. -/
theorem slot_addr (a r : BitVec 64) : r <<< 4 + a = a + BitVec.ofNat 64 (16 * r.toNat) := by
  rw [BitVec.add_comm]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]

/-! ## The reader's words about the list -/

/-- **The list's image**: the words of the state block (the mask, the free room, the base; the near bounds and the counts of the names, the levels and the expressions) and the table's
words. The mark `S_GAPS` is not among them: the appliers own it. -/
structure FarImg where
  mask : BitVec 64
  room : BitVec 64
  base : BitVec 64
  bN : BitVec 64
  bL : BitVec 64
  bE : BitVec 64
  cN : BitVec 64
  cL : BitVec 64
  cE : BitVec 64
  ws : List (BitVec 64)

/-- The words of the state block. -/
def FarImg.words (S : BitVec 64) (F : FarImg) : SepProp :=
  ((S + 3720#64) ↦₆₄ F.mask) ∗ ((S + 3728#64) ↦₆₄ F.room) ∗ ((S + 3736#64) ↦₆₄ F.base) ∗
    ((S + 3776#64) ↦₆₄ F.bN) ∗ ((S + 3784#64) ↦₆₄ F.bL) ∗ ((S + 3792#64) ↦₆₄ F.bE) ∗
    ((S + 3800#64) ↦₆₄ F.cN) ∗ ((S + 3808#64) ↦₆₄ F.cL) ∗ ((S + 3816#64) ↦₆₄ F.cE)

/-- **The list's cells.** -/
def FarCells (S : BitVec 64) (F : FarImg) : SepProp := F.words S ∗ (F.base ↦₆₄* F.ws)

/-- The access to the table. -/
def FarImg.acc [XHost] (F : FarImg) : Prop := WrOK F.base (8 * F.ws.length)

/-- The near bound of a kind (1 names, 2 levels, 3 expressions). -/
def FarImg.bound (F : FarImg) (κ : Nat) : BitVec 64 := if κ = 1 then F.bN else if κ = 2 then F.bL else F.bE

/-- How many far numbers of a kind stand in the list. -/
def FarImg.count (F : FarImg) (κ : Nat) : BitVec 64 := if κ = 1 then F.cN else if κ = 2 then F.cL else F.cE

/-- One entry more of the kind `κ`: its slot `s` written, the kind's count up, the room down. -/
def FarImg.put (F : FarImg) (κ s : Nat) (v w : BitVec 64) : FarImg :=
  { F with
    room := F.room - 1#64
    cN := if κ = 1 then F.cN + 1#64 else F.cN
    cL := if κ = 2 then F.cL + 1#64 else F.cL
    cE := if κ = 3 then F.cE + 1#64 else F.cE
    ws := (F.ws.set (2 * s) v).set (2 * s + 1) w }

/-- The three bounds, taken at the first gap. -/
def FarImg.setBounds (F : FarImg) (bN bL bE : BitVec 64) : FarImg := { F with bN := bN, bL := bL, bE := bE }

end ConLecheX86.Hand.Prove.F1.Far
