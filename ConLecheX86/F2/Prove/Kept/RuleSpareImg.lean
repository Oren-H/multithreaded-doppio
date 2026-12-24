import ConLecheX86.Prove.Kept.Direct
import ConLecheX86.M3k.RuleSpare
import ConLecheX86.Pilot.WordArrays

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.Kept (DImg)
open ConLecheX86.Model.RuleSpare (next start)

namespace ConLecheX86.F2.Prove.Kept.Spare

def SpOK (t : DImg) : Prop := t.ws.length = 65536

def SpCells (S : BitVec 64) (t : DImg) : SepProp := (S + 56098816#64) ↦₆₄* t.ws

def spFind (t : DImg) (k : BitVec 64) (cj : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, p => if t.w0 p = 0#64 then 0 else if t.w0 p = k ∧ (t.w1 p).toNat % 2 ^ 32 = cj then (t.w1 p).toNat / 2 ^ 32 else spFind t k cj n (next p)

def spKeep (t : DImg) (a b : BitVec 64) : Nat → Nat → Option DImg
  | 0, _ => none
  | n + 1, p => if t.w0 p = 0#64 then some (t.put p a b) else if t.w0 p = a ∧ (t.w1 p).toNat % 2 ^ 32 = b.toNat % 2 ^ 32 then some t else spKeep t a b n (next p)

theorem nat_and_240 (x : Nat) : x &&& 240 = x / 16 % 16 * 16 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (240 : Nat) = (2 ^ 4 - 1) * 2 ^ 4 from rfl, show (16 : Nat) = 2 ^ 4 from rfl]
  simp only [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : 4 ≤ i
  · simp only [h, decide_true, Bool.true_and, show i - 4 + 4 = i by lia]
    exact Bool.and_comm _ _
  · simp [h]

theorem nat_and_places (x : Nat) : x &&& 524272 = x / 16 % 32768 * 16 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (524272 : Nat) = (2 ^ 15 - 1) * 2 ^ 4 from rfl, show (32768 : Nat) = 2 ^ 15 from rfl, show (16 : Nat) = 2 ^ 4 from rfl]
  simp only [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : 4 ≤ i
  · simp only [h, decide_true, Bool.true_and, show i - 4 + 4 = i by lia]
    exact Bool.and_comm _ _
  · simp [h]

theorem nat_and_group {x : Nat} (hx : x < 2 ^ 64) : x &&& 18446744073709551360 = x / 256 * 256 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (18446744073709551360 : Nat) = (2 ^ 56 - 1) * 2 ^ 8 from rfl, show (256 : Nat) = 2 ^ 8 from rfl]
  simp only [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases h : 8 ≤ i
  · simp only [h, decide_true, Bool.true_and, show i - 8 + 8 = i by lia]
    by_cases h' : i - 8 < 56
    · simp [h']
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by lia)))]; simp
  · simp [h]

theorem start_bv {X : BitVec 64} {i : Nat} (h : X.toNat = 16 * i) :
    BitVec.setWidth 64 (BitVec.setWidth 32 X &&& 524272#32) = BitVec.ofNat 64 (16 * start i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show 524272 % 2 ^ 32 = 524272 from rfl, nat_and_places, h]
  unfold start
  lia

theorem next_bv {p : Nat} (h : p < 32768) :
    BitVec.ofNat 64 (16 * p) &&& 18446744073709551360#64 ||| BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (16 * p) + 16#64) &&& 240#32) = BitVec.ofNat 64 (16 * next p) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [show 18446744073709551360 % 2 ^ 64 = 18446744073709551360 from rfl, show 240 % 2 ^ 32 = 240 from rfl, nat_and_group (Nat.mod_lt _ (by decide)), nat_and_240]
  have e1 : 16 * p % 2 ^ 64 / 256 * 256 = 2 ^ 8 * (p / 16) := by lia
  have e2 : (16 * p % 2 ^ 64 + 16 % 2 ^ 64) % 2 ^ 64 % 2 ^ 32 / 16 % 16 * 16 % 2 ^ 64 = (p + 1) % 16 * 16 := by lia
  rw [e1, e2, ← Nat.two_pow_add_eq_or_of_lt (by lia)]
  unfold next
  lia

theorem left_bv {n : Nat} (h0 : 0 < n) (h : n ≤ 16) : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n) - 1#32) = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

theorem left_one {n : Nat} (h : n ≤ 16) : BitVec.setWidth 32 (BitVec.ofNat 64 n) = 1#32 ↔ n = 1 := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    lia
  · rintro rfl; rfl

def SpRest (S : BitVec 64) (p : Nat) (t : DImg) : SepProp :=
  ((S + 56098816#64) ↦₆₄* t.ws.take (2 * p)) ∗ ((S + BitVec.ofNat 64 (16 * p) + 56098832#64) ↦₆₄* t.ws.drop (2 * p + 2))

theorem spRest_put (S : BitVec 64) (p : Nat) (a b : BitVec 64) (t : DImg) : SpRest S p (t.put p a b) = SpRest S p t := by
  unfold SpRest DImg.put
  rw [List.take_set_of_le (by lia), List.take_set_of_le (Nat.le_refl _), List.drop_set_of_lt (by lia), List.drop_set_of_lt (by lia)]

theorem sp_words (S : BitVec 64) {p : Nat} {t : DImg} (ht : SpOK t) (hp : p < 32768) :
    SpCells S t = (((S + BitVec.ofNat 64 (16 * p) + 56098816#64) ↦₆₄ t.w0 p) ∗ ((S + BitVec.ofNat 64 (16 * p) + 56098824#64) ↦₆₄ t.w1 p) ∗ SpRest S p t) := by
  have hl : 2 * p + 1 < t.ws.length := by rw [ht]; lia
  unfold SpCells SpRest DImg.w0 DImg.w1
  rw [ConLecheX86.WordArrays.words_split _ t.ws (2 * p) (by lia), List.drop_eq_getElem_cons (show 2 * p + 1 < t.ws.length from hl), pointsToWords64_cons,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  have e0 : S + 56098816#64 + BitVec.ofNat 64 (2 * p) * 8#64 = S + BitVec.ofNat 64 (16 * p) + 56098816#64 := by
    rw [show BitVec.ofNat 64 (2 * p) * 8#64 = BitVec.ofNat 64 (16 * p) from by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; lia]
    ac_rfl
  have e1 : S + BitVec.ofNat 64 (16 * p) + 56098816#64 + 8#64 = S + BitVec.ofNat 64 (16 * p) + 56098824#64 := by rw [BitVec.add_assoc]; rfl
  have e2 : S + BitVec.ofNat 64 (16 * p) + 56098824#64 + 8#64 = S + BitVec.ofNat 64 (16 * p) + 56098832#64 := by rw [BitVec.add_assoc]; rfl
  rw [e0, e1, e2, show 2 * p + 1 + 1 = 2 * p + 2 from rfl]
  simp only [Option.getD_some]
  ac_rfl

def TabRest (t : DImg) (i : Nat) : SepProp :=
  (t.base ↦₆₄* t.ws.take (2 * i)) ∗ ((t.base + BitVec.ofNat 64 (16 * i) + 16#64) ↦₆₄* t.ws.drop (2 * i + 2))

theorem tabRest_put (i : Nat) (a b : BitVec 64) (t : DImg) : TabRest (t.put i a b) i = TabRest t i := by
  unfold TabRest DImg.put
  rw [List.take_set_of_le (by lia), List.take_set_of_le (Nat.le_refl _), List.drop_set_of_lt (by lia), List.drop_set_of_lt (by lia)]

theorem tab_words {t : DImg} {i : Nat} (hl : 2 * i + 1 < t.ws.length) :
    (t.base ↦₆₄* t.ws) = (((t.base + BitVec.ofNat 64 (16 * i)) ↦₆₄ t.w0 i) ∗ ((t.base + BitVec.ofNat 64 (16 * i) + 8#64) ↦₆₄ t.w1 i) ∗ TabRest t i) := by
  unfold TabRest DImg.w0 DImg.w1
  rw [ConLecheX86.WordArrays.words_split _ t.ws (2 * i) (by lia), List.drop_eq_getElem_cons hl, pointsToWords64_cons,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  have e0 : BitVec.ofNat 64 (2 * i) * 8#64 = BitVec.ofNat 64 (16 * i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
  have e2 : t.base + BitVec.ofNat 64 (16 * i) + 8#64 + 8#64 = t.base + BitVec.ofNat 64 (16 * i) + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [e0, e2, show 2 * i + 1 + 1 = 2 * i + 2 from rfl]
  simp only [Option.getD_some]
  ac_rfl

theorem slot_w0 {t : DImg} {i : Nat} (hl : 2 * i + 1 < t.ws.length) (a b : BitVec 64) : (t.put i a b).w0 i = a := by
  simp only [DImg.put, DImg.w0, List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_ne (by lia), List.getElem?_set_self (by lia)]; rfl

theorem slot_w1 {t : DImg} {i : Nat} (hl : 2 * i + 1 < t.ws.length) (a b : BitVec 64) : (t.put i a b).w1 i = b := by
  simp only [DImg.put, DImg.w1, List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_self (by rw [List.length_set]; lia)]; rfl

theorem put_w0 {t : DImg} (ht : SpOK t) {p : Nat} (hp : p < 32768) (a b : BitVec 64) : (t.put p a b).w0 p = a := by
  simp only [DImg.put, DImg.w0, List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_ne (by lia), List.getElem?_set_self (by rw [ht]; lia)]; rfl

theorem put_w1 {t : DImg} (ht : SpOK t) {p : Nat} (hp : p < 32768) (a b : BitVec 64) : (t.put p a b).w1 p = b := by
  simp only [DImg.put, DImg.w1, List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_self (by rw [List.length_set, ht]; lia)]; rfl

theorem put_spOK {t : DImg} (ht : SpOK t) (p : Nat) (a b : BitVec 64) : SpOK (t.put p a b) := by
  unfold SpOK DImg.put; rw [List.length_set, List.length_set]; exact ht

theorem sp_ok [XHost] {S : BitVec 64} (h : WrOK (S + 56098816#64) 524288) {p : Nat} (hp : p < 32768) :
    WrOK (S + BitVec.ofNat 64 (16 * p) + 56098816#64) 8 ∧ WrOK (S + BitVec.ofNat 64 (16 * p) + 56098824#64) 8 := by
  have e0 : S + BitVec.ofNat 64 (16 * p) + 56098816#64 = S + 56098816#64 + BitVec.ofNat 64 (16 * p) := by ac_rfl
  have e1 : S + BitVec.ofNat 64 (16 * p) + 56098824#64 = S + 56098816#64 + BitVec.ofNat 64 (16 * p + 8) := by
    rw [BitVec.ofNat_add, show (56098824#64 : BitVec 64) = 56098816#64 + 8#64 from rfl]; ac_rfl
  rw [e0, e1]
  exact ⟨h.within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; lia), h.within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; lia)⟩

end ConLecheX86.F2.Prove.Kept.Spare
