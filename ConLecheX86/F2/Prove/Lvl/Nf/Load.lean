import ConLecheX86.F2.Prove.Lvl.Nf.Frame
import ConLecheX86.Hand.Lx.PoolIntern
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Level.Nf

namespace ConLecheX86.F2.Prove.Lvl.Nf

theorem pcAt_x (W : List (BitVec 64)) (i : Nat) : (pcAt W i).x < 2 ^ 32 := (BitVec.setWidth 32 (W.getD (5 * i + 4) 0#64)).isLt

theorem pcAt_k (W : List (BitVec 64)) (i : Nat) : (pcAt W i).k < 2 ^ 32 := by
  show (W.getD (5 * i + 4) 0#64 >>> 32).toNat < _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := (W.getD (5 * i + 4) 0#64).isLt
  omega

/-! ## The loads of a piece -/

theorem addr_off {B a : BitVec 64} {i j : Nat} (ha : a = At B i) (h : 40 * i + j < 2 ^ 64) : (a + BitVec.ofNat 64 j - B).toNat = 40 * i + j := by
  rw [ha, At, BitVec.add_assoc, ← BitVec.ofNat_add, ConLecheX86.Hand.Lx.PoolIntern.off_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- **The loads of piece `i`**, `a` its address. -/
theorem pcAt_rd {B a : BitVec 64} {W : List (BitVec 64)} {F : SepProp} {i : Nat} (ha : a = At B i) (hi : 5 * i + 5 ≤ W.length) (hW : 8 * W.length < 2 ^ 64) :
    MemRd (Satisfies ((B ↦₆₄* W) ∗ F)) a .W64 (pcAt W i).g0 ∧ MemRd (Satisfies ((B ↦₆₄* W) ∗ F)) (a + 8#64) .W64 (pcAt W i).g1 ∧
    MemRd (Satisfies ((B ↦₆₄* W) ∗ F)) (a + 16#64) .W64 (pcAt W i).g2 ∧ MemRd (Satisfies ((B ↦₆₄* W) ∗ F)) (a + 24#64) .W64 (pcAt W i).g3 ∧
    MemRd (Satisfies ((B ↦₆₄* W) ∗ F)) (a + 32#64) .W32 (BitVec.ofNat 32 (pcAt W i).x) ∧ MemRd (Satisfies ((B ↦₆₄* W) ∗ F)) (a + 36#64) .W32 (BitVec.ofNat 32 (pcAt W i).k) ∧
    MemRd (Satisfies ((B ↦₆₄* W) ∗ F)) (a + 32#64) .W64 (W.getD (5 * i + 4) 0#64) := by
  have q : ∀ j, j < 5 → MemRd (Satisfies ((B ↦₆₄* W) ∗ F)) (a + BitVec.ofNat 64 (8 * j)) .W64 (W.getD (5 * i + j) 0#64) := fun j hj => by
    have := X86WP.Heap.MemRd.of_words64_in (P := (B ↦₆₄* W) ∗ F) (F := F) (entails_refl _) (addr_off (j := 8 * j) ha (by omega)) (by omega) (by omega)
    rwa [show (40 * i + 8 * j) / 8 = 5 * i + j by omega] at this
  have h0 := q 0 (by decide)
  rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at h0
  refine ⟨h0, q 1 (by decide), q 2 (by decide), q 3 (by decide), ?_, ?_, q 4 (by decide)⟩
  · have := X86WP.Heap.MemRd.of_words64_in_at (P := (B ↦₆₄* W) ∗ F) (F := F) (w := .W32) (entails_refl _) (addr_off (j := 32) ha (by omega))
      (by simp only [Width.bytes]; omega) (by omega)
    rw [show (40 * i + 32) / 8 = 5 * i + 4 by omega, show (40 * i + 32) % 8 = 0 by omega] at this
    have e : BitVec.ofNat 32 (pcAt W i).x = BitVec.setWidth 32 (W.getD (5 * i + 4) 0#64 >>> (8 * 0)) := by
      show BitVec.ofNat 32 (BitVec.setWidth 32 (W.getD (5 * i + 4) 0#64)).toNat = _
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
    rw [e]; exact this
  · have := X86WP.Heap.MemRd.of_words64_in_at (P := (B ↦₆₄* W) ∗ F) (F := F) (w := .W32) (entails_refl _) (addr_off (j := 36) ha (by omega))
      (by simp only [Width.bytes]; omega) (by omega)
    rw [show (40 * i + 36) / 8 = 5 * i + 4 by omega, show (40 * i + 36) % 8 = 4 by omega] at this
    have e : BitVec.ofNat 32 (pcAt W i).k = BitVec.setWidth 32 (W.getD (5 * i + 4) 0#64 >>> (8 * 4)) := by
      apply BitVec.eq_of_toNat_eq
      show (BitVec.ofNat 32 (W.getD (5 * i + 4) 0#64 >>> 32).toNat).toNat = _
      rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    rw [e]; exact this

/-- A piece's bytes are accessible. -/
theorem piece_wr [XHost] {B a : BitVec 64} {n i : Nat} (h : WrOK B (40 * n)) (ha : a = At B i) (hi : i < n) : WrOK a 40 := by
  rw [ha]; exact h.sub (40 * i) 40 (by omega)

theorem piece_rd [XHost] {B a : BitVec 64} {n i : Nat} (h : RdOK B (40 * n)) (ha : a = At B i) (hi : i < n) : RdOK a 40 := by
  rw [ha, At]; exact fun j hj => by
    have := h (40 * i + j) (by omega)
    have e : ((B + BitVec.ofNat 64 (40 * i)).toNat + j) % 2 ^ 64 = (B.toNat + (40 * i + j)) % 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rwa [← e] at this

def mv (W : List (BitVec 64)) (j i : Nat) : List (BitVec 64) :=
  ((((W.set (5 * j) (W.getD (5 * i) 0#64)).set (5 * j + 1) (W.getD (5 * i + 1) 0#64)).set (5 * j + 2) (W.getD (5 * i + 2) 0#64)).set (5 * j + 3) (W.getD (5 * i + 3) 0#64)).set
    (5 * j + 4) (W.getD (5 * i + 4) 0#64)

theorem length_mv (W : List (BitVec 64)) (j i : Nat) : (mv W j i).length = W.length := by simp only [mv, List.length_set]

theorem getD_set_eq {l : List (BitVec 64)} {i : Nat} {v : BitVec 64} (h : i < l.length) : (l.set i v).getD i 0#64 = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

theorem getD_set_ne {l : List (BitVec 64)} {i j : Nat} {v : BitVec 64} (h : i ≠ j) : (l.set i v).getD j 0#64 = l.getD j 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne h, List.getD_eq_getElem?_getD]

theorem pcAt_mv {W : List (BitVec 64)} {j i : Nat} (hj : 5 * j + 5 ≤ W.length) : pcAt (mv W j i) j = pcAt W i := by
  have e0 : (mv W j i).getD (5 * j) 0#64 = W.getD (5 * i) 0#64 := by
    unfold mv; iterate 4 rw [getD_set_ne (by omega)]
    rw [getD_set_eq (by omega)]
  have e1 : (mv W j i).getD (5 * j + 1) 0#64 = W.getD (5 * i + 1) 0#64 := by
    unfold mv; iterate 3 rw [getD_set_ne (by omega)]
    rw [getD_set_eq (by simp only [List.length_set]; omega)]
  have e2 : (mv W j i).getD (5 * j + 2) 0#64 = W.getD (5 * i + 2) 0#64 := by
    unfold mv; iterate 2 rw [getD_set_ne (by omega)]
    rw [getD_set_eq (by simp only [List.length_set]; omega)]
  have e3 : (mv W j i).getD (5 * j + 3) 0#64 = W.getD (5 * i + 3) 0#64 := by
    unfold mv; rw [getD_set_ne (by omega), getD_set_eq (by simp only [List.length_set]; omega)]
  have e4 : (mv W j i).getD (5 * j + 4) 0#64 = W.getD (5 * i + 4) 0#64 := by
    unfold mv; rw [getD_set_eq (by simp only [List.length_set]; omega)]
  unfold pcAt
  rw [e0, e1, e2, e3, e4]

theorem pcAt_mv_ne {W : List (BitVec 64)} {j i m : Nat} (h : m ≠ j) : pcAt (mv W j i) m = pcAt W m := by
  have e : ∀ c, c < 5 → (mv W j i).getD (5 * m + c) 0#64 = W.getD (5 * m + c) 0#64 := fun c hc => by
    unfold mv; iterate 5 rw [getD_set_ne (by omega)]
  have e0 := e 0 (by decide)
  rw [Nat.add_zero] at e0
  unfold pcAt
  rw [e0, e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide)]

/-- The words beside place `j` stand. -/
theorem getD_mv {W : List (BitVec 64)} {j i w : Nat} (h : w < 5 * j ∨ 5 * j + 5 ≤ w) : (mv W j i).getD w 0#64 = W.getD w 0#64 := by
  unfold mv; iterate 5 rw [getD_set_ne (by omega)]

/-- **The ten steps of a copy**: from piece `i` at `a` to place `j < i` at `c`, word by word. -/
theorem mv_steps {B a c : BitVec 64} {W : List (BitVec 64)} {F : SepProp} {i j : Nat} (ha : a = At B i) (hc : c = At B j) (hji : j < i)
    (hi : 5 * i + 5 ≤ W.length) (hW : 8 * W.length < 2 ^ 64) :
    ∃ W1 W2 W3 W4 : List (BitVec 64),
      (MemRd (Satisfies ((B ↦₆₄* W) ∗ F)) a .W64 (W.getD (5 * i) 0#64) ∧ MemWr (Satisfies ((B ↦₆₄* W) ∗ F)) c .W64 (W.getD (5 * i) 0#64) (Satisfies ((B ↦₆₄* W1) ∗ F))) ∧
      (MemRd (Satisfies ((B ↦₆₄* W1) ∗ F)) (a + 8#64) .W64 (W.getD (5 * i + 1) 0#64) ∧
        MemWr (Satisfies ((B ↦₆₄* W1) ∗ F)) (c + 8#64) .W64 (W.getD (5 * i + 1) 0#64) (Satisfies ((B ↦₆₄* W2) ∗ F))) ∧
      (MemRd (Satisfies ((B ↦₆₄* W2) ∗ F)) (a + 16#64) .W64 (W.getD (5 * i + 2) 0#64) ∧
        MemWr (Satisfies ((B ↦₆₄* W2) ∗ F)) (c + 16#64) .W64 (W.getD (5 * i + 2) 0#64) (Satisfies ((B ↦₆₄* W3) ∗ F))) ∧
      (MemRd (Satisfies ((B ↦₆₄* W3) ∗ F)) (a + 24#64) .W64 (W.getD (5 * i + 3) 0#64) ∧
        MemWr (Satisfies ((B ↦₆₄* W3) ∗ F)) (c + 24#64) .W64 (W.getD (5 * i + 3) 0#64) (Satisfies ((B ↦₆₄* W4) ∗ F))) ∧
      (MemRd (Satisfies ((B ↦₆₄* W4) ∗ F)) (a + 32#64) .W64 (W.getD (5 * i + 4) 0#64) ∧
        MemWr (Satisfies ((B ↦₆₄* W4) ∗ F)) (c + 32#64) .W64 (W.getD (5 * i + 4) 0#64) (Satisfies ((B ↦₆₄* mv W j i) ∗ F))) := by
  have rd : ∀ (V : List (BitVec 64)) (o : Nat), V.length = W.length → o < 5 → V.getD (5 * i + o) 0#64 = W.getD (5 * i + o) 0#64 →
      MemRd (Satisfies ((B ↦₆₄* V) ∗ F)) (a + BitVec.ofNat 64 (8 * o)) .W64 (W.getD (5 * i + o) 0#64) := fun V o hl ho he => by
    have := X86WP.Heap.MemRd.of_words64_in (P := (B ↦₆₄* V) ∗ F) (F := F) (entails_refl _) (addr_off (j := 8 * o) ha (by omega)) (by omega) (by omega)
    rwa [show (40 * i + 8 * o) / 8 = 5 * i + o by omega, he] at this
  have wr : ∀ (V : List (BitVec 64)) (o : Nat) (v : BitVec 64), V.length = W.length → o < 5 →
      MemWr (Satisfies ((B ↦₆₄* V) ∗ F)) (c + BitVec.ofNat 64 (8 * o)) .W64 v (Satisfies ((B ↦₆₄* V.set (5 * j + o) v) ∗ F)) := fun V o v hl ho => by
    have := X86WP.Heap.MemWr.of_words64_in (P := (B ↦₆₄* V) ∗ F) (F := F) (v := v) (entails_refl _) (addr_off (j := 8 * o) hc (by omega)) (by omega) (by omega)
    rwa [show (40 * j + 8 * o) / 8 = 5 * j + o by omega] at this
  have a0 : ∀ x : BitVec 64, x + BitVec.ofNat 64 (8 * 0) = x := fun x => BitVec.add_zero x
  have r0 := rd W 0 rfl (by decide) rfl
  have w0 := wr W 0 (W.getD (5 * i) 0#64) rfl (by decide)
  rw [a0] at r0 w0
  refine ⟨_, _, _, _, ⟨r0, w0⟩, ⟨rd _ 1 ?_ (by decide) ?_, wr _ 1 _ ?_ (by decide)⟩, ⟨rd _ 2 ?_ (by decide) ?_, wr _ 2 _ ?_ (by decide)⟩, ⟨rd _ 3 ?_ (by decide) ?_, wr _ 3 _ ?_ (by decide)⟩,
    ⟨rd _ 4 ?_ (by decide) ?_, wr _ 4 _ ?_ (by decide)⟩⟩
  all_goals first
    | (simp only [List.length_set]; done)
    | (repeat rw [getD_set_ne (by omega)])

/-! ## The comparison of two pieces, as the text makes it -/

/-- `p` is below `q`. -/
theorem below_true {p q : Piece} (h0 : q.g0 &&& ~~~p.g0 = 0#64) (h1 : q.g1 &&& ~~~p.g1 = 0#64) (h2 : q.g2 &&& ~~~p.g2 = 0#64) (h3 : q.g3 &&& ~~~p.g3 = 0#64)
    (h : (p.x = q.x ∧ p.k ≤ q.k) ∨ (p.x ≠ q.x ∧ p.x = 0 ∧ (p.k + 4294967295) % 4294967296 ≤ q.k)) : p.below q = true := by
  unfold Piece.below Piece.sub
  rw [h0, h1, h2, h3]
  rcases h with ⟨hx, hk⟩ | ⟨hx, hx0, hk⟩
  · simp [hx, hk]
  · rw [ite_eq_right hx, decide_eq_true hx0, decide_eq_true hk]; rfl

/-- Why `p` is not below `q`. -/
theorem below_false {p q : Piece} (h : q.g0 &&& ~~~p.g0 ≠ 0#64 ∨ q.g1 &&& ~~~p.g1 ≠ 0#64 ∨ q.g2 &&& ~~~p.g2 ≠ 0#64 ∨ q.g3 &&& ~~~p.g3 ≠ 0#64 ∨ (p.x = q.x ∧ ¬ p.k ≤ q.k) ∨
    (p.x ≠ q.x ∧ (p.x ≠ 0 ∨ ¬ (p.k + 4294967295) % 4294967296 ≤ q.k))) : p.below q = false := by
  unfold Piece.below Piece.sub
  rcases h with h | h | h | h | ⟨hx, hk⟩ | ⟨hx, h⟩
  · simp [beq_eq_false_iff_ne.mpr h]
  · simp [beq_eq_false_iff_ne.mpr h]
  · simp [beq_eq_false_iff_ne.mpr h]
  · simp [beq_eq_false_iff_ne.mpr h]
  · simp only [ite_eq_left hx, decide_eq_false hk, Bool.and_false]
  · rw [ite_eq_right hx]
    rcases h with h | h
    · simp only [decide_eq_false h, Bool.false_and, Bool.and_false]
    · simp only [decide_eq_false h, Bool.and_false]

/-! The same from what the stepper leaves: `n`'s are the words with `p`'s set turned round. -/

section
variable {p q : Piece} {n0 n1 n2 n3 : BitVec 64} (e0 : n0 = ~~~p.g0) (e1 : n1 = ~~~p.g1) (e2 : n2 = ~~~p.g2) (e3 : n3 = ~~~p.g3) (hpx : p.x < 2 ^ 32) (hqx : q.x < 2 ^ 32)
  (hpk : p.k < 2 ^ 32) (hqk : q.k < 2 ^ 32)

include e0 in
theorem below_no0 (h : (q.g0 &&& n0 == 0#64) = false) : p.below q = false := below_false (Or.inl (by rw [← e0]; simpa using h))
include e1 in
theorem below_no1 (h : (q.g1 &&& n1 == 0#64) = false) : p.below q = false := below_false (Or.inr (Or.inl (by rw [← e1]; simpa using h)))
include e2 in
theorem below_no2 (h : (q.g2 &&& n2 == 0#64) = false) : p.below q = false := below_false (Or.inr (Or.inr (Or.inl (by rw [← e2]; simpa using h))))
include e3 in
theorem below_no3 (h : (q.g3 &&& n3 == 0#64) = false) : p.below q = false := below_false (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← e3]; simpa using h)))))

theorem of32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : BitVec.ofNat 32 a = BitVec.ofNat 32 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this; exact this
  · rintro rfl; rfl

theorem ult32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : (BitVec.ofNat 32 a).ult (BitVec.ofNat 32 b) = decide (a < b) := by
  unfold BitVec.ult
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem ult32_pred {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : (BitVec.ofNat 32 a).ult (BitVec.ofNat 32 b - 1#32) = decide (a < (b + 4294967295) % 4294967296) := by
  unfold BitVec.ult
  congr 1
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  apply propext; omega

include hpx hqx in
theorem below_nox (hx : (BitVec.ofNat 32 q.x == BitVec.ofNat 32 p.x) = false) (h : (BitVec.ofNat 32 p.x == 0#32) = false) : p.below q = false := by
  refine below_false (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨fun e => ?_, Or.inl fun e => ?_⟩)))))
  · rw [e] at hx; simp at hx
  · rw [e] at h; exact absurd h (by decide)

include hpx hqx hpk hqk in
theorem below_nok (hx : BitVec.ofNat 32 q.x = BitVec.ofNat 32 p.x) (h : (BitVec.ofNat 32 q.k).ult (BitVec.ofNat 32 p.k) = true) : p.below q = false := by
  rw [ult32 hqk hpk, decide_eq_true_eq] at h
  exact below_false (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨((of32 hqx hpx).mp hx).symm, by omega⟩)))))

include hpx hqx hpk hqk in
theorem below_nok' (hx : (BitVec.ofNat 32 q.x == BitVec.ofNat 32 p.x) = false) (h : (BitVec.ofNat 32 q.k).ult (BitVec.ofNat 32 p.k - 1#32) = true) : p.below q = false := by
  rw [ult32_pred hqk hpk, decide_eq_true_eq] at h
  refine below_false (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨fun e => ?_, Or.inr (by omega)⟩)))))
  rw [e] at hx; simp at hx

include e0 e1 e2 e3 hpx hqx hpk hqk in
theorem below_yes (h0 : q.g0 &&& n0 = 0#64) (h1 : q.g1 &&& n1 = 0#64) (h2 : q.g2 &&& n2 = 0#64) (h3 : q.g3 &&& n3 = 0#64)
    (hx : BitVec.ofNat 32 q.x = BitVec.ofNat 32 p.x) (h : (BitVec.ofNat 32 q.k).ult (BitVec.ofNat 32 p.k) = false) : p.below q = true := by
  rw [ult32 hqk hpk, decide_eq_false_iff_not] at h
  exact below_true (by rw [← e0]; exact h0) (by rw [← e1]; exact h1) (by rw [← e2]; exact h2) (by rw [← e3]; exact h3) (Or.inl ⟨((of32 hqx hpx).mp hx).symm, by omega⟩)

include e0 e1 e2 e3 hpx hqx hpk hqk in
theorem below_yes' (h0 : q.g0 &&& n0 = 0#64) (h1 : q.g1 &&& n1 = 0#64) (h2 : q.g2 &&& n2 = 0#64) (h3 : q.g3 &&& n3 = 0#64)
    (hx : (BitVec.ofNat 32 q.x == BitVec.ofNat 32 p.x) = false) (hx0 : BitVec.ofNat 32 p.x = 0#32)
    (h : (BitVec.ofNat 32 q.k).ult (BitVec.ofNat 32 p.k - 1#32) = false) : p.below q = true := by
  rw [ult32_pred hqk hpk, decide_eq_false_iff_not] at h
  refine below_true (by rw [← e0]; exact h0) (by rw [← e1]; exact h1) (by rw [← e2]; exact h2) (by rw [← e3]; exact h3) (Or.inr ⟨fun e => ?_, (of32 hpx (by decide)).mp hx0, by omega⟩)
  rw [e] at hx; simp at hx

end

end ConLecheX86.F2.Prove.Lvl.Nf
