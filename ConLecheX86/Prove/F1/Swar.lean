import X86WP.Heap.Window
import ConLeche.Json.Text

open Kraken.X64

open X86WP.Heap

namespace ConLecheX86.Prove.F1.Swar

/-- A decimal digit byte. -/
def IsD (c : BitVec 8) : Prop := 0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39

def xw (bs : List (BitVec 8)) : BitVec 64 :=
  wordOfBytes .W64 (List.take 8 (List.drop 0 bs)) ^^^ 3472328296227680304#64

def mk (bs : List (BitVec 8)) : BitVec 64 :=
  ((xw bs + 8536140394893047414#64) ||| xw bs) &&& 9259542123273814144#64

/-- The digit fold of the code on a word `v` (three multiply-shift-mask steps). -/
def fold (v : BitVec 64) : BitVec 64 :=
  ((((((v * 2561#64) >>> 8 &&& 71777214294589695#64) * 6553601#64) >>> 16 &&& 281470681808895#64) *
    42949672960001#64) >>> 32)

/-- The value of the first `n` bytes as decimal digits, as con-leche reads them. -/
def val (bs : List (BitVec 8)) (n : Nat) : Nat := ConLeche.Json.digitsValue ((bs.take n).map UInt8.ofBitVec)

/-! ## Helpers: numbers as little-endian lists of bytes -/

def hor : List Nat → Nat
  | [] => 0
  | a :: l => a + 256 * hor l

/-- The decimal value of a list of digits, the most significant first. -/
def decv (l : List Nat) : Nat := l.foldl (fun n d => 10 * n + d) 0

def dl (bs : List (BitVec 8)) : List Nat := (bs.take 8).map (fun b => (b ^^^ 0x30#8).toNat)

def mark (l : List Nat) : Nat :=
  ((hor l + hor (List.replicate l.length 118)) % 2 ^ (8 * l.length) ||| hor l) &&&
    hor (List.replicate l.length 128)

/-! ### Bitwise operations split at a power of two -/

theorem and_split {a b : Nat} (A B k : Nat) (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    (2 ^ k * A + a) &&& (2 ^ k * B + b) = 2 ^ k * (A &&& B) + (a &&& b) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add A ha, Nat.testBit_two_pow_mul_add B hb,
    Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow a hb)]
  split <;> simp [Nat.testBit_and]

theorem or_split {a b : Nat} (A B k : Nat) (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    (2 ^ k * A + a) ||| (2 ^ k * B + b) = 2 ^ k * (A ||| B) + (a ||| b) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow_mul_add A ha, Nat.testBit_two_pow_mul_add B hb,
    Nat.testBit_two_pow_mul_add _ (Nat.or_lt_two_pow ha hb)]
  split <;> simp [Nat.testBit_or]

theorem xor_split {a b : Nat} (A B k : Nat) (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    (2 ^ k * A + a) ^^^ (2 ^ k * B + b) = 2 ^ k * (A ^^^ B) + (a ^^^ b) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add A ha, Nat.testBit_two_pow_mul_add B hb,
    Nat.testBit_two_pow_mul_add _ (Nat.xor_lt_two_pow ha hb)]
  split <;> simp [Nat.testBit_xor]

theorem and256 {a b : Nat} (A B : Nat) (ha : a < 256) (hb : b < 256) :
    (a + 256 * A) &&& (b + 256 * B) = (a &&& b) + 256 * (A &&& B) := by
  have h := and_split A B 8 ha hb
  rw [Nat.add_comm a, Nat.add_comm b, Nat.add_comm (a &&& b)]
  exact h

theorem or256 {a b : Nat} (A B : Nat) (ha : a < 256) (hb : b < 256) :
    (a + 256 * A) ||| (b + 256 * B) = (a ||| b) + 256 * (A ||| B) := by
  have h := or_split A B 8 ha hb
  rw [Nat.add_comm a, Nat.add_comm b, Nat.add_comm (a ||| b)]
  exact h

theorem xor256 {a b : Nat} (A B : Nat) (ha : a < 256) (hb : b < 256) :
    (a + 256 * A) ^^^ (b + 256 * B) = (a ^^^ b) + 256 * (A ^^^ B) := by
  have h := xor_split A B 8 ha hb
  rw [Nat.add_comm a, Nat.add_comm b, Nat.add_comm (a ^^^ b)]
  exact h

theorem and65536 {a b : Nat} (A B : Nat) (ha : a < 65536) (hb : b < 65536) :
    (a + 65536 * A) &&& (b + 65536 * B) = (a &&& b) + 65536 * (A &&& B) := by
  have h := and_split A B 16 ha hb
  rw [Nat.add_comm a, Nat.add_comm b, Nat.add_comm (a &&& b)]
  exact h

theorem or_lt256 {a b : Nat} (ha : a < 256) (hb : b < 256) : a ||| b < 256 :=
  Nat.or_lt_two_pow (n := 8) ha hb

theorem and_low8 {c : Nat} (h : c < 256) : c &&& 255 = c := by
  rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt h

theorem and_low16 {c : Nat} (h : c < 65536) : c &&& 65535 = c := by
  rw [show (65535 : Nat) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt h

theorem mod_cons {a : Nat} (A L : Nat) (ha : a < 256) :
    (a + 256 * A) % 2 ^ (8 * (L + 1)) = a + 256 * (A % 2 ^ (8 * L)) := by
  rw [show 8 * (L + 1) = 8 + 8 * L by omega, Nat.pow_add, Nat.mod_mul]
  have h1 : (a + 256 * A) % 2 ^ 8 = a := by simp only [Nat.reducePow]; omega
  have h2 : (a + 256 * A) / 2 ^ 8 = A := by simp only [Nat.reducePow]; omega
  rw [h1, h2]

/-- A remainder, from an explicit quotient. -/
theorem mod_of_eq {x r q m : Nat} (h : x = r + m * q) (hr : r < m) : x % m = r := by
  subst h; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-- A quotient, from an explicit remainder. -/
theorem div_of_eq {x r q m : Nat} (h : x = r + m * q) (hr : r < m) : x / m = q := by
  subst h; rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]

/-- The first mask of the fold, on a word given by its eight bytes. -/
theorem and_m1 {c0 c1 c2 c3 c4 c5 c6 c7 : Nat} (h0 : c0 < 256) (h1 : c1 < 256) (h2 : c2 < 256)
    (h3 : c3 < 256) (h4 : c4 < 256) (h5 : c5 < 256) (h6 : c6 < 256) (h7 : c7 < 256) :
    (c0 + 256 * c1 + 65536 * c2 + 16777216 * c3 + 4294967296 * c4 + 1099511627776 * c5 +
      281474976710656 * c6 + 72057594037927936 * c7) &&& 71777214294589695 =
      c0 + 65536 * c2 + 4294967296 * c4 + 281474976710656 * c6 := by
  rw [show c0 + 256 * c1 + 65536 * c2 + 16777216 * c3 + 4294967296 * c4 + 1099511627776 * c5 +
      281474976710656 * c6 + 72057594037927936 * c7 =
      c0 + 256 * (c1 + 256 * (c2 + 256 * (c3 + 256 * (c4 + 256 * (c5 + 256 * (c6 + 256 * (c7 + 256 * 0)))))))
      by omega,
    show (71777214294589695 : Nat) =
      255 + 256 * (0 + 256 * (255 + 256 * (0 + 256 * (255 + 256 * (0 + 256 * (255 + 256 * (0 + 256 * 0)))))))
      by decide]
  rw [and256 _ _ h0 (show 255 < 256 by decide), and256 _ _ h1 (show 0 < 256 by decide),
    and256 _ _ h2 (show 255 < 256 by decide), and256 _ _ h3 (show 0 < 256 by decide),
    and256 _ _ h4 (show 255 < 256 by decide), and256 _ _ h5 (show 0 < 256 by decide),
    and256 _ _ h6 (show 255 < 256 by decide), and256 _ _ h7 (show 0 < 256 by decide)]
  simp only [Nat.and_zero, and_low8 h0, and_low8 h2, and_low8 h4, and_low8 h6]
  omega

theorem and_m2 {a b c d : Nat} (ha : a < 65536) (hb : b < 65536) (hc : c < 65536) (hd : d < 65536) :
    (a + 65536 * b + 4294967296 * c + 281474976710656 * d) &&& 281470681808895 = a + 4294967296 * c := by
  rw [show a + 65536 * b + 4294967296 * c + 281474976710656 * d =
      a + 65536 * (b + 65536 * (c + 65536 * (d + 65536 * 0))) by omega,
    show (281470681808895 : Nat) = 65535 + 65536 * (0 + 65536 * (65535 + 65536 * (0 + 65536 * 0))) by decide,
    and65536 _ _ ha (show 65535 < 65536 by decide), and65536 _ _ hb (show 0 < 65536 by decide),
    and65536 _ _ hc (show 65535 < 65536 by decide), and65536 _ _ hd (show 0 < 65536 by decide)]
  simp only [Nat.and_zero, and_low16 ha, and_low16 hc]
  omega

/-! ### Lists of bytes -/

theorem hor_lt : ∀ l : List Nat, (∀ a ∈ l, a < 256) → hor l < 2 ^ (8 * l.length)
  | [], _ => by simp [hor]
  | a :: l, h => by
    have ha : a < 256 := h a (by simp)
    have ih := hor_lt l (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [hor, List.length_cons]
    rw [show 8 * (l.length + 1) = 8 + 8 * l.length by omega, Nat.pow_add]
    simp only [Nat.reducePow]
    omega

theorem hor_append : ∀ l1 l2 : List Nat, hor (l1 ++ l2) = hor l1 + 2 ^ (8 * l1.length) * hor l2
  | [], l2 => by simp [hor]
  | a :: l1, l2 => by
    rw [List.cons_append, hor, hor, hor_append l1 l2, List.length_cons,
      show 8 * (l1.length + 1) = 8 + 8 * l1.length by omega, Nat.pow_add, Nat.mul_assoc]
    simp only [Nat.reducePow]
    omega

theorem hor_rep0 : ∀ m : Nat, hor (List.replicate m 0) = 0
  | 0 => rfl
  | m + 1 => by rw [List.replicate_succ, hor, hor_rep0 m]

theorem hor_xor : ∀ l1 l2 : List Nat, l1.length = l2.length → (∀ a ∈ l1, a < 256) → (∀ a ∈ l2, a < 256) →
    hor l1 ^^^ hor l2 = hor (List.zipWith (· ^^^ ·) l1 l2)
  | [], [], _, _, _ => by simp [hor]
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | a :: l1, b :: l2, h, h1, h2 => by
    simp only [hor, List.zipWith_cons_cons]
    rw [xor256 _ _ (h1 a (by simp)) (h2 b (by simp)),
      hor_xor l1 l2 (by simpa using h) (fun c hc => h1 c (List.mem_cons_of_mem _ hc))
        (fun c hc => h2 c (List.mem_cons_of_mem _ hc))]

theorem ofBytes_hor : ∀ l : List (BitVec 8),
    Int.ofBytes (l.map UInt8.ofBitVec) = ((hor (l.map BitVec.toNat) : Nat) : Int)
  | [] => rfl
  | b :: l => by
    rw [List.map_cons, Int.ofBytes_cons, ofBytes_hor l, List.map_cons, hor]
    simp only [UInt8.toNat_ofBitVec]
    omega

theorem map_toNat_lt {l : List (BitVec 8)} : ∀ a ∈ l.map BitVec.toNat, a < 256 := by
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨b, _, rfl⟩ := ha
  exact b.isLt

theorem wob_toNat (l : List (BitVec 8)) (hl : l.length = 8) :
    (wordOfBytes .W64 l).toNat = hor (l.map BitVec.toNat) := by
  unfold wordOfBytes
  rw [BitVec.toNat_ofInt, ofBytes_hor]
  have h := hor_lt (l.map BitVec.toNat) map_toNat_lt
  rw [List.length_map, hl] at h
  simp only [Width.bits]
  omega

theorem dl_length {bs : List (BitVec 8)} (h8 : 8 ≤ bs.length) : (dl bs).length = 8 := by
  simp [dl]; omega

theorem dl_lt {bs : List (BitVec 8)} : ∀ a ∈ dl bs, a < 256 := by
  intro a ha
  simp only [dl, List.mem_map] at ha
  obtain ⟨b, _, rfl⟩ := ha
  exact BitVec.isLt _

theorem dl_getElem {bs : List (BitVec 8)} {i : Nat} (hi : i < (dl bs).length) :
    (dl bs)[i] = (bs[i]'(by simp [dl] at hi; omega) ^^^ 0x30#8).toNat := by
  simp [dl]

theorem xw_toNat {bs : List (BitVec 8)} (h8 : 8 ≤ bs.length) : (xw bs).toNat = hor (dl bs) := by
  unfold xw dl
  rw [List.drop_zero, BitVec.toNat_xor, wob_toNat _ (by simp; omega),
    show (3472328296227680304#64).toNat = hor (List.replicate 8 48) from rfl,
    hor_xor _ _ (by simp; omega) map_toNat_lt (by simp)]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_zipWith, List.getElem_map, List.getElem_replicate, BitVec.toNat_xor]
  rfl

theorem mk_toNat {bs : List (BitVec 8)} (h8 : 8 ≤ bs.length) : (mk bs).toNat = mark (dl bs) := by
  unfold mk mark
  rw [BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_add, xw_toNat h8, dl_length h8,
    show (8536140394893047414#64).toNat = hor (List.replicate 8 118) from rfl,
    show (9259542123273814144#64).toNat = hor (List.replicate 8 128) from rfl]

theorem byte_dig : ∀ d, d < 10 → ((d + 118) ||| d) &&& 128 = 0 := by decide

theorem byte_nondig : ∀ d, d < 256 → 10 ≤ d → (((d + 118) % 256) ||| d) &&& 128 = 128 := by
  decide +kernel

theorem mark_nil : mark [] = 0 := by decide

theorem mark_cons_dig {d : Nat} {l : List Nat} (hd : d ≤ 9) :
    mark (d :: l) = 256 * mark l := by
  unfold mark
  simp only [List.length_cons, List.replicate_succ, hor]
  rw [show d + 256 * hor l + (118 + 256 * hor (List.replicate l.length 118)) =
      (d + 118) + 256 * (hor l + hor (List.replicate l.length 118)) by omega,
    mod_cons _ _ (by omega), or256 _ _ (by omega) (by omega),
    and256 _ _ (or_lt256 (by omega) (by omega)) (by decide), byte_dig d (by omega), Nat.zero_add]

theorem mark_cons_nondig {d : Nat} {l : List Nat} (h10 : 10 ≤ d) (h256 : d < 256) :
    ∃ R, mark (d :: l) = 128 + 256 * R := by
  unfold mark
  simp only [List.length_cons, List.replicate_succ, hor]
  rw [show d + 256 * hor l + (118 + 256 * hor (List.replicate l.length 118)) =
      (d + 118) % 256 + 256 * ((d + 118) / 256 + hor l + hor (List.replicate l.length 118)) by omega,
    mod_cons _ _ (by omega), or256 _ _ (by omega) h256,
    and256 _ _ (or_lt256 (by omega) h256) (by decide), byte_nondig d h256 h10]
  exact ⟨_, rfl⟩

theorem mark_eq_zero_iff : ∀ l : List Nat, (∀ a ∈ l, a < 256) → (mark l = 0 ↔ ∀ a ∈ l, a ≤ 9)
  | [], _ => by simp [mark_nil]
  | d :: l, h => by
    have hl : ∀ a ∈ l, a < 256 := fun a ha => h a (List.mem_cons_of_mem _ ha)
    have ih := mark_eq_zero_iff l hl
    rw [List.forall_mem_cons]
    by_cases hd : d ≤ 9
    · rw [mark_cons_dig hd]
      constructor
      · intro h0; exact ⟨hd, ih.mp (by omega)⟩
      · intro ⟨_, h1⟩; rw [ih.mpr h1]
    · obtain ⟨R, hR⟩ := mark_cons_nondig (l := l) (by omega) (h d (by simp))
      rw [hR]
      constructor
      · intro h0; omega
      · intro ⟨h1, _⟩; omega

theorem mark_first : ∀ (pre : List Nat) (d : Nat) (suf : List Nat), (∀ a ∈ pre, a ≤ 9) → 10 ≤ d → d < 256 →
    ∃ R, mark (pre ++ d :: suf) = 2 ^ (8 * pre.length) * (128 + 256 * R)
  | [], d, suf, _, h10, h256 => by
    obtain ⟨R, hR⟩ := mark_cons_nondig (l := suf) h10 h256
    exact ⟨R, by simp [hR]⟩
  | a :: pre, d, suf, hp, h10, h256 => by
    obtain ⟨R, hR⟩ := mark_first pre d suf (fun b hb => hp b (List.mem_cons_of_mem _ hb)) h10 h256
    refine ⟨R, ?_⟩
    rw [List.cons_append, mark_cons_dig (hp a (by simp)), hR, List.length_cons,
      show 8 * (pre.length + 1) = 8 + 8 * pre.length by omega, Nat.pow_add, Nat.mul_assoc]

/-- The trailing-zero count of a word `2^k * odd`. -/
theorem ctz_eq_of_toNat {w : Nat} {x : BitVec w} {k R : Nat}
    (h : x.toNat = 2 ^ k * (2 * R + 1)) : x.ctz.toNat = k := by
  have hbit : ∀ i, x.getLsbD i = (decide (i ≥ k) && (2 * R + 1).testBit (i - k)) := by
    intro i; rw [← BitVec.testBit_toNat, h, Nat.testBit_two_pow_mul]
  have hpos : 0 < 2 ^ k * (2 * R + 1) := Nat.mul_pos (Nat.two_pow_pos k) (by omega)
  have hx : x ≠ 0#w := by
    intro h0; rw [h0, BitVec.toNat_zero] at h; omega
  have hk1 : x.getLsbD k = true := by
    rw [hbit]; simp [Nat.testBit_zero]
  have h1 := BitVec.getLsbD_true_ctz_of_ne_zero hx
  rcases Nat.lt_trichotomy x.ctz.toNat k with hlt | heq | hgt
  · rw [hbit] at h1; simp [show ¬ (x.ctz.toNat ≥ k) by omega] at h1
  · exact heq
  · have := BitVec.getLsbD_false_of_lt_ctz hgt; rw [hk1] at this; contradiction

/-! ### Digit bytes -/

theorem isD_iff (b : BitVec 8) : IsD b ↔ (b ^^^ 0x30#8).toNat ≤ 9 := by
  unfold IsD; revert b; decide

theorem isD_sub (b : BitVec 8) (h : IsD b) : (b ^^^ 0x30#8).toNat = b.toNat - 0x30 := by
  unfold IsD at h; revert b h; decide

/-! ### The fold -/

/-- Step 1 of the fold: `(x * (1 + 10 * 2^8)) >>> 8`, then the mask `0x00ff00ff00ff00ff`. -/
theorem fold_s1 {X v0 v1 v2 v3 v4 v5 v6 v7 : Nat} (h0 : v0 ≤ 9) (h1 : v1 ≤ 9) (h2 : v2 ≤ 9)
    (h3 : v3 ≤ 9) (h4 : v4 ≤ 9) (h5 : v5 ≤ 9) (h6 : v6 ≤ 9) (h7 : v7 ≤ 9)
    (hx : X = v0 + 256 * (v1 + 256 * (v2 + 256 * (v3 + 256 * (v4 + 256 * (v5 + 256 * (v6 + 256 * (v7 +
      256 * 0)))))))) :
    X * 2561 % 18446744073709551616 / 256 &&& 71777214294589695 =
      (v1 + 10 * v0) + 65536 * (v3 + 10 * v2) + 4294967296 * (v5 + 10 * v4) +
        281474976710656 * (v7 + 10 * v6) := by
  obtain ⟨S, hS⟩ : ∃ S, S = (v1 + 10 * v0) + 256 * (v2 + 10 * v1) + 65536 * (v3 + 10 * v2) +
      16777216 * (v4 + 10 * v3) + 4294967296 * (v5 + 10 * v4) + 1099511627776 * (v6 + 10 * v5) +
      281474976710656 * (v7 + 10 * v6) + 72057594037927936 * 0 := ⟨_, rfl⟩
  have e1' : (v0 + 256 * S) / 256 = S := div_of_eq (r := v0) (by omega) (by omega)
  have e1 : X * 2561 % 18446744073709551616 = v0 + 256 * S :=
    mod_of_eq (q := 10 * v7) (by omega) (by omega)
  rw [e1, e1', hS]
  clear e1 e1' hS hx
  rw [and_m1] <;> omega

/-- Step 2 of the fold: `(w * (1 + 100 * 2^16)) >>> 16`, then the mask `0x0000ffff0000ffff`. -/
theorem fold_s2 {w0 w1 w2 w3 : Nat} (h0 : w0 ≤ 99) (h1 : w1 ≤ 99) (h2 : w2 ≤ 99) (h3 : w3 ≤ 99) :
    (w0 + 65536 * w1 + 4294967296 * w2 + 281474976710656 * w3) * 6553601 % 18446744073709551616 / 65536 &&&
      281470681808895 = (w1 + 100 * w0) + 4294967296 * (w3 + 100 * w2) := by
  obtain ⟨T, hT⟩ : ∃ T, T = (w1 + 100 * w0) + 65536 * (w2 + 100 * w1) + 4294967296 * (w3 + 100 * w2) +
      281474976710656 * 0 := ⟨_, rfl⟩
  have e2' : (w0 + 65536 * T) / 65536 = T := div_of_eq (r := w0) (by omega) (by omega)
  have e2 : (w0 + 65536 * w1 + 4294967296 * w2 + 281474976710656 * w3) * 6553601 % 18446744073709551616 =
      w0 + 65536 * T := mod_of_eq (q := 100 * w3) (by omega) (by omega)
  rw [e2, e2', hT]
  clear e2 e2' hT
  rw [and_m2] <;> omega

/-- Step 3 of the fold: `(u * (1 + 10000 * 2^32)) >>> 32`. -/
theorem fold_s3 {u0 u1 : Nat} (h0 : u0 ≤ 9999) (h1 : u1 ≤ 9999) :
    (u0 + 4294967296 * u1) * 42949672960001 % 18446744073709551616 / 4294967296 = u1 + 10000 * u0 := by
  have e3 : (u0 + 4294967296 * u1) * 42949672960001 % 18446744073709551616 =
      u0 + 4294967296 * (u1 + 10000 * u0) := mod_of_eq (q := 10000 * u1) (by omega) (by omega)
  rw [e3]
  exact div_of_eq (r := u0) (by omega) (by omega)

theorem fold_core {x : BitVec 64} {v0 v1 v2 v3 v4 v5 v6 v7 : Nat} (h0 : v0 ≤ 9) (h1 : v1 ≤ 9) (h2 : v2 ≤ 9)
    (h3 : v3 ≤ 9) (h4 : v4 ≤ 9) (h5 : v5 ≤ 9) (h6 : v6 ≤ 9) (h7 : v7 ≤ 9)
    (hx : x.toNat = hor [v0, v1, v2, v3, v4, v5, v6, v7]) :
    (fold x).toNat = decv [v0, v1, v2, v3, v4, v5, v6, v7] := by
  simp only [hor] at hx
  unfold fold
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_mul]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  rw [show (2561#64).toNat = 2561 from rfl, show (71777214294589695#64).toNat = 71777214294589695 from rfl,
    show (6553601#64).toNat = 6553601 from rfl, show (281470681808895#64).toNat = 281470681808895 from rfl,
    show (42949672960001#64).toNat = 42949672960001 from rfl]
  rw [show (2 : Nat) ^ 64 = 18446744073709551616 from rfl, show (2 : Nat) ^ 8 = 256 from rfl,
    show (2 : Nat) ^ 16 = 65536 from rfl, show (2 : Nat) ^ 32 = 4294967296 from rfl]
  rw [fold_s1 h0 h1 h2 h3 h4 h5 h6 h7 hx, fold_s2, fold_s3]
  · clear hx
    simp only [decv, List.foldl]
    omega
  all_goals (clear hx; omega)

theorem fold_gen {x : BitVec 64} (v : List Nat) (hl : v.length = 8) (h9 : ∀ a ∈ v, a ≤ 9)
    (hx : x.toNat = hor v) : fold x = BitVec.ofNat 64 (decv v) := by
  match v, hl with
  | [v0, v1, v2, v3, v4, v5, v6, v7], _ =>
    rw [← fold_core (h9 v0 (by simp)) (h9 v1 (by simp)) (h9 v2 (by simp)) (h9 v3 (by simp))
      (h9 v4 (by simp)) (h9 v5 (by simp)) (h9 v6 (by simp)) (h9 v7 (by simp)) hx]
    simp

theorem decv_rep0 (m : Nat) (t : List Nat) : decv (List.replicate m 0 ++ t) = decv t := by
  unfold decv
  rw [List.foldl_append]
  congr 1
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, List.foldl_cons, Nat.mul_zero, Nat.add_zero, ih]

theorem foldl_congr' {α β : Type} {f g : β → α → β} :
    ∀ (l : List α) (init : β), (∀ acc, ∀ a ∈ l, f acc a = g acc a) → l.foldl f init = l.foldl g init
  | [], _, _ => rfl
  | a :: l, init, h => by
    rw [List.foldl_cons, List.foldl_cons, h init a (by simp)]
    exact foldl_congr' l _ (fun acc b hb => h acc b (List.mem_cons_of_mem _ hb))

theorem val_eq_decv {bs : List (BitVec 8)} {n : Nat} (hn8 : n ≤ 8)
    (hd : ∀ i, i < n → ∀ (h : i < bs.length), IsD bs[i]) :
    val bs n = decv ((dl bs).take n) := by
  unfold val ConLeche.Json.digitsValue decv dl
  rw [List.foldl_map, ← List.map_take, List.take_take, Nat.min_eq_left hn8, List.foldl_map]
  apply foldl_congr'
  intro acc b hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  rw [List.getElem_take, UInt8.toNat_ofBitVec, isD_sub _ (hd i (by simp at hi; omega) _)]

/-! ## The lemmas -/

theorem mk_eq_zero_iff {bs : List (BitVec 8)} (h8 : 8 ≤ bs.length) :
    mk bs = 0#64 ↔ ∀ i (hi : i < 8), IsD (bs[i]'(by omega)) := by
  rw [← BitVec.toNat_inj, mk_toNat h8, BitVec.toNat_zero, mark_eq_zero_iff _ dl_lt,
    List.forall_mem_iff_forall_getElem]
  constructor
  · intro h i hi
    rw [isD_iff]
    have := h i (by rw [dl_length h8]; exact hi)
    rwa [dl_getElem] at this
  · intro h i hi
    rw [dl_getElem, ← isD_iff]
    exact h i (by rw [dl_length h8] at hi; exact hi)

theorem ctz_mk {bs : List (BitVec 8)} (h8 : 8 ≤ bs.length) {n : Nat} (hn : n < 8)
    (hd : ∀ i (hi : i < n), IsD (bs[i]'(by omega))) (hnd : ¬ IsD (bs[n]'(by omega))) :
    (mk bs).ctz.toNat = 8 * n + 7 := by
  have hlen := dl_length h8
  have hnl : n < (dl bs).length := by omega
  have hsplit : dl bs = (dl bs).take n ++ (dl bs)[n] :: (dl bs).drop (n + 1) := by
    rw [← List.drop_eq_getElem_cons, List.take_append_drop]
  have hpre : ∀ a ∈ (dl bs).take n, a ≤ 9 := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    simp only [List.length_take] at hi
    rw [List.getElem_take, dl_getElem, ← isD_iff]
    exact hd i (by omega)
  have hdn : 10 ≤ (dl bs)[n] := by
    rw [dl_getElem]; rw [isD_iff] at hnd; omega
  have hdn' : (dl bs)[n] < 256 := dl_lt _ (List.getElem_mem _)
  obtain ⟨R, hR⟩ := mark_first ((dl bs).take n) (dl bs)[n] ((dl bs).drop (n + 1)) hpre hdn hdn'
  rw [← hsplit, List.length_take, Nat.min_eq_left (by omega)] at hR
  apply ctz_eq_of_toNat (R := R)
  rw [mk_toNat h8, hR, Nat.pow_add, Nat.mul_assoc]
  congr 1
  simp only [Nat.reducePow]
  omega

theorem low8_eq_zero_iff {bs : List (BitVec 8)} (h8 : 8 ≤ bs.length) :
    BitVec.setWidth 8 (xw bs) = 0#8 ↔ bs[0]'(by omega) = 0x30#8 := by
  have key : BitVec.setWidth 8 (xw bs) = bs[0]'(by omega) ^^^ 0x30#8 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, xw_toNat h8]
    match bs, h8 with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, _ =>
      simp only [dl, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, hor,
        List.getElem_cons_zero, Nat.reducePow]
      have := (b0 ^^^ 0x30#8).isLt
      omega
  rw [key]
  have e : ∀ b : BitVec 8, (b ^^^ 0x30#8 = 0#8 ↔ b = 0x30#8) := by decide
  exact e _

theorem low16_eq_iff {bs : List (BitVec 8)} (h8 : 8 ≤ bs.length) :
    BitVec.setWidth 16 (xw bs) = 29#16 ↔ bs[0]'(by omega) = 0x2D#8 ∧ bs[1]'(by omega) = 0x30#8 := by
  have key : (BitVec.setWidth 16 (xw bs)).toNat =
      (bs[0]'(by omega) ^^^ 0x30#8).toNat + 256 * (bs[1]'(by omega) ^^^ 0x30#8).toNat := by
    rw [BitVec.toNat_setWidth, xw_toNat h8]
    match bs, h8 with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, _ =>
      simp only [dl, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, hor,
        List.getElem_cons_zero, List.getElem_cons_succ, Nat.reducePow]
      have := (b0 ^^^ 0x30#8).isLt
      have := (b1 ^^^ 0x30#8).isLt
      omega
  rw [← BitVec.toNat_inj, key, show (29#16).toNat = 29 from rfl]
  have e0 : ∀ b : BitVec 8, ((b ^^^ 0x30#8).toNat = 29 ↔ b = 0x2D#8) := by decide
  have e1 : ∀ b : BitVec 8, ((b ^^^ 0x30#8).toNat = 0 ↔ b = 0x30#8) := by decide
  rw [← e0, ← e1]
  have := (bs[0]'(by omega) ^^^ 0x30#8).isLt
  omega

theorem shifted_toNat {bs : List (BitVec 8)} (h8 : 8 ≤ bs.length) {n : Nat} (hn8 : n ≤ 8) :
    (xw bs <<< (64 - 8 * n)).toNat = hor (List.replicate (8 - n) 0 ++ (dl bs).take n) := by
  have hlen := dl_length h8
  have htl : ((dl bs).take n).length = n := by rw [List.length_take]; omega
  have hlt : hor ((dl bs).take n) < 2 ^ (8 * n) := by
    have := hor_lt ((dl bs).take n) (fun a ha => dl_lt a (List.mem_of_mem_take ha))
    rwa [htl] at this
  have hp : 2 ^ (8 * n) * 2 ^ (64 - 8 * n) = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
  have hb : hor ((dl bs).take n) * 2 ^ (64 - 8 * n) < 2 ^ 64 :=
    calc hor ((dl bs).take n) * 2 ^ (64 - 8 * n) < 2 ^ (8 * n) * 2 ^ (64 - 8 * n) :=
          Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)
      _ = 2 ^ 64 := hp
  rw [BitVec.toNat_shiftLeft, xw_toNat h8, Nat.shiftLeft_eq, hor_append, hor_rep0, Nat.zero_add,
    List.length_replicate, show 8 * (8 - n) = 64 - 8 * n by omega]
  conv => lhs; rw [← List.take_append_drop n (dl bs), hor_append, htl]
  rw [Nat.add_mul, Nat.mul_right_comm (2 ^ (8 * n)), hp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb,
    Nat.mul_comm]

theorem fold_upto {bs : List (BitVec 8)} (h8 : 8 ≤ bs.length) {n : Nat} (hn8 : n ≤ 8)
    (hd : ∀ i (hi : i < n), IsD (bs[i]'(by omega))) :
    fold (xw bs <<< (64 - 8 * n)) = BitVec.ofNat 64 (val bs n) := by
  have hlen := dl_length h8
  rw [fold_gen _ (by simp; omega) ?_ (shifted_toNat h8 hn8), decv_rep0,
    val_eq_decv hn8 (fun i hi _ => hd i hi)]
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · rw [List.eq_of_mem_replicate ha]; omega
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    simp only [List.length_take] at hi
    rw [List.getElem_take, dl_getElem, ← isD_iff]
    exact hd i (by omega)

theorem fold_short {bs : List (BitVec 8)} (h8 : 8 ≤ bs.length) {n : Nat} (h1 : 1 ≤ n) (hn : n < 8)
    (hd : ∀ i (hi : i < n), IsD (bs[i]'(by omega))) :
    fold (xw bs <<< (64 - 8 * n)) = BitVec.ofNat 64 (val bs n) :=
  fold_upto h8 (by omega) hd

theorem fold_eight {bs : List (BitVec 8)} (h8 : 8 ≤ bs.length)
    (hd : ∀ i (hi : i < 8), IsD (bs[i]'(by omega))) :
    fold (xw bs) = BitVec.ofNat 64 (val bs 8) := by
  have h := fold_upto h8 (n := 8) (by omega) hd
  rwa [show 64 - 8 * 8 = 0 from rfl, BitVec.shiftLeft_zero] at h

end ConLecheX86.Prove.F1.Swar
