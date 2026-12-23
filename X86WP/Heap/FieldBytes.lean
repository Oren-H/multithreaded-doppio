module

public import X86WP.Heap.Field

open Kraken.X64

@[expose] public section

namespace X86WP.Heap

open SepProp

/-! ## The value of a byte list -/

/-- The little-endian value of a byte list. -/
def leNat : List (BitVec 8) → Nat
  | [] => 0
  | b :: l => b.toNat + 256 * leNat l

@[simp] theorem leNat_nil : leNat [] = 0 := rfl

@[simp] theorem leNat_cons (b : BitVec 8) (l : List (BitVec 8)) : leNat (b :: l) = b.toNat + 256 * leNat l :=
  rfl

theorem leNat_lt (l : List (BitVec 8)) : leNat l < 2 ^ (8 * l.length) := by
  induction l with
  | nil => decide
  | cons b l ih =>
    rw [leNat_cons, List.length_cons, NatBytes.pow8_succ]
    have := b.isLt
    have : (2 : Nat) ^ 8 = 256 := rfl
    omega

theorem leNat_append (l1 l2 : List (BitVec 8)) :
    leNat (l1 ++ l2) = leNat l1 + 2 ^ (8 * l1.length) * leNat l2 := by
  induction l1 with
  | nil => simp
  | cons b l ih =>
    rw [List.cons_append, leNat_cons, leNat_cons, ih, List.length_cons, NatBytes.pow8_succ, Nat.mul_add,
      Nat.mul_assoc]
    omega

private theorem intOfBytes_map (l : List (BitVec 8)) :
    Int.ofBytes (l.map UInt8.ofBitVec) = (leNat l : Int) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, Int.ofBytes_cons, ih, leNat_cons]
    have : (UInt8.ofBitVec b).toNat = b.toNat := rfl
    rw [this]
    omega

/-- **The value of a load from a byte list**, as a natural number. -/
theorem toNat_wordOfBytes {w : Width} {l : List (BitVec 8)} (h : l.length ≤ w.bytes) :
    (wordOfBytes w l).toNat = leNat l := by
  unfold wordOfBytes
  rw [BitVec.toNat_ofInt, intOfBytes_map]
  have h1 := leNat_lt l
  have h2 : 2 ^ (8 * l.length) ≤ 2 ^ w.bits := Nat.pow_le_pow_right (by decide) (by cases w <;> simp at h ⊢ <;> omega)
  have h3 : ((leNat l : Int) % ((2 ^ w.bits : Nat) : Int)) = (leNat l : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
  rw [h3]
  rfl

/-- The bytes `k .. k+n-1` of a buffer are the field `[8k, 8k + 8n)` of its value. -/
theorem leNat_take_drop (bs : List (BitVec 8)) (k n : Nat) :
    leNat ((bs.drop k).take n) = fld (leNat bs) (8 * k) (8 * n) := by
  have e1 : leNat bs = leNat (bs.take k) + leNat (bs.drop k) * 2 ^ (8 * (bs.take k).length) := by
    rw [Nat.mul_comm, ← leNat_append, List.take_append_drop]
  have e2 : leNat (bs.drop k) = leNat ((bs.drop k).take n) +
      leNat ((bs.drop k).drop n) * 2 ^ (8 * ((bs.drop k).take n).length) := by
    rw [Nat.mul_comm, ← leNat_append, List.take_append_drop]
  have l1 := leNat_lt (bs.take k)
  have l2 := leNat_lt ((bs.drop k).take n)
  by_cases hk : k ≤ bs.length
  · have hl : (bs.take k).length = k := by rw [List.length_take]; omega
    rw [hl] at e1 l1
    rw [e1, fld_add_mul_high _ l1 (Nat.le_refl _), Nat.sub_self]
    rw [e2]
    by_cases hn : n ≤ (bs.drop k).length
    · have hl2 : ((bs.drop k).take n).length = n := by rw [List.length_take]; omega
      rw [hl2] at l2 ⊢
      rw [fld_add_mul_low _ _ (by omega), fld_zero_lo, Nat.mod_eq_of_lt l2]
    · have hd : (bs.drop k).drop n = [] := List.drop_eq_nil_of_le (by omega)
      rw [hd, leNat_nil, Nat.zero_mul, Nat.add_zero, fld_zero_lo, Nat.mod_eq_of_lt]
      exact Nat.lt_of_lt_of_le l2 (Nat.pow_le_pow_right (by decide) (by rw [List.length_take]; omega))
  · have hd : bs.drop k = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd, List.take_nil, leNat_nil, fld_of_lt]
    have hl : (bs.take k).length = bs.length := by rw [List.length_take]; omega
    have e3 : leNat bs = leNat (bs.take k) := by rw [e1, hd, leNat_nil, Nat.zero_mul, Nat.add_zero]
    rw [e3]
    exact Nat.lt_of_lt_of_le l1 (Nat.pow_le_pow_right (by decide) (by omega))

/-- The value of a buffer's tail. -/
theorem leNat_drop (bs : List (BitVec 8)) (k : Nat) : leNat (bs.drop k) = leNat bs / 2 ^ (8 * k) := by
  have e1 : leNat bs = leNat (bs.take k) + leNat (bs.drop k) * 2 ^ (8 * (bs.take k).length) := by
    rw [Nat.mul_comm, ← leNat_append, List.take_append_drop]
  have l1 := leNat_lt (bs.take k)
  by_cases hk : k ≤ bs.length
  · have hl : (bs.take k).length = k := by rw [List.length_take]; omega
    rw [hl] at e1 l1
    rw [e1, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt l1, Nat.zero_add]
  · have hd : bs.drop k = [] := List.drop_eq_nil_of_le (by omega)
    have hl : (bs.take k).length = bs.length := by rw [List.length_take]; omega
    rw [hd, leNat_nil, Nat.div_eq_of_lt]
    rw [e1, hd, leNat_nil, Nat.zero_mul, Nat.add_zero]
    exact Nat.lt_of_lt_of_le l1 (Nat.pow_le_pow_right (by decide) (by omega))

/-- A byte of a buffer's value is the buffer's byte (`0` past the end). -/
theorem fld_leNat_byte (bs : List (BitVec 8)) (i : Nat) : fld (leNat bs) (8 * i) 8 = (bs.getD i 0#8).toNat := by
  have e0 := leNat_take_drop bs i 1
  rw [Nat.mul_one] at e0
  rw [← e0]
  by_cases hi : i < bs.length
  · have e : (bs.drop i).take 1 = [bs[i]] := by
      rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero]
    rw [e, leNat_cons, leNat_nil, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    omega
  · rw [List.drop_eq_nil_of_le (by omega), List.take_nil, leNat_nil, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega), Option.getD_none]
    rfl

/-- The same at a bit offset `lo` that is a multiple of 8 (what `fld_simp` leaves). -/
theorem fld_leNat_byte' (bs : List (BitVec 8)) {lo : Nat} (h : lo % 8 = 0) :
    fld (leNat bs) lo 8 = (bs.getD (lo / 8) 0#8).toNat := by
  rw [← fld_leNat_byte]; congr 1; omega

/-- A one-byte load is the byte. -/
theorem wordOfBytes_W8 (bs : List (BitVec 8)) (k : Nat) :
    wordOfBytes .W8 ((bs.drop k).take 1) = bs.getD k 0#8 := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_wordOfBytes (by simp only [List.length_take, List.length_drop, Width.bytes]; omega),
    leNat_take_drop]
  exact fld_leNat_byte bs k

/-- The value of a prefix of a byte list as a field of the list's value. -/
theorem leNat_take (bs : List (BitVec 8)) (n : Nat) : leNat (bs.take n) = fld (leNat bs) 0 (8 * n) := by
  have := leNat_take_drop bs 0 n
  rw [List.drop_zero, Nat.mul_zero] at this
  exact this

/-! ## Stores into byte lists, flag results -/

/-- A read inside the window a store replaced. -/
theorem getD_replaceWindow_in (bs ys : List (BitVec 8)) {off n j : Nat} (d : BitVec 8)
    (hn : ys.length = n) (h1 : off ≤ j) (h2 : j < off + n) (hb : off ≤ bs.length) :
    (replaceWindow bs off n ys).getD j d = ys.getD (j - off) d := by
  subst hn
  simp only [replaceWindow, List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by simp only [List.length_take]; omega),
    List.getElem?_append_left (by simp only [List.length_take]; omega)]
  simp only [List.length_take, Nat.min_eq_left hb]

/-- A read outside the window a store replaced. -/
theorem getD_replaceWindow_out (bs ys : List (BitVec 8)) {off n j : Nat} (d : BitVec 8)
    (hn : ys.length = n) (h : j < off ∨ off + n ≤ j) (hb : off + n ≤ bs.length) :
    (replaceWindow bs off n ys).getD j d = bs.getD j d := by
  subst hn
  simp only [replaceWindow, List.getD_eq_getElem?_getD, List.append_assoc]
  rcases h with h | h
  · rw [List.getElem?_append_left (by simp only [List.length_take]; omega), List.getElem?_take_of_lt h]
  · rw [List.getElem?_append_right (by simp only [List.length_take]; omega),
      List.getElem?_append_right (by simp only [List.length_take]; omega), List.getElem?_drop]
    congr 2
    simp only [List.length_take]
    omega

/-- The byte a one-byte store writes. -/
theorem getD_bytesW_W8 (v d : BitVec 8) : (bytesW .W8 v).getD 0 d = v := by
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp (bytesW_length .W8 v)
  have h2 := wordOfBytes_bytesW .W8 v
  have h3 := wordOfBytes_W8 [b] 0
  rw [hb] at h2
  simp only [List.drop_zero, List.take_succ_cons, List.take_zero, List.getD_cons_zero] at h3
  rw [hb, List.getD_cons_zero, ← h2, h3]

/-- A byte-register write (`setcc`, `movb` into a register) keeps the high bytes. -/
theorem toNat_replaceLow {w n : Nat} (x : BitVec w) (v : BitVec n) (h : n ≤ w) :
    (x.replaceLow v).toNat = v.toNat + fld x.toNat n (w - n) * 2 ^ n := by
  have hv := v.isLt
  have hf := fld_lt x.toNat n (w - n)
  have hlt : v.toNat + fld x.toNat n (w - n) * 2 ^ n < 2 ^ w := by
    have : 2 ^ w = 2 ^ (w - n) * 2 ^ n := by rw [← Nat.pow_add]; congr 1; omega
    rw [this]
    have := Nat.mul_le_mul_right (2 ^ n) (Nat.succ_le_of_lt hf)
    rw [Nat.succ_mul] at this
    omega
  simp only [BitVec.replaceLow, BitVec.drop, BitVec.toNat_setWidth]
  change ((BitVec.extractLsb' n (w - n) x) ++ v).toNat % 2 ^ w = _
  rw [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq, mul_two_pow_lor _ hv,
    Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt hlt

/-- A compare's equality flag as a number. -/
theorem toNat_bv_beq {n : Nat} (a b : BitVec n) : (a == b).toNat = if a.toNat = b.toNat then 1 else 0 := by
  by_cases h : a = b
  · subst h; simp
  · have : a.toNat ≠ b.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    simp [h, this]

/-- A flag stored as a byte. -/
theorem toNat_ofNat_bool {n : Nat} (b : Bool) (h : 1 ≤ n) : (BitVec.ofNat n b.toNat).toNat = b.toNat := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := Bool.toNat_le b
  have : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) h
  omega

/-- A number `0` or `1` is its own low field. -/
theorem fld_ite01 (p : Prop) [Decidable p] {n : Nat} (h : 1 ≤ n) :
    fld (if p then 1 else 0) 0 n = if p then 1 else 0 := by
  have : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) h
  rw [fld_zero_lo]
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · exact Nat.zero_mod _

/-- A flag stored as a byte, after the flag became a number. -/
theorem toNat_ofNat_ite01 (p : Prop) [Decidable p] {n : Nat} (h : 1 ≤ n) :
    (BitVec.ofNat n (if p then 1 else 0)).toNat = if p then 1 else 0 := by
  have : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) h
  rw [BitVec.toNat_ofNat]
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · exact Nat.zero_mod _

/-- A number `0` or `1` modulo a modulus of at least `2`. -/
theorem ite01_mod (p : Prop) [Decidable p] {m : Nat} (h : 2 ≤ m) :
    (if p then 1 else 0) % m = if p then 1 else 0 := by
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · exact Nat.zero_mod _

/-- The low bytes of a register value modulo a literal power of two. -/
theorem add_mul_pow_mod {a b k m : Nat} (h : 2 ^ k = m) : (a + b * 2 ^ k) % m = a % m := by
  subst h; exact Nat.add_mul_mod_self_right a b _

end X86WP.Heap
