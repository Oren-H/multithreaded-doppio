module

public import X86WP.Heap.Narrow
public import X86WP.Rules.Window
public meta import X86WP.Attr
public import X86WP.Attr

open Kraken.X64

@[expose] public section

namespace X86WP.Heap

open SepProp

/-! ## Word lists split around one cell -/

namespace WordList

theorem ofNat_mul8 (i : Nat) : BitVec.ofNat 64 i * 8#64 = BitVec.ofNat 64 (8 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm]

theorem addr_succ (a : BitVec 64) (k : Nat) :
    a + 8#64 + BitVec.ofNat 64 (8 * k) = a + BitVec.ofNat 64 (8 * (k + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (8 * (k + 1))
  rw [BitVec.ofNat_add_ofNat]
  congr 1
  omega

theorem words_append (ptr : BitVec 64) (ws1 ws2 : List (BitVec 64)) :
    (ptr ↦₆₄* (ws1 ++ ws2)) =
      (ptr ↦₆₄* ws1) ∗ ((ptr + BitVec.ofNat 64 (8 * ws1.length)) ↦₆₄* ws2) := by
  induction ws1 generalizing ptr with
  | nil => simp [pointsToWords64_nil, emp_sepConj]
  | cons w ws1 ih =>
    simp only [List.cons_append, pointsToWords64_cons, List.length_cons, ih (ptr + 8#64), sepConj_assoc]
    rw [addr_succ]

theorem wordsRO_append (ptr : BitVec 64) (ws1 ws2 : List (BitVec 64)) :
    (ptr ↦₆₄ᵣ* (ws1 ++ ws2)) =
      (ptr ↦₆₄ᵣ* ws1) ∗ ((ptr + BitVec.ofNat 64 (8 * ws1.length)) ↦₆₄ᵣ* ws2) := by
  induction ws1 generalizing ptr with
  | nil => simp [pointsToWords64RO_nil, emp_sepConj]
  | cons w ws1 ih =>
    simp only [List.cons_append, pointsToWords64RO_cons, List.length_cons, ih (ptr + 8#64), sepConj_assoc]
    rw [addr_succ]

/-- An owned word list is its cell `j` and the rest. -/
theorem words_cell (a : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (hj : j < ws.length) :
    (a ↦₆₄* ws) = ((a + BitVec.ofNat 64 (8 * j)) ↦₆₄ ws.getD j 0#64) ∗
      ((a ↦₆₄* ws.take j) ∗ ((a + BitVec.ofNat 64 (8 * j) + 8#64) ↦₆₄* ws.drop (j + 1))) := by
  conv => lhs; rw [← List.take_append_drop j ws]
  rw [words_append, List.drop_eq_getElem_cons hj, pointsToWords64_cons, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt hj), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    Option.getD_some, sepConj_left_comm]

/-- A read-only word list is its cell `j` and the rest. -/
theorem wordsRO_cell (a : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (hj : j < ws.length) :
    (a ↦₆₄ᵣ* ws) = ((a + BitVec.ofNat 64 (8 * j)) ↦₆₄ᵣ ws.getD j 0#64) ∗
      ((a ↦₆₄ᵣ* ws.take j) ∗ ((a + BitVec.ofNat 64 (8 * j) + 8#64) ↦₆₄ᵣ* ws.drop (j + 1))) := by
  conv => lhs; rw [← List.take_append_drop j ws]
  rw [wordsRO_append, List.drop_eq_getElem_cons hj, pointsToWords64RO_cons, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt hj), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    Option.getD_some, sepConj_left_comm]

/-- After a store of `v` into cell `j`, the split form folds back to `ws.set j v`. -/
theorem words_cell_set (a : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (hj : j < ws.length) (v : BitVec 64) :
    ((a + BitVec.ofNat 64 (8 * j)) ↦₆₄ v) ∗
      ((a ↦₆₄* ws.take j) ∗ ((a + BitVec.ofNat 64 (8 * j) + 8#64) ↦₆₄* ws.drop (j + 1))) =
      (a ↦₆₄* ws.set j v) := by
  have hj' : j < (ws.set j v).length := by rw [List.length_set]; exact hj
  rw [words_cell a (ws.set j v) j hj', List.take_set_of_le (Nat.le_refl j),
    List.drop_set_of_lt (Nat.lt_succ_self j), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj',
    Option.getD_some, List.getElem_set_self]

theorem addr_idx {a ea : BitVec 64} {off : Nat} (hk : (ea - a).toNat = off) (hal : off % 8 = 0) :
    ea = a + BitVec.ofNat 64 (8 * (off / 8)) := by
  rw [X86WP.eq_add_of_toNat hk]; congr 2; omega

/-- The address of byte `off % 8` of word `off / 8`. -/
theorem addr_idx_at {a ea : BitVec 64} {off : Nat} (hk : (ea - a).toNat = off) :
    ea = a + BitVec.ofNat 64 (8 * (off / 8)) + BitVec.ofNat 64 (off % 8) := by
  rw [X86WP.eq_add_of_toNat hk, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega

end WordList

theorem MemWr.weaken {M M' M'' : DataMem → Prop} {a : BitVec 64} {w : Width} {v : w.type}
    (h : X86WP.MemWr M a w v M') (hw : ∀ m, M' m → M'' m) : X86WP.MemWr M a w v M'' :=
  fun m hm => ⟨(h m hm).1, hw _ (h m hm).2⟩

/-! ## Little-endian bytes of natural numbers (general, no case split) -/

namespace NatBytes

theorem pow8_succ (k : Nat) : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by
  rw [show 8 * (k + 1) = 8 + 8 * k by omega, Nat.pow_add]

theorem pow8_add (a b : Nat) : 2 ^ (8 * (a + b)) = 2 ^ (8 * a) * 2 ^ (8 * b) := by
  rw [Nat.mul_add, Nat.pow_add]

theorem toBytes_mod (k N : Nat) : Nat.toBytes k (N % 2 ^ (8 * k)) = Nat.toBytes k N := by
  induction k generalizing N with
  | zero => rfl
  | succ k ih =>
    simp only [Nat.toBytes, Nat.take]
    congr 1
    · congr 1
      rw [pow8_succ, Nat.mod_mul_right_mod]
    · rw [← ih (N / 256), ← ih (N % _ / 256), pow8_succ, Nat.mod_mul_right_div_self, Nat.mod_mod]

theorem toBytes_append (a b N : Nat) :
    Nat.toBytes (a + b) N = Nat.toBytes a N ++ Nat.toBytes b (N / 2 ^ (8 * a)) := by
  induction a generalizing N with
  | zero => simp [Nat.toBytes]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [Nat.toBytes, List.cons_append, ih, pow8_succ, Nat.div_div_eq_div_mul]

theorem take_toBytes (k n N : Nat) (h : k ≤ n) : (Nat.toBytes n N).take k = Nat.toBytes k N := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [toBytes_append, List.take_left' (Nat.toBytes_length _ _)]

theorem drop_toBytes (k n N : Nat) (h : k ≤ n) :
    (Nat.toBytes n N).drop k = Nat.toBytes (n - k) (N / 2 ^ (8 * k)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [toBytes_append, List.drop_left' (Nat.toBytes_length _ _), Nat.add_sub_cancel_left]

/-- The three parts of a word after a narrow store: the bytes below `o`, `n` bytes of `V`, the bytes of `X`
from `o + n` on. -/
theorem toBytes_put (X V o n m : Nat) (hV : V < 2 ^ (8 * n)) :
    Nat.toBytes (o + n + m) (X % 2 ^ (8 * o) + V * 2 ^ (8 * o) + X / 2 ^ (8 * (o + n)) * 2 ^ (8 * (o + n))) =
      Nat.toBytes o X ++ Nat.toBytes n V ++ Nat.toBytes m (X / 2 ^ (8 * (o + n))) := by
  rw [toBytes_append, toBytes_append]
  have hP : 0 < 2 ^ (8 * o) := Nat.two_pow_pos _
  have hQ : 0 < 2 ^ (8 * n) := Nat.two_pow_pos _
  rw [pow8_add]
  generalize hPd : 2 ^ (8 * o) = P at *
  generalize hQd : 2 ^ (8 * n) = Q at *
  generalize X / (P * Q) = H
  have hlo : X % P < P := Nat.mod_lt _ hP
  have hid : X % P + V * P + H * (P * Q) = X % P + P * (V + H * Q) := by
    simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc]
  have hmid : X % P + V * P < P * Q := by
    have : V * P ≤ (Q - 1) * P := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.sub_mul, Nat.one_mul] at this
    have h2 : P ≤ Q * P := Nat.le_mul_of_pos_left _ hQ
    rw [Nat.mul_comm P]; omega
  have e1 : (X % P + V * P + H * (P * Q)) / P = V + H * Q := by
    rw [hid, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hlo, Nat.zero_add]
  have e0 : (X % P + V * P + H * (P * Q)) % P = X % P := by
    rw [hid, Nat.add_mul_mod_self_left, Nat.mod_mod]
  have e2 : (X % P + V * P + H * (P * Q)) / (P * Q) = H := by
    rw [Nat.add_mul_div_right _ _ (Nat.mul_pos hP hQ), Nat.div_eq_of_lt hmid, Nat.zero_add]
  rw [e1, e2, ← toBytes_mod o (X % P + V * P + H * (P * Q)), hPd, e0, ← hPd, toBytes_mod,
    ← toBytes_mod n (V + H * Q), hQd, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hV]

/-- The word after a narrow store fits: no wrap. -/
theorem put_lt (X V o n m : Nat) (hX : X < 2 ^ (8 * (o + n + m))) (hV : V < 2 ^ (8 * n)) :
    X % 2 ^ (8 * o) + V * 2 ^ (8 * o) + X / 2 ^ (8 * (o + n)) * 2 ^ (8 * (o + n)) < 2 ^ (8 * (o + n + m)) := by
  have hP : 0 < 2 ^ (8 * o) := Nat.two_pow_pos _
  have hQ : 0 < 2 ^ (8 * n) := Nat.two_pow_pos _
  have hR : 0 < 2 ^ (8 * m) := Nat.two_pow_pos _
  rw [pow8_add (o + n) m, pow8_add o n] at *
  generalize 2 ^ (8 * o) = P at *
  generalize 2 ^ (8 * n) = Q at *
  generalize 2 ^ (8 * m) = R at *
  have hlo : X % P < P := Nat.mod_lt _ hP
  have hmid : X % P + V * P < P * Q := by
    have : V * P ≤ (Q - 1) * P := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.sub_mul, Nat.one_mul] at this
    have h2 : P ≤ Q * P := Nat.le_mul_of_pos_left _ hQ
    rw [Nat.mul_comm P]; omega
  have hH : X / (P * Q) < R := by
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hP hQ), Nat.mul_comm R]; exact hX
  have h4 : (X / (P * Q) + 1) * (P * Q) ≤ R * (P * Q) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul, Nat.mul_comm R] at h4
  omega

/-- Kraken's bytes of a value of width `w` are the little-endian bytes of its natural number. -/
theorem bytesW_eq_toBytes (w : Width) (v : w.type) :
    bytesW w v = (Nat.toBytes w.bytes v.toNat).map UInt8.toBitVec := by
  unfold bytesW
  congr 1
  cases w
  · rw [← Int.toBytes_emod, show Width.bytes .W8 = 1 from rfl, toInt_take 1 v, int_toBytes_natCast]
  · rw [← Int.toBytes_emod, show Width.bytes .W16 = 2 from rfl, toInt_take 2 v, int_toBytes_natCast]
  · rw [← Int.toBytes_emod, show Width.bytes .W32 = 4 from rfl, toInt_take 4 v, int_toBytes_natCast]
  · rw [← Int.toBytes_emod, show Width.bytes .W64 = 8 from rfl, toInt_take 8 v, int_toBytes_natCast]

end NatBytes

/-! ## A narrow store into a 64-bit word: `putW` -/

def putW (x : BitVec 64) (o : Nat) (w : Width) (v : w.type) : BitVec 64 :=
  BitVec.ofNat 64 (x.toNat % 2 ^ (8 * o) + v.toNat * 2 ^ (8 * o) +
    x.toNat / 2 ^ (8 * (o + w.bytes)) * 2 ^ (8 * (o + w.bytes)))

theorem Width.bits_eq (w : Width) : w.bits = 8 * w.bytes := by cases w <;> rfl

/-- **The value of a word after a narrow store**, as a natural number (the three parts fit: no wrap). -/
theorem toNat_putW (x : BitVec 64) (o : Nat) (w : Width) (v : w.type) (h : o + w.bytes ≤ 8) :
    (putW x o w v).toNat = x.toNat % 2 ^ (8 * o) + v.toNat * 2 ^ (8 * o) +
      x.toNat / 2 ^ (8 * (o + w.bytes)) * 2 ^ (8 * (o + w.bytes)) := by
  unfold putW
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have hv : v.toNat < 2 ^ (8 * w.bytes) := by rw [← Width.bits_eq]; exact v.isLt
  have e : 64 = 8 * (o + w.bytes + (8 - (o + w.bytes))) := by omega
  have hx : x.toNat < 2 ^ (8 * (o + w.bytes + (8 - (o + w.bytes)))) := by rw [← e]; exact x.isLt
  exact Nat.lt_of_lt_of_eq (NatBytes.put_lt _ _ _ _ _ hx hv) (by rw [← e])

theorem bytesW_putW (x : BitVec 64) (o : Nat) (w : Width) (v : w.type) (h : o + w.bytes ≤ 8) :
    bytesW .W64 (putW x o w v) = replaceWindow (bytesW .W64 x) o w.bytes (bytesW w v) := by
  have hv : v.toNat < 2 ^ (8 * w.bytes) := by rw [← Width.bits_eq]; exact v.isLt
  rw [NatBytes.bytesW_eq_toBytes, NatBytes.bytesW_eq_toBytes, NatBytes.bytesW_eq_toBytes, toNat_putW x o w v h]
  have e : Width.bytes .W64 = o + w.bytes + (8 - (o + w.bytes)) := by
    show 8 = _; omega
  rw [e, NatBytes.toBytes_put _ _ _ _ _ hv]
  unfold replaceWindow
  rw [← List.map_take, ← List.map_drop, ← e, NatBytes.take_toBytes _ _ _ (by show o ≤ 8; omega),
    NatBytes.drop_toBytes _ _ _ (by show o + w.bytes ≤ 8; omega), List.map_append, List.map_append]

/-- A full-width store at offset 0 is the stored word. -/
theorem putW_W64 (x v : BitVec 64) : putW x 0 .W64 v = v := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_putW x 0 .W64 v (by decide)]
  simp only [Width.bytes, Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.mul_one, Nat.zero_add]
  have := v.isLt; have := x.isLt
  rw [Nat.div_eq_of_lt (by simpa using x.isLt)]; simp

/-! ## Lists of 32-bit cells -/

/-- `a ↦₃₂* vs`: the 32-bit cells `vs` at `a`, `a + 4`, ... (the analogue of `↦₆₄*`). -/
def pointsToWords32 (a : BitVec 64) : List (BitVec 32) → SepProp
  | [] => emp
  | v :: vs => (a ↦₃₂ v) ∗ pointsToWords32 (a + 4#64) vs

infix:70 " ↦₃₂* " => pointsToWords32

theorem pointsToWords32_nil (a : BitVec 64) : (a ↦₃₂* []) = emp := rfl
theorem pointsToWords32_cons (a : BitVec 64) (v : BitVec 32) (vs : List (BitVec 32)) :
    (a ↦₃₂* (v :: vs)) = ((a ↦₃₂ v) ∗ ((a + 4#64) ↦₃₂* vs)) := rfl

namespace WordList

theorem addr4_succ (a : BitVec 64) (k : Nat) :
    a + 4#64 + BitVec.ofNat 64 (4 * k) = a + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  change BitVec.ofNat 64 4 + BitVec.ofNat 64 (4 * k) = BitVec.ofNat 64 (4 * (k + 1))
  rw [BitVec.ofNat_add_ofNat]; congr 1; omega

theorem words32_append (a : BitVec 64) (xs ys : List (BitVec 32)) :
    (a ↦₃₂* (xs ++ ys)) = (a ↦₃₂* xs) ∗ ((a + BitVec.ofNat 64 (4 * xs.length)) ↦₃₂* ys) := by
  induction xs generalizing a with
  | nil => simp [pointsToWords32_nil, emp_sepConj]
  | cons v xs ih =>
    simp only [List.cons_append, pointsToWords32_cons, List.length_cons, ih (a + 4#64), sepConj_assoc]
    rw [addr4_succ]

theorem words32_cell (a : BitVec 64) (vs : List (BitVec 32)) (j : Nat) (hj : j < vs.length) :
    (a ↦₃₂* vs) = ((a + BitVec.ofNat 64 (4 * j)) ↦₃₂ vs.getD j 0#32) ∗
      ((a ↦₃₂* vs.take j) ∗ ((a + BitVec.ofNat 64 (4 * j) + 4#64) ↦₃₂* vs.drop (j + 1))) := by
  conv => lhs; rw [← List.take_append_drop j vs]
  rw [words32_append, List.drop_eq_getElem_cons hj, pointsToWords32_cons, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt hj), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    Option.getD_some, sepConj_left_comm]

theorem words32_cell_set (a : BitVec 64) (vs : List (BitVec 32)) (j : Nat) (hj : j < vs.length) (v : BitVec 32) :
    ((a + BitVec.ofNat 64 (4 * j)) ↦₃₂ v) ∗
      ((a ↦₃₂* vs.take j) ∗ ((a + BitVec.ofNat 64 (4 * j) + 4#64) ↦₃₂* vs.drop (j + 1))) =
      (a ↦₃₂* vs.set j v) := by
  have hj' : j < (vs.set j v).length := by rw [List.length_set]; exact hj
  rw [words32_cell a (vs.set j v) j hj', List.take_set_of_le (Nat.le_refl j),
    List.drop_set_of_lt (Nat.lt_succ_self j), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj',
    Option.getD_some, List.getElem_set_self]

theorem addr_idx4 {a ea : BitVec 64} {off : Nat} (hk : (ea - a).toNat = off) (hal : off % 4 = 0) :
    ea = a + BitVec.ofNat 64 (4 * (off / 4)) := by
  rw [X86WP.eq_add_of_toNat hk]; congr 2; omega

end WordList

namespace WordList

theorem ix_addr (a idx : BitVec 64) (c : Nat) :
    a + idx * 8#64 + BitVec.ofNat 64 c =
      a + BitVec.ofNat 64 (8 * (idx.toNat + c / 8)) + BitVec.ofNat 64 (c % 8) := by
  rw [BitVec.add_assoc, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  have := idx.isLt
  omega

theorem ix_addr0 (a idx : BitVec 64) : a + idx * 8#64 = a + BitVec.ofNat 64 (8 * idx.toNat) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  have := idx.isLt
  omega

theorem ix4_addr (a idx : BitVec 64) (c : Nat) (hc : c % 4 = 0) :
    a + idx * 4#64 + BitVec.ofNat 64 c = a + BitVec.ofNat 64 (4 * (idx.toNat + c / 4)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  have := idx.isLt
  omega

theorem ix4_addr0 (a idx : BitVec 64) : a + idx * 4#64 = a + BitVec.ofNat 64 (4 * idx.toNat) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  have := idx.isLt
  omega

end WordList

private theorem pts64_of_bytes' (a y : BitVec 64) : (a ↦ₛ bytesW .W64 y) = (a ↦₆₄ y) := (ptsW_eq .W64 a y).symm

theorem MemRd.of_words64_word {P F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} {j o : Nat} {w : Width}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hin : o + w.bytes ≤ 8) (hj : j < ws.length) :
    X86WP.MemRd (Satisfies P) (a + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 o) w
      ((ws.getD j 0#64 >>> (8 * o)).setWidth w.bits) := by
  rw [WordList.words_cell a ws _ hj, sepConj_assoc] at h
  have := MemRd.of_pts64_at (off := o) h hin
  rwa [wordOfBytes_bytesW64 _ _ _ hin] at this

theorem MemRd.of_words64RO_word {P F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} {j o : Nat} {w : Width}
    (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (hin : o + w.bytes ≤ 8) (hj : j < ws.length) :
    X86WP.MemRd (Satisfies P) (a + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 o) w
      ((ws.getD j 0#64 >>> (8 * o)).setWidth w.bits) := by
  rw [WordList.wordsRO_cell a ws _ hj, sepConj_assoc] at h
  have := MemRd.of_pts64RO_at (off := o) h hin
  rwa [wordOfBytes_bytesW64 _ _ _ hin] at this

/-- Store of any width at byte `o` of word `j` of a word list: the word becomes `putW`. -/
theorem MemWr.of_words64_word {P F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} {j o : Nat} {w : Width}
    {v : w.type} (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hin : o + w.bytes ≤ 8) (hj : j < ws.length) :
    X86WP.MemWr (Satisfies P) (a + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 o) w v
      (Satisfies ((a ↦₆₄* ws.set j (putW (ws.getD j 0#64) o w v)) ∗ F)) := by
  rw [WordList.words_cell a ws _ hj, sepConj_assoc, ← pts64_of_bytes'] at h
  refine MemWr.weaken (MemWr.of_bytes_at (v := v) h (by rw [bytesW_length]; exact hin)) ?_
  intro m hm
  rw [← bytesW_putW _ _ _ _ hin, pts64_of_bytes', ← sepConj_assoc, WordList.words_cell_set a ws _ hj] at hm
  exact hm

/-- A 64-bit store into word `j` of a word list. -/
theorem MemWr.of_words64_word64 {P F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} {j : Nat}
    {v : BitVec 64} (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hj : j < ws.length) :
    X86WP.MemWr (Satisfies P) (a + BitVec.ofNat 64 (8 * j)) .W64 v (Satisfies ((a ↦₆₄* ws.set j v) ∗ F)) := by
  rw [WordList.words_cell a ws _ hj, sepConj_assoc] at h
  refine MemWr.weaken (MemWr.of_pts64 (v := v) h) ?_
  intro m hm
  rw [← sepConj_assoc, WordList.words_cell_set a ws _ hj v] at hm
  exact hm

namespace WordList

theorem ix1_addr (a idx : BitVec 64) (c : Nat) (h : idx.toNat + c < 2 ^ 64) :
    a + idx + BitVec.ofNat 64 c =
      a + BitVec.ofNat 64 (8 * ((idx.toNat + c) / 8)) + BitVec.ofNat 64 ((idx.toNat + c) % 8) := by
  rw [BitVec.add_assoc, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end WordList

/-- `e` is `a + idx * s + c` (the operand `c(%a,%idx,s)`, normalised). -/
def IxForm (e a idx : BitVec 64) (s c : Nat) : Prop := e = a + idx * BitVec.ofNat 64 s + BitVec.ofNat 64 c
/-- `e` is `a + idx * s` (the operand `(%a,%idx,s)`, normalised). -/
def Ix0Form (e a idx : BitVec 64) (s : Nat) : Prop := e = a + idx * BitVec.ofNat 64 s
/-- `e` is `a + idx + c` (the operand `c(%a,%idx)`, scale 1, normalised). -/
def Ix1Form (e a idx : BitVec 64) (c : Nat) : Prop := e = a + idx + BitVec.ofNat 64 c

@[xside] theorem IxForm.intro (a idx : BitVec 64) (s c : Nat) :
    IxForm (a + idx * BitVec.ofNat 64 s + BitVec.ofNat 64 c) a idx s c := rfl
@[xside] theorem Ix0Form.intro (a idx : BitVec 64) (s : Nat) : Ix0Form (a + idx * BitVec.ofNat 64 s) a idx s := rfl
@[xside] theorem Ix1Form.intro (a idx : BitVec 64) (c : Nat) : Ix1Form (a + idx + BitVec.ofNat 64 c) a idx c := rfl

theorem getD_set_eq {α : Type} (l : List α) (j : Nat) (v d : α) (h : j < l.length) :
    (l.set j v).getD j d = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

@[xside] theorem MemRd.of_words64_ix_at_set {P F : SepProp} {a idx ea e : BitVec 64} {ws : List (BitVec 64)}
    {c j o : Nat} {w : Width} {y : BitVec 64} (hk : ea = e) (hf : IxForm e a idx 8 c)
    (hj : idx.toNat + c / 8 = j) (ho : c % 8 = o) (h : P ⊢ (a ↦₆₄* ws.set j y) ∗ F) (hin : o + w.bytes ≤ 8)
    (hb : j < ws.length) :
    X86WP.MemRd (Satisfies P) ea w ((y >>> (8 * o)).setWidth w.bits) := by
  subst hk; simp only [IxForm] at hf; subst hf
  rw [WordList.ix_addr, hj, ho]
  have := MemRd.of_words64_word (j := j) h hin (by rw [List.length_set]; exact hb)
  rwa [getD_set_eq _ _ _ _ hb] at this

@[xside] theorem MemRd.of_words64_ix0_low_set {P F : SepProp} {a idx ea e : BitVec 64} {ws : List (BitVec 64)}
    {w : Width} {y : BitVec 64} (hk : ea = e) (hf : Ix0Form e a idx 8) (h : P ⊢ (a ↦₆₄* ws.set idx.toNat y) ∗ F)
    (hb : idx.toNat < ws.length) :
    X86WP.MemRd (Satisfies P) ea w (y.setWidth w.bits) := by
  subst hk; simp only [Ix0Form] at hf; subst hf
  have := MemRd.of_words64_word (o := 0) (w := w) (j := idx.toNat) h (by cases w <;> decide)
    (by rw [List.length_set]; exact hb)
  rw [getD_set_eq _ _ _ _ hb] at this
  rw [WordList.ix_addr0]
  simpa using this

@[xside] theorem MemWr.of_words64_ix_at_set {P F : SepProp} {a idx ea e : BitVec 64} {ws : List (BitVec 64)}
    {c j o : Nat} {w : Width} {v : w.type} {y : BitVec 64} (hk : ea = e) (hf : IxForm e a idx 8 c)
    (hj : idx.toNat + c / 8 = j) (ho : c % 8 = o) (h : P ⊢ (a ↦₆₄* ws.set j y) ∗ F) (hin : o + w.bytes ≤ 8)
    (hb : j < ws.length) :
    X86WP.MemWr (Satisfies P) ea w v (Satisfies ((a ↦₆₄* ws.set j (putW y o w v)) ∗ F)) := by
  subst hk; simp only [IxForm] at hf; subst hf
  rw [WordList.ix_addr, hj, ho]
  have := MemWr.of_words64_word (j := j) (v := v) h hin (by rw [List.length_set]; exact hb)
  rwa [getD_set_eq _ _ _ _ hb, List.set_set] at this

@[xside] theorem MemWr.of_words64_ix0_low_set {P F : SepProp} {a idx ea e : BitVec 64} {ws : List (BitVec 64)}
    {w : Width} {v : w.type} {y : BitVec 64} (hk : ea = e) (hf : Ix0Form e a idx 8)
    (h : P ⊢ (a ↦₆₄* ws.set idx.toNat y) ∗ F) (hin : w.bytes ≤ 8) (hb : idx.toNat < ws.length) :
    X86WP.MemWr (Satisfies P) ea w v (Satisfies ((a ↦₆₄* ws.set idx.toNat (putW y 0 w v)) ∗ F)) := by
  subst hk; simp only [Ix0Form] at hf; subst hf
  have := MemWr.of_words64_word (o := 0) (j := idx.toNat) (v := v) h (by omega)
    (by rw [List.length_set]; exact hb)
  rw [getD_set_eq _ _ _ _ hb, List.set_set] at this
  rw [WordList.ix_addr0]
  simpa using this

@[xside] theorem MemRd.of_words32_ix_set {P F : SepProp} {a idx ea e : BitVec 64} {vs : List (BitVec 32)}
    {c j : Nat} {y : BitVec 32} (hk : ea = e) (hf : IxForm e a idx 4 c) (hj : idx.toNat + c / 4 = j)
    (hc : c % 4 = 0) (h : P ⊢ (a ↦₃₂* vs.set j y) ∗ F) (hb : j < vs.length) :
    X86WP.MemRd (Satisfies P) ea .W32 y := by
  subst hk; simp only [IxForm] at hf; subst hf
  rw [WordList.ix4_addr a idx c hc, hj]
  have hb' : j < (vs.set j y).length := by rw [List.length_set]; exact hb
  rw [WordList.words32_cell a _ _ hb', sepConj_assoc, getD_set_eq _ _ _ _ hb] at h
  exact MemRd.of_pts32 h

@[xside] theorem MemRd.of_words32_ix0_set {P F : SepProp} {a idx ea e : BitVec 64} {vs : List (BitVec 32)}
    {y : BitVec 32} (hk : ea = e) (hf : Ix0Form e a idx 4) (h : P ⊢ (a ↦₃₂* vs.set idx.toNat y) ∗ F)
    (hb : idx.toNat < vs.length) :
    X86WP.MemRd (Satisfies P) ea .W32 y := by
  subst hk; simp only [Ix0Form] at hf; subst hf
  rw [WordList.ix4_addr0]
  have hb' : idx.toNat < (vs.set idx.toNat y).length := by rw [List.length_set]; exact hb
  rw [WordList.words32_cell a _ _ hb', sepConj_assoc, getD_set_eq _ _ _ _ hb] at h
  exact MemRd.of_pts32 h

@[xside] theorem MemRd.of_words64_ix1_at_set {P F : SepProp} {a idx ea e : BitVec 64} {ws : List (BitVec 64)}
    {c j o : Nat} {w : Width} {y : BitVec 64} (hk : ea = e) (hf : Ix1Form e a idx c) (hw : idx.toNat + c < 2 ^ 64)
    (hj : (idx.toNat + c) / 8 = j) (ho : (idx.toNat + c) % 8 = o) (h : P ⊢ (a ↦₆₄* ws.set j y) ∗ F)
    (hin : o + w.bytes ≤ 8) (hb : j < ws.length) :
    X86WP.MemRd (Satisfies P) ea w ((y >>> (8 * o)).setWidth w.bits) := by
  subst hk; simp only [Ix1Form] at hf; subst hf
  rw [WordList.ix1_addr _ _ _ hw, hj, ho]
  have := MemRd.of_words64_word (j := j) h hin (by rw [List.length_set]; exact hb)
  rwa [getD_set_eq _ _ _ _ hb] at this

/-- `movq c(%a,%idx,8), r`: a 64-bit load at a scaled index (`c % 8 = 0`). -/
@[xside] theorem MemRd.of_words64_ix {P F : SepProp} {a idx ea e : BitVec 64} {ws : List (BitVec 64)} {c j : Nat}
    (hk : ea = e) (hf : IxForm e a idx 8 c) (hj : idx.toNat + c / 8 = j) (hc : c % 8 = 0) (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hb : j < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W64 (ws.getD j 0#64) := by
  subst hk; simp only [IxForm] at hf; subst hf
  subst hj
  have := MemRd.of_words64_word (o := 0) (w := .W64) h (by decide) hb
  rw [WordList.ix_addr, hc]
  simpa using this

/-- `movq (%a,%idx,8), r`. -/
@[xside] theorem MemRd.of_words64_ix0 {P F : SepProp} {a idx ea e : BitVec 64} {ws : List (BitVec 64)}
    (hk : ea = e) (hf : Ix0Form e a idx 8) (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hb : idx.toNat < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W64 (ws.getD idx.toNat 0#64) := by
  subst hk; simp only [Ix0Form] at hf; subst hf
  have := MemRd.of_words64_word (o := 0) (w := .W64) h (by decide) hb
  rw [WordList.ix_addr0]
  simpa using this

/-- `movl c(%a,%idx,8)`, `movzwl`, `movzbl`: a narrow load at byte `c % 8` of word `idx + c / 8`. -/
@[xside] theorem MemRd.of_words64_ix_at {P F : SepProp} {a idx ea e : BitVec 64} {ws : List (BitVec 64)}
    {c j o : Nat} {w : Width} (hk : ea = e) (hf : IxForm e a idx 8 c) (hj : idx.toNat + c / 8 = j) (ho : c % 8 = o) (h : P ⊢ (a ↦₆₄* ws) ∗ F)
    (hin : o + w.bytes ≤ 8) (hb : j < ws.length) :
    X86WP.MemRd (Satisfies P) ea w ((ws.getD j 0#64 >>> (8 * o)).setWidth w.bits) := by
  subst hk; simp only [IxForm] at hf; subst hf
  rw [WordList.ix_addr, hj, ho]
  exact MemRd.of_words64_word h hin hb

/-- `movl (%a,%idx,8)`, `movzbl (%a,%idx,8)`: a narrow load at byte 0 of word `idx`. -/
@[xside] theorem MemRd.of_words64_ix0_low {P F : SepProp} {a idx ea e : BitVec 64} {ws : List (BitVec 64)} {w : Width}
    (hk : ea = e) (hf : Ix0Form e a idx 8) (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hb : idx.toNat < ws.length) :
    X86WP.MemRd (Satisfies P) ea w ((ws.getD idx.toNat 0#64).setWidth w.bits) := by
  subst hk; simp only [Ix0Form] at hf; subst hf
  have := MemRd.of_words64_word (o := 0) (w := w) h (by cases w <;> decide) hb
  rw [WordList.ix_addr0]
  simpa using this

/-- A 64-bit load at a scaled index of a read-only word list. -/
@[xside] theorem MemRd.of_words64RO_ix {P F : SepProp} {a idx ea e : BitVec 64} {ws : List (BitVec 64)} {c j : Nat}
    (hk : ea = e) (hf : IxForm e a idx 8 c) (hj : idx.toNat + c / 8 = j) (hc : c % 8 = 0) (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (hb : j < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W64 (ws.getD j 0#64) := by
  subst hk; simp only [IxForm] at hf; subst hf
  subst hj
  have := MemRd.of_words64RO_word (o := 0) (w := .W64) h (by decide) hb
  rw [WordList.ix_addr, hc]
  simpa using this

@[xside] theorem MemRd.of_words64RO_ix0 {P F : SepProp} {a idx ea e : BitVec 64} {ws : List (BitVec 64)}
    (hk : ea = e) (hf : Ix0Form e a idx 8) (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (hb : idx.toNat < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W64 (ws.getD idx.toNat 0#64) := by
  subst hk; simp only [Ix0Form] at hf; subst hf
  have := MemRd.of_words64RO_word (o := 0) (w := .W64) h (by decide) hb
  rw [WordList.ix_addr0]
  simpa using this

@[xside] theorem MemRd.of_words64RO_ix_at {P F : SepProp} {a idx ea e : BitVec 64} {ws : List (BitVec 64)}
    {c j o : Nat} {w : Width} (hk : ea = e) (hf : IxForm e a idx 8 c) (hj : idx.toNat + c / 8 = j) (ho : c % 8 = o) (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F)
    (hin : o + w.bytes ≤ 8) (hb : j < ws.length) :
    X86WP.MemRd (Satisfies P) ea w ((ws.getD j 0#64 >>> (8 * o)).setWidth w.bits) := by
  subst hk; simp only [IxForm] at hf; subst hf
  rw [WordList.ix_addr, hj, ho]
  exact MemRd.of_words64RO_word h hin hb

@[xside] theorem MemRd.of_words64RO_ix0_low {P F : SepProp} {a idx ea e : BitVec 64} {ws : List (BitVec 64)}
    {w : Width} (hk : ea = e) (hf : Ix0Form e a idx 8) (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (hb : idx.toNat < ws.length) :
    X86WP.MemRd (Satisfies P) ea w ((ws.getD idx.toNat 0#64).setWidth w.bits) := by
  subst hk; simp only [Ix0Form] at hf; subst hf
  have := MemRd.of_words64RO_word (o := 0) (w := w) h (by cases w <;> decide) hb
  rw [WordList.ix_addr0]
  simpa using this

/-- `movq r, c(%a,%idx,8)`: a 64-bit store at a scaled index (`c % 8 = 0`). -/
@[xside] theorem MemWr.of_words64_ix {P F : SepProp} {a idx ea e : BitVec 64} {ws : List (BitVec 64)} {c j : Nat}
    {v : BitVec 64} (hk : ea = e) (hf : IxForm e a idx 8 c) (hj : idx.toNat + c / 8 = j) (hc : c % 8 = 0) (h : P ⊢ (a ↦₆₄* ws) ∗ F)
    (hb : j < ws.length) :
    X86WP.MemWr (Satisfies P) ea .W64 v (Satisfies ((a ↦₆₄* ws.set j v) ∗ F)) := by
  subst hk; simp only [IxForm] at hf; subst hf
  have e : a + idx * 8#64 + BitVec.ofNat 64 c = a + BitVec.ofNat 64 (8 * j) := by
    rw [WordList.ix_addr, hc, hj]; simp
  rw [e]
  exact MemWr.of_words64_word64 h hb

@[xside] theorem MemWr.of_words64_ix0 {P F : SepProp} {a idx ea e : BitVec 64} {ws : List (BitVec 64)}
    {v : BitVec 64} (hk : ea = e) (hf : Ix0Form e a idx 8) (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hb : idx.toNat < ws.length) :
    X86WP.MemWr (Satisfies P) ea .W64 v (Satisfies ((a ↦₆₄* ws.set idx.toNat v) ∗ F)) := by
  subst hk; simp only [Ix0Form] at hf; subst hf
  rw [WordList.ix_addr0]
  exact MemWr.of_words64_word64 h hb

/-- `movl r, c(%a,%idx,8)`, `movb`, `movw`: a narrow store at byte `c % 8` of word `idx + c / 8`; exactly the
stored bytes change. -/
@[xside] theorem MemWr.of_words64_ix_at {P F : SepProp} {a idx ea e : BitVec 64} {ws : List (BitVec 64)}
    {c j o : Nat} {w : Width} {v : w.type} (hk : ea = e) (hf : IxForm e a idx 8 c) (hj : idx.toNat + c / 8 = j) (ho : c % 8 = o)
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hin : o + w.bytes ≤ 8) (hb : j < ws.length) :
    X86WP.MemWr (Satisfies P) ea w v
      (Satisfies ((a ↦₆₄* ws.set j (putW (ws.getD j 0#64) o w v)) ∗ F)) := by
  subst hk; simp only [IxForm] at hf; subst hf
  rw [WordList.ix_addr, hj, ho]
  exact MemWr.of_words64_word h hin hb

@[xside] theorem MemWr.of_words64_ix0_low {P F : SepProp} {a idx ea e : BitVec 64} {ws : List (BitVec 64)}
    {w : Width} {v : w.type} (hk : ea = e) (hf : Ix0Form e a idx 8) (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hin : w.bytes ≤ 8) (hb : idx.toNat < ws.length) :
    X86WP.MemWr (Satisfies P) ea w v
      (Satisfies ((a ↦₆₄* ws.set idx.toNat (putW (ws.getD idx.toNat 0#64) 0 w v)) ∗ F)) := by
  subst hk; simp only [Ix0Form] at hf; subst hf
  have := MemWr.of_words64_word (o := 0) (v := v) h (by omega) hb
  rw [WordList.ix_addr0]
  simpa using this

/-- `movl c(%a,%idx,4)`: a 32-bit load at a scaled index of a list of 32-bit cells (`c % 4 = 0`). -/
@[xside] theorem MemRd.of_words32_ix {P F : SepProp} {a idx ea e : BitVec 64} {vs : List (BitVec 32)} {c j : Nat}
    (hk : ea = e) (hf : IxForm e a idx 4 c) (hj : idx.toNat + c / 4 = j) (hc : c % 4 = 0) (h : P ⊢ (a ↦₃₂* vs) ∗ F) (hb : j < vs.length) :
    X86WP.MemRd (Satisfies P) ea .W32 (vs.getD j 0#32) := by
  subst hk; simp only [IxForm] at hf; subst hf
  rw [WordList.ix4_addr a idx c hc, hj]
  rw [WordList.words32_cell a vs _ hb, sepConj_assoc] at h
  exact MemRd.of_pts32 h

@[xside] theorem MemRd.of_words32_ix0 {P F : SepProp} {a idx ea e : BitVec 64} {vs : List (BitVec 32)}
    (hk : ea = e) (hf : Ix0Form e a idx 4) (h : P ⊢ (a ↦₃₂* vs) ∗ F) (hb : idx.toNat < vs.length) :
    X86WP.MemRd (Satisfies P) ea .W32 (vs.getD idx.toNat 0#32) := by
  subst hk; simp only [Ix0Form] at hf; subst hf
  rw [WordList.ix4_addr0]
  rw [WordList.words32_cell a vs _ hb, sepConj_assoc] at h
  exact MemRd.of_pts32 h

/-- `movl r, c(%a,%idx,4)`: a 32-bit store at a scaled index of a list of 32-bit cells. -/
@[xside] theorem MemWr.of_words32_ix {P F : SepProp} {a idx ea e : BitVec 64} {vs : List (BitVec 32)} {c j : Nat}
    {v : BitVec 32} (hk : ea = e) (hf : IxForm e a idx 4 c) (hj : idx.toNat + c / 4 = j) (hc : c % 4 = 0) (h : P ⊢ (a ↦₃₂* vs) ∗ F)
    (hb : j < vs.length) :
    X86WP.MemWr (Satisfies P) ea .W32 v
      (Satisfies ((a ↦₃₂* vs.set j v) ∗ F)) := by
  subst hk; simp only [IxForm] at hf; subst hf
  rw [WordList.ix4_addr a idx c hc, hj]
  rw [WordList.words32_cell a vs _ hb, sepConj_assoc] at h
  refine MemWr.weaken (MemWr.of_pts32 (v := v) h) ?_
  intro m hm
  rw [← sepConj_assoc, WordList.words32_cell_set a vs _ hb v] at hm
  exact hm

@[xside] theorem MemWr.of_words32_ix0 {P F : SepProp} {a idx ea e : BitVec 64} {vs : List (BitVec 32)}
    {v : BitVec 32} (hk : ea = e) (hf : Ix0Form e a idx 4) (h : P ⊢ (a ↦₃₂* vs) ∗ F) (hb : idx.toNat < vs.length) :
    X86WP.MemWr (Satisfies P) ea .W32 v (Satisfies ((a ↦₃₂* vs.set idx.toNat v) ∗ F)) := by
  subst hk; simp only [Ix0Form] at hf; subst hf
  rw [WordList.ix4_addr0]
  rw [WordList.words32_cell a vs _ hb, sepConj_assoc] at h
  refine MemWr.weaken (MemWr.of_pts32 (v := v) h) ?_
  intro m hm
  rw [← sepConj_assoc, WordList.words32_cell_set a vs _ hb v] at hm
  exact hm

@[xside] theorem MemRd.of_words64_ix1_at {P F : SepProp} {a idx ea e : BitVec 64} {ws : List (BitVec 64)}
    {c j o : Nat} {w : Width} (hk : ea = e) (hf : Ix1Form e a idx c) (hw : idx.toNat + c < 2 ^ 64)
    (hj : (idx.toNat + c) / 8 = j) (ho : (idx.toNat + c) % 8 = o) (h : P ⊢ (a ↦₆₄* ws) ∗ F)
    (hin : o + w.bytes ≤ 8) (hb : j < ws.length) :
    X86WP.MemRd (Satisfies P) ea w ((ws.getD j 0#64 >>> (8 * o)).setWidth w.bits) := by
  subst hk; simp only [Ix1Form] at hf; subst hf
  rw [WordList.ix1_addr _ _ _ hw, hj, ho]
  exact MemRd.of_words64_word h hin hb

@[xside] theorem MemRd.of_words64RO_ix1_at {P F : SepProp} {a idx ea e : BitVec 64} {ws : List (BitVec 64)}
    {c j o : Nat} {w : Width} (hk : ea = e) (hf : Ix1Form e a idx c) (hw : idx.toNat + c < 2 ^ 64)
    (hj : (idx.toNat + c) / 8 = j) (ho : (idx.toNat + c) % 8 = o) (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F)
    (hin : o + w.bytes ≤ 8) (hb : j < ws.length) :
    X86WP.MemRd (Satisfies P) ea w ((ws.getD j 0#64 >>> (8 * o)).setWidth w.bits) := by
  subst hk; simp only [Ix1Form] at hf; subst hf
  rw [WordList.ix1_addr _ _ _ hw, hj, ho]
  exact MemRd.of_words64RO_word h hin hb

@[xside] theorem MemWr.of_words64_ix1_at {P F : SepProp} {a idx ea e : BitVec 64} {ws : List (BitVec 64)}
    {c j o : Nat} {w : Width} {v : w.type} (hk : ea = e) (hf : Ix1Form e a idx c) (hw : idx.toNat + c < 2 ^ 64)
    (hj : (idx.toNat + c) / 8 = j) (ho : (idx.toNat + c) % 8 = o) (h : P ⊢ (a ↦₆₄* ws) ∗ F)
    (hin : o + w.bytes ≤ 8) (hb : j < ws.length) :
    X86WP.MemWr (Satisfies P) ea w v (Satisfies ((a ↦₆₄* ws.set j (putW (ws.getD j 0#64) o w v)) ∗ F)) := by
  subst hk; simp only [Ix1Form] at hf; subst hf
  rw [WordList.ix1_addr _ _ _ hw, hj, ho]
  exact MemWr.of_words64_word h hin hb

/-- A 64-bit load inside a word list. -/
@[xside] theorem MemRd.of_words64_in {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {off : Nat}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 8 = 0) (hoff : off / 8 < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W64 (ws.getD (off / 8) 0#64) := by
  rw [WordList.addr_idx hk hal]
  rw [WordList.words_cell a ws _ hoff, sepConj_assoc] at h
  exact MemRd.of_pts64 h

/-- A load of any width at the start of a word of a word list: the word's low bits. -/
@[xside] theorem MemRd.of_words64_in_low {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {off : Nat}
    {w : Width} (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 8 = 0)
    (hoff : off / 8 < ws.length) :
    X86WP.MemRd (Satisfies P) ea w ((ws.getD (off / 8) 0#64).setWidth w.bits) := by
  rw [WordList.addr_idx hk hal]
  rw [WordList.words_cell a ws _ hoff, sepConj_assoc] at h
  exact MemRd.of_pts64_low h

/-- A 64-bit store inside a word list. -/
@[xside] theorem MemWr.of_words64_in {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {off : Nat}
    {v : BitVec 64} (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 8 = 0)
    (hoff : off / 8 < ws.length) :
    X86WP.MemWr (Satisfies P) ea .W64 v (Satisfies ((a ↦₆₄* ws.set (off / 8) v) ∗ F)) := by
  rw [WordList.addr_idx hk hal]
  rw [WordList.words_cell a ws _ hoff, sepConj_assoc] at h
  refine MemWr.weaken (MemWr.of_pts64 (v := v) h) ?_
  intro m hm
  rw [← sepConj_assoc, WordList.words_cell_set a ws _ hoff v] at hm
  exact hm

/-- **A narrow load at any byte of a word of a word list** (`movl 4(%r15,%rdi,8)`, `movzwl 2(..)`,
`movzbl 1(..)`): the word shifted right by the byte offset, cut to the width. -/
@[xside] theorem MemRd.of_words64_in_at {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {off : Nat}
    {w : Width} (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hk : (ea - a).toNat = off) (hin : off % 8 + w.bytes ≤ 8)
    (hoff : off / 8 < ws.length) :
    X86WP.MemRd (Satisfies P) ea w ((ws.getD (off / 8) 0#64 >>> (8 * (off % 8))).setWidth w.bits) := by
  rw [WordList.addr_idx_at hk]
  rw [WordList.words_cell a ws _ hoff, sepConj_assoc] at h
  have := MemRd.of_pts64_at (off := off % 8) h hin
  rwa [wordOfBytes_bytesW64 _ _ _ hin] at this

private theorem pts64_of_bytes (a y : BitVec 64) : (a ↦ₛ bytesW .W64 y) = (a ↦₆₄ y) := (ptsW_eq .W64 a y).symm

/-- **A narrow store at any byte of a word of a word list** (`movl %ecx, 4(%r15,%rcx,8)`, `movb %al, 1(..)`):
the word with exactly the stored bytes replaced (`putW`), the rest of the list and the frame kept. -/
@[xside] theorem MemWr.of_words64_in_at {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {off : Nat}
    {w : Width} {v : w.type} (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hk : (ea - a).toNat = off)
    (hin : off % 8 + w.bytes ≤ 8) (hoff : off / 8 < ws.length) :
    X86WP.MemWr (Satisfies P) ea w v
      (Satisfies ((a ↦₆₄* ws.set (off / 8) (putW (ws.getD (off / 8) 0#64) (off % 8) w v)) ∗ F)) := by
  rw [WordList.addr_idx_at hk]
  rw [WordList.words_cell a ws _ hoff, sepConj_assoc, ← pts64_of_bytes] at h
  refine MemWr.weaken (MemWr.of_bytes_at (v := v) h (by rw [bytesW_length]; exact hin)) ?_
  intro m hm
  rw [← bytesW_putW _ _ _ _ hin, pts64_of_bytes, ← sepConj_assoc, WordList.words_cell_set a ws _ hoff] at hm
  exact hm

/-- A 64-bit load inside a read-only word list. -/
@[xside] theorem MemRd.of_words64RO_in {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {off : Nat}
    (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 8 = 0) (hoff : off / 8 < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W64 (ws.getD (off / 8) 0#64) := by
  rw [WordList.addr_idx hk hal]
  rw [WordList.wordsRO_cell a ws _ hoff, sepConj_assoc] at h
  exact MemRd.of_pts64RO h

/-- A narrow load at any byte of a word of a read-only word list. -/
@[xside] theorem MemRd.of_words64RO_in_at {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)}
    {off : Nat} {w : Width} (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (hk : (ea - a).toNat = off)
    (hin : off % 8 + w.bytes ≤ 8) (hoff : off / 8 < ws.length) :
    X86WP.MemRd (Satisfies P) ea w ((ws.getD (off / 8) 0#64 >>> (8 * (off % 8))).setWidth w.bits) := by
  rw [WordList.addr_idx_at hk]
  rw [WordList.wordsRO_cell a ws _ hoff, sepConj_assoc] at h
  have := MemRd.of_pts64RO_at (off := off % 8) h hin
  rwa [wordOfBytes_bytesW64 _ _ _ hin] at this

/-- A 32-bit load inside a list of 32-bit cells. -/
@[xside] theorem MemRd.of_words32_in {P F : SepProp} {a ea : BitVec 64} {vs : List (BitVec 32)} {off : Nat}
    (h : P ⊢ (a ↦₃₂* vs) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 4 = 0) (hoff : off / 4 < vs.length) :
    X86WP.MemRd (Satisfies P) ea .W32 (vs.getD (off / 4) 0#32) := by
  rw [WordList.addr_idx4 hk hal]
  rw [WordList.words32_cell a vs _ hoff, sepConj_assoc] at h
  exact MemRd.of_pts32 h

/-- A 32-bit store inside a list of 32-bit cells. -/
@[xside] theorem MemWr.of_words32_in {P F : SepProp} {a ea : BitVec 64} {vs : List (BitVec 32)} {off : Nat}
    {v : BitVec 32} (h : P ⊢ (a ↦₃₂* vs) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 4 = 0)
    (hoff : off / 4 < vs.length) :
    X86WP.MemWr (Satisfies P) ea .W32 v (Satisfies ((a ↦₃₂* vs.set (off / 4) v) ∗ F)) := by
  rw [WordList.addr_idx4 hk hal]
  rw [WordList.words32_cell a vs _ hoff, sepConj_assoc] at h
  refine MemWr.weaken (MemWr.of_pts32 (v := v) h) ?_
  intro m hm
  rw [← sepConj_assoc, WordList.words32_cell_set a vs _ hoff v] at hm
  exact hm

/-! ## One 64-bit cell (a state-block word at a literal offset): narrow access at any byte (tried last) -/

/-- A narrow load at byte `off` of a 64-bit cell (`movl 156(%r14)` on `(r14 + 152) ↦₆₄ x`). -/
@[xside] theorem MemRd.of_pts64_in {P F : SepProp} {a ea x : BitVec 64} {off : Nat} {w : Width}
    (h : P ⊢ (a ↦₆₄ x) ∗ F) (hk : (ea - a).toNat = off) (hin : off + w.bytes ≤ 8) :
    X86WP.MemRd (Satisfies P) ea w ((x >>> (8 * off)).setWidth w.bits) := by
  rw [X86WP.eq_add_of_toNat hk]
  have := MemRd.of_pts64_at (off := off) h hin
  rwa [wordOfBytes_bytesW64 _ _ _ hin] at this

/-- A narrow load at byte `off` of a read-only 64-bit cell. -/
@[xside] theorem MemRd.of_pts64RO_in {P F : SepProp} {a ea x : BitVec 64} {off : Nat} {w : Width}
    (h : P ⊢ (a ↦₆₄ᵣ x) ∗ F) (hk : (ea - a).toNat = off) (hin : off + w.bytes ≤ 8) :
    X86WP.MemRd (Satisfies P) ea w ((x >>> (8 * off)).setWidth w.bits) := by
  rw [X86WP.eq_add_of_toNat hk]
  have := MemRd.of_pts64RO_at (off := off) h hin
  rwa [wordOfBytes_bytesW64 _ _ _ hin] at this

/-- **A narrow store at byte `off` of a 64-bit cell**: the cell holds `putW x off w v`. -/
@[xside] theorem MemWr.of_pts64_in {P F : SepProp} {a ea x : BitVec 64} {off : Nat} {w : Width} {v : w.type}
    (h : P ⊢ (a ↦₆₄ x) ∗ F) (hk : (ea - a).toNat = off) (hin : off + w.bytes ≤ 8) :
    X86WP.MemWr (Satisfies P) ea w v (Satisfies ((a ↦₆₄ putW x off w v) ∗ F)) := by
  rw [X86WP.eq_add_of_toNat hk]
  rw [← pts64_of_bytes] at h
  refine MemWr.weaken (MemWr.of_bytes_at (v := v) h (by rw [bytesW_length]; exact hin)) ?_
  intro m hm
  rw [← bytesW_putW _ _ _ _ hin, pts64_of_bytes] at hm
  exact hm

attribute [xnorm] List.length_set

attribute [xnorm] List.set_set Nat.add_zero

/-- The offset of an address from its own base (the generic side lemmas compute `(ea - a).toNat`). -/
@[xnorm] theorem add_sub_self' (a b : BitVec 64) : a + b - a = b := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

@[xnorm] theorem add_add_sub_self (a b c : BitVec 64) : a + b + c - a = b + c := by
  rw [BitVec.add_assoc, add_sub_self']

end X86WP.Heap
