import ConLecheX86.F2.Store.Views2
import X86WP.Heap.Store
import X86WP.Heap.Words
import X86WP.Heap.Field

open Kraken.X64

open X86WP.Heap SepProp

namespace ConLecheX86.Prove.Store

/-! ## A list with units `j`, `j + 1` set (the list after a 64-bit store) -/

/-- Unit `j` of a list with units `j`, `j + 1` set. -/
theorem getD_pair_loU (us : List (BitVec 32)) (j : Nat) (lo hi : BitVec 32) (hj : j + 1 < us.length) :
    ((us.set j lo).set (j + 1) hi).getD j 0#32 = lo := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega),
    Option.getD_some]

/-- Unit `j + 1` of a list with units `j`, `j + 1` set. -/
theorem getD_pair_hiU (us : List (BitVec 32)) (j : Nat) (lo hi : BitVec 32) (hj : j + 1 < us.length) :
    ((us.set j lo).set (j + 1) hi).getD (j + 1) 0#32 = hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp only [List.length_set]; omega),
    Option.getD_some]

/-- Any other unit of a list with units `j`, `j + 1` set. -/
theorem getD_pair_neU (us : List (BitVec 32)) (j k : Nat) (lo hi : BitVec 32) (h0 : k ≠ j) (h1 : k ≠ j + 1) :
    ((us.set j lo).set (j + 1) hi).getD k 0#32 = us.getD k 0#32 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
    ← List.getD_eq_getElem?_getD]

/-- The 64-bit word at unit `j` of a list with units `j`, `j + 1` set. -/
theorem u64At_pair_setU (us : List (BitVec 32)) (j : Nat) (lo hi : BitVec 32) (hj : j + 1 < us.length) :
    u64At ((us.set j lo).set (j + 1) hi) j = hi ++ lo := by
  unfold u64At
  rw [show (0 : BitVec 32) = 0#32 from rfl, getD_pair_loU us j lo hi hj, getD_pair_hiU us j lo hi hj]

/-- **The 64-bit word at unit `j` after a 64-bit store of `y` there is `y`.** -/
theorem u64At_set_halvesU (us : List (BitVec 32)) (j : Nat) (y : BitVec 64) (hj : j + 1 < us.length) :
    u64At ((us.set j (y.extractLsb' 0 32)).set (j + 1) (y.extractLsb' 32 32)) j = y := by
  rw [u64At_pair_setU us j _ _ hj]
  exact BitVec.extractLsb'_append_extractLsb' (w := 32) (len := 32)

/-- The list of a store over units `j`, `j + 1` of a list where they were set before: the new halves only. -/
theorem pair_set_pairU (us : List (BitVec 32)) (j : Nat) (lo hi lo' hi' : BitVec 32) :
    ((((us.set j lo).set (j + 1) hi).set j lo').set (j + 1) hi') = (us.set j lo').set (j + 1) hi' := by
  have hc : ((us.set j lo).set (j + 1) hi).set j lo' = ((us.set j lo).set j lo').set (j + 1) hi :=
    (List.set_comm lo' hi (l := us.set j lo) (by omega : j ≠ j + 1)).symm
  rw [hc, List.set_set, List.set_set]

/-! ## The unit list around one unit and around two units -/

namespace WordsU

theorem addr_pair (A : BitVec 64) : A + 4#64 + 4#64 = A + 8#64 := by
  rw [BitVec.add_assoc]; rfl

/-- The low half of `u64At us j` is unit `j`. -/
theorem u64At_lo (us : List (BitVec 32)) (j : Nat) : (u64At us j).extractLsb' 0 32 = us.getD j 0#32 := by
  unfold u64At; exact BitVec.extractLsb'_append_eq_right

/-- The high half of `u64At us j` is unit `j + 1`. -/
theorem u64At_hi (us : List (BitVec 32)) (j : Nat) : (u64At us j).extractLsb' 32 32 = us.getD (j + 1) 0#32 := by
  unfold u64At; exact BitVec.extractLsb'_append_eq_left

/-- **A unit list is units `j`, `j + 1` as ONE 64-bit cell of value `u64At us j`, and the rest.** -/
theorem words32_pair (a : BitVec 64) (us : List (BitVec 32)) (j : Nat) (hj : j + 1 < us.length) :
    X86WP.Heap.pointsToWords32 a us = ((a + BitVec.ofNat 64 (4 * j)) ↦₆₄ u64At us j) ∗
      (X86WP.Heap.pointsToWords32 a (us.take j) ∗
        X86WP.Heap.pointsToWords32 (a + BitVec.ofNat 64 (4 * j) + 8#64) (us.drop (j + 2))) := by
  have hj0 : j < us.length := by omega
  have hd : us.drop (j + 1) = us[j + 1] :: us.drop (j + 2) := List.drop_eq_getElem_cons hj
  have e2 : us.getD (j + 1) 0#32 = us[j + 1] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rw [X86WP.Heap.WordList.words32_cell a us j hj0, hd, X86WP.Heap.pointsToWords32_cons, addr_pair,
    pointsTo64_halves, u64At_lo, u64At_hi, e2, sepConj_assoc]
  congr 1
  rw [sepConj_left_comm]

/-- After a 64-bit store of `v` over units `j`, `j + 1`, the split form folds back to the list with both units set
to the halves of `v`. -/
theorem words32_pair_set (a : BitVec 64) (us : List (BitVec 32)) (j : Nat) (hj : j + 1 < us.length) (v : BitVec 64) :
    ((a + BitVec.ofNat 64 (4 * j)) ↦₆₄ v) ∗
      (X86WP.Heap.pointsToWords32 a (us.take j) ∗
        X86WP.Heap.pointsToWords32 (a + BitVec.ofNat 64 (4 * j) + 8#64) (us.drop (j + 2))) =
      X86WP.Heap.pointsToWords32 a ((us.set j (v.extractLsb' 0 32)).set (j + 1) (v.extractLsb' 32 32)) := by
  have hj' : j + 1 < ((us.set j (v.extractLsb' 0 32)).set (j + 1) (v.extractLsb' 32 32)).length := by
    simp only [List.length_set]; exact hj
  rw [words32_pair a _ j hj', List.take_set_of_le (by omega), List.take_set_of_le (Nat.le_refl j),
    List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega), u64At_set_halvesU us j v hj]

theorem pts32_of_bytes (a : BitVec 64) (y : BitVec 32) : (a ↦ₛ bytesW .W32 y) = (a ↦₃₂ y) :=
  (ptsW_eq .W32 a y).symm

/-- The address of byte `off % 4` of unit `off / 4`. -/
theorem addr_idx4_at {a ea : BitVec 64} {off : Nat} (hk : (ea - a).toNat = off) :
    ea = a + BitVec.ofNat 64 (4 * (off / 4)) + BitVec.ofNat 64 (off % 4) := by
  rw [X86WP.eq_add_of_toNat hk, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega

/-- The address of byte `c % 4` of unit `idx + c / 4`. -/
theorem ix4_addr_at (a idx : BitVec 64) (c : Nat) :
    a + idx * 4#64 + BitVec.ofNat 64 c =
      a + BitVec.ofNat 64 (4 * (idx.toNat + c / 4)) + BitVec.ofNat 64 (c % 4) := by
  rw [BitVec.add_assoc, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  have := idx.isLt
  omega

end WordsU

/-! ## A narrow store into a unit: `putU` (the library's `putW`, for a 32-bit cell) -/

def putU (x : BitVec 32) (o : Nat) (w : Width) (v : w.type) : BitVec 32 :=
  BitVec.ofNat 32 (x.toNat % 2 ^ (8 * o) + v.toNat * 2 ^ (8 * o) +
    x.toNat / 2 ^ (8 * (o + w.bytes)) * 2 ^ (8 * (o + w.bytes)))

/-- **The value of a unit after a narrow store**, as a natural number (the three parts fit: no wrap). -/
theorem toNat_putU (x : BitVec 32) (o : Nat) (w : Width) (v : w.type) (h : o + w.bytes ≤ 4) :
    (putU x o w v).toNat = x.toNat % 2 ^ (8 * o) + v.toNat * 2 ^ (8 * o) +
      x.toNat / 2 ^ (8 * (o + w.bytes)) * 2 ^ (8 * (o + w.bytes)) := by
  unfold putU
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have hv : v.toNat < 2 ^ (8 * w.bytes) := by rw [← Width.bits_eq]; exact v.isLt
  have e : 32 = 8 * (o + w.bytes + (4 - (o + w.bytes))) := by omega
  have hx : x.toNat < 2 ^ (8 * (o + w.bytes + (4 - (o + w.bytes)))) := by rw [← e]; exact x.isLt
  exact Nat.lt_of_lt_of_eq (NatBytes.put_lt _ _ _ _ _ hx hv) (by rw [← e])

theorem bytesW_putU (x : BitVec 32) (o : Nat) (w : Width) (v : w.type) (h : o + w.bytes ≤ 4) :
    bytesW .W32 (putU x o w v) = replaceWindow (bytesW .W32 x) o w.bytes (bytesW w v) := by
  have hv : v.toNat < 2 ^ (8 * w.bytes) := by rw [← Width.bits_eq]; exact v.isLt
  rw [NatBytes.bytesW_eq_toBytes, NatBytes.bytesW_eq_toBytes, NatBytes.bytesW_eq_toBytes, toNat_putU x o w v h]
  have e : Width.bytes .W32 = o + w.bytes + (4 - (o + w.bytes)) := by
    show 4 = _; omega
  rw [e, NatBytes.toBytes_put _ _ _ _ _ hv]
  unfold replaceWindow
  rw [← List.map_take, ← List.map_drop, ← e, NatBytes.take_toBytes _ _ _ (by show o ≤ 4; omega),
    NatBytes.drop_toBytes _ _ _ (by show o + w.bytes ≤ 4; omega), List.map_append, List.map_append]

/-! ## The general forms: a load inside unit `j`, a 64-bit load over units `j`, `j + 1` -/

/-- **A load of width `w` at byte `o` of unit `j`** (`o + w.bytes ≤ 4`): the unit shifted right by the byte offset,
cut to the width. -/
theorem MemRd.of_words32_unitU {P F : SepProp} {a : BitVec 64} {us : List (BitVec 32)} {j o : Nat} {w : Width}
    (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hin : o + w.bytes ≤ 4) (hj : j < us.length) :
    X86WP.MemRd (Satisfies P) (a + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 o) w
      ((us.getD j 0#32 >>> (8 * o)).setWidth w.bits) := by
  rw [X86WP.Heap.WordList.words32_cell a us j hj, sepConj_assoc] at h
  have h' : P ⊢ ((a + BitVec.ofNat 64 (4 * j)) ↦ₛ bytesW .W32 (us.getD j 0#32)) ∗
      ((X86WP.Heap.pointsToWords32 a (us.take j) ∗
        X86WP.Heap.pointsToWords32 (a + BitVec.ofNat 64 (4 * j) + 4#64) (us.drop (j + 1))) ∗ F) := by
    rw [← ptsW_eq]; exact h
  have := X86WP.Heap.MemRd.of_bytes_at (off := o) (w := w) h' (by rw [bytesW_length]; exact hin)
  rwa [wordOfBytes_bytesW32 _ _ _ hin] at this

/-- A load of at most 4 bytes at byte 0 of unit `j`: the unit's low bits. -/
theorem MemRd.of_words32_unit_lowU {P F : SepProp} {a : BitVec 64} {us : List (BitVec 32)} {j : Nat} {w : Width}
    (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hw : w.bytes ≤ 4) (hj : j < us.length) :
    X86WP.MemRd (Satisfies P) (a + BitVec.ofNat 64 (4 * j)) w ((us.getD j 0#32).setWidth w.bits) := by
  have := MemRd.of_words32_unitU (o := 0) (w := w) h (by omega) hj
  rwa [Nat.mul_zero, BitVec.ushiftRight_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- **A 64-bit load at unit `j`** (units `j`, `j + 1`; `j + 1 < us.length`): `u64At us j`. -/
theorem MemRd.of_words32_pairU {P F : SepProp} {a : BitVec 64} {us : List (BitVec 32)} {j : Nat}
    (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hj : j + 1 < us.length) :
    X86WP.MemRd (Satisfies P) (a + BitVec.ofNat 64 (4 * j)) .W64 (u64At us j) := by
  rw [WordsU.words32_pair a us j hj, sepConj_assoc] at h
  exact X86WP.Heap.MemRd.of_pts64 h

/-- **A store of width `w` at byte `o` of unit `j`** (`o + w.bytes ≤ 4`): the unit becomes `putU`; exactly the
stored bytes change. -/
theorem MemWr.of_words32_unitU {P F : SepProp} {a : BitVec 64} {us : List (BitVec 32)} {j o : Nat} {w : Width}
    {v : w.type} (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hin : o + w.bytes ≤ 4) (hj : j < us.length) :
    X86WP.MemWr (Satisfies P) (a + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 o) w v
      (Satisfies (X86WP.Heap.pointsToWords32 a (us.set j (putU (us.getD j 0#32) o w v)) ∗ F)) := by
  rw [X86WP.Heap.WordList.words32_cell a us _ hj, sepConj_assoc, ← WordsU.pts32_of_bytes] at h
  refine X86WP.Heap.MemWr.weaken (X86WP.Heap.MemWr.of_bytes_at (v := v) h (by rw [bytesW_length]; exact hin)) ?_
  intro m hm
  rw [← bytesW_putU _ _ _ _ hin, WordsU.pts32_of_bytes, ← sepConj_assoc,
    X86WP.Heap.WordList.words32_cell_set a us _ hj] at hm
  exact hm

/-- **A 64-bit store at unit `j`** (units `j`, `j + 1`): unit `j` takes the low half of `v`, unit `j + 1` the high
half. -/
theorem MemWr.of_words32_pairU {P F : SepProp} {a : BitVec 64} {us : List (BitVec 32)} {j : Nat} {v : BitVec 64}
    (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hj : j + 1 < us.length) :
    X86WP.MemWr (Satisfies P) (a + BitVec.ofNat 64 (4 * j)) .W64 v
      (Satisfies (X86WP.Heap.pointsToWords32 a ((us.set j (v.extractLsb' 0 32)).set (j + 1) (v.extractLsb' 32 32)) ∗
        F)) := by
  rw [WordsU.words32_pair a us j hj, sepConj_assoc] at h
  refine X86WP.Heap.MemWr.weaken (X86WP.Heap.MemWr.of_pts64 (v := v) h) ?_
  intro m hm
  rw [← sepConj_assoc, WordsU.words32_pair_set a us j hj v] at hm
  exact hm

/-- A 64-bit load at unit `j` where a 64-bit store of `y` was made before: `y` itself. -/
theorem MemRd.of_words32_pair_setU {P F : SepProp} {a : BitVec 64} {us : List (BitVec 32)} {j : Nat} {y : BitVec 64}
    (h : P ⊢ X86WP.Heap.pointsToWords32 a ((us.set j (y.extractLsb' 0 32)).set (j + 1) (y.extractLsb' 32 32)) ∗ F)
    (hj : j + 1 < us.length) :
    X86WP.MemRd (Satisfies P) (a + BitVec.ofNat 64 (4 * j)) .W64 y := by
  have := MemRd.of_words32_pairU h (by simp only [List.length_set]; exact hj)
  rwa [u64At_set_halvesU us j y hj] at this

/-- A 64-bit store at unit `j` where a 64-bit store was made before: the list holds the new halves only. -/
theorem MemWr.of_words32_pair_setU {P F : SepProp} {a : BitVec 64} {us : List (BitVec 32)} {j : Nat}
    {lo hi : BitVec 32} {v : BitVec 64}
    (h : P ⊢ X86WP.Heap.pointsToWords32 a ((us.set j lo).set (j + 1) hi) ∗ F) (hj : j + 1 < us.length) :
    X86WP.MemWr (Satisfies P) (a + BitVec.ofNat 64 (4 * j)) .W64 v
      (Satisfies (X86WP.Heap.pointsToWords32 a ((us.set j (v.extractLsb' 0 32)).set (j + 1) (v.extractLsb' 32 32)) ∗
        F)) := by
  have := MemWr.of_words32_pairU (v := v) h (by simp only [List.length_set]; exact hj)
  rwa [pair_set_pairU] at this

/-- A narrow load in unit `j` where a store into that unit was made before (the list is `us.set j y`): the stored
unit `y` itself. -/
theorem MemRd.of_words32_unit_setU {P F : SepProp} {a : BitVec 64} {us : List (BitVec 32)} {j o : Nat} {w : Width}
    {y : BitVec 32} (h : P ⊢ X86WP.Heap.pointsToWords32 a (us.set j y) ∗ F) (hin : o + w.bytes ≤ 4)
    (hj : j < us.length) :
    X86WP.MemRd (Satisfies P) (a + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 o) w ((y >>> (8 * o)).setWidth w.bits) := by
  have := MemRd.of_words32_unitU h hin (by rw [List.length_set]; exact hj)
  rwa [X86WP.Heap.getD_set_eq _ _ _ _ hj] at this

theorem MemRd.of_words32_unit_low_setU {P F : SepProp} {a : BitVec 64} {us : List (BitVec 32)} {j : Nat} {w : Width}
    {y : BitVec 32} (h : P ⊢ X86WP.Heap.pointsToWords32 a (us.set j y) ∗ F) (hw : w.bytes ≤ 4) (hj : j < us.length) :
    X86WP.MemRd (Satisfies P) (a + BitVec.ofNat 64 (4 * j)) w (y.setWidth w.bits) := by
  have := MemRd.of_words32_unit_lowU h hw (by rw [List.length_set]; exact hj)
  rwa [X86WP.Heap.getD_set_eq _ _ _ _ hj] at this

/-- A narrow load in unit `j` after a 64-bit store at unit `j` (the list is `(us.set j y).set (j + 1) z`): the low
half `y` itself. -/
theorem MemRd.of_words32_unit_pairU {P F : SepProp} {a : BitVec 64} {us : List (BitVec 32)} {j o : Nat} {w : Width}
    {y z : BitVec 32} (h : P ⊢ X86WP.Heap.pointsToWords32 a ((us.set j y).set (j + 1) z) ∗ F) (hin : o + w.bytes ≤ 4)
    (hj : j + 1 < us.length) :
    X86WP.MemRd (Satisfies P) (a + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 o) w ((y >>> (8 * o)).setWidth w.bits) := by
  have := MemRd.of_words32_unitU (j := j) h hin (by simp only [List.length_set]; omega)
  rwa [getD_pair_loU us j y z hj] at this

theorem MemRd.of_words32_unit_low_pairU {P F : SepProp} {a : BitVec 64} {us : List (BitVec 32)} {j : Nat} {w : Width}
    {y z : BitVec 32} (h : P ⊢ X86WP.Heap.pointsToWords32 a ((us.set j y).set (j + 1) z) ∗ F) (hw : w.bytes ≤ 4)
    (hj : j + 1 < us.length) :
    X86WP.MemRd (Satisfies P) (a + BitVec.ofNat 64 (4 * j)) w (y.setWidth w.bits) := by
  have := MemRd.of_words32_unit_lowU (j := j) h hw (by simp only [List.length_set]; omega)
  rwa [getD_pair_loU us j y z hj] at this

/-- A narrow store into unit `j` where a store into that unit was made before: one `set`, `putU` of the stored
unit. -/
theorem MemWr.of_words32_unit_setU {P F : SepProp} {a : BitVec 64} {us : List (BitVec 32)} {j o : Nat} {w : Width}
    {v : w.type} {y : BitVec 32} (h : P ⊢ X86WP.Heap.pointsToWords32 a (us.set j y) ∗ F) (hin : o + w.bytes ≤ 4)
    (hj : j < us.length) :
    X86WP.MemWr (Satisfies P) (a + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 o) w v
      (Satisfies (X86WP.Heap.pointsToWords32 a (us.set j (putU y o w v)) ∗ F)) := by
  have := MemWr.of_words32_unitU (v := v) h hin (by rw [List.length_set]; exact hj)
  rwa [X86WP.Heap.getD_set_eq _ _ _ _ hj, List.set_set] at this

@[xside] theorem MemRd.of_words32_ix_u64_setU {P F : SepProp} {a idx ea e : BitVec 64} {us : List (BitVec 32)}
    {c j : Nat} {y : BitVec 64} (hk : ea = e) (hf : IxForm e a idx 4 c) (hj : idx.toNat + c / 4 = j) (hc : c % 4 = 0)
    (h : P ⊢ X86WP.Heap.pointsToWords32 a ((us.set j (y.extractLsb' 0 32)).set (j + 1) (y.extractLsb' 32 32)) ∗ F)
    (hb : j + 1 < us.length) :
    X86WP.MemRd (Satisfies P) ea .W64 y := by
  subst hk; simp only [IxForm] at hf; subst hf
  rw [X86WP.Heap.WordList.ix4_addr a idx c hc, hj]
  exact MemRd.of_words32_pair_setU h hb

@[xside] theorem MemRd.of_words32_ix0_u64_setU {P F : SepProp} {a idx ea e : BitVec 64} {us : List (BitVec 32)}
    {y : BitVec 64} (hk : ea = e) (hf : Ix0Form e a idx 4)
    (h : P ⊢ X86WP.Heap.pointsToWords32 a ((us.set idx.toNat (y.extractLsb' 0 32)).set (idx.toNat + 1)
      (y.extractLsb' 32 32)) ∗ F)
    (hb : idx.toNat + 1 < us.length) :
    X86WP.MemRd (Satisfies P) ea .W64 y := by
  subst hk; simp only [Ix0Form] at hf; subst hf
  rw [X86WP.Heap.WordList.ix4_addr0]
  exact MemRd.of_words32_pair_setU h hb

@[xside] theorem MemWr.of_words32_ix_u64_setU {P F : SepProp} {a idx ea e : BitVec 64} {us : List (BitVec 32)}
    {c j : Nat} {lo hi : BitVec 32} {v : BitVec 64} (hk : ea = e) (hf : IxForm e a idx 4 c)
    (hj : idx.toNat + c / 4 = j) (hc : c % 4 = 0)
    (h : P ⊢ X86WP.Heap.pointsToWords32 a ((us.set j lo).set (j + 1) hi) ∗ F) (hb : j + 1 < us.length) :
    X86WP.MemWr (Satisfies P) ea .W64 v
      (Satisfies (X86WP.Heap.pointsToWords32 a ((us.set j (v.extractLsb' 0 32)).set (j + 1) (v.extractLsb' 32 32)) ∗
        F)) := by
  subst hk; simp only [IxForm] at hf; subst hf
  rw [X86WP.Heap.WordList.ix4_addr a idx c hc, hj]
  exact MemWr.of_words32_pair_setU h hb

@[xside] theorem MemWr.of_words32_ix0_u64_setU {P F : SepProp} {a idx ea e : BitVec 64} {us : List (BitVec 32)}
    {lo hi : BitVec 32} {v : BitVec 64} (hk : ea = e) (hf : Ix0Form e a idx 4)
    (h : P ⊢ X86WP.Heap.pointsToWords32 a ((us.set idx.toNat lo).set (idx.toNat + 1) hi) ∗ F)
    (hb : idx.toNat + 1 < us.length) :
    X86WP.MemWr (Satisfies P) ea .W64 v
      (Satisfies (X86WP.Heap.pointsToWords32 a ((us.set idx.toNat (v.extractLsb' 0 32)).set (idx.toNat + 1)
        (v.extractLsb' 32 32)) ∗ F)) := by
  subst hk; simp only [Ix0Form] at hf; subst hf
  rw [X86WP.Heap.WordList.ix4_addr0]
  exact MemWr.of_words32_pair_setU h hb

/-- `movq c(%a,%idx,4), r` (`c % 4 = 0`): a 64-bit load over units `j = idx + c / 4` and `j + 1`. -/
@[xside] theorem MemRd.of_words32_ix_u64U {P F : SepProp} {a idx ea e : BitVec 64} {us : List (BitVec 32)}
    {c j : Nat} (hk : ea = e) (hf : IxForm e a idx 4 c) (hj : idx.toNat + c / 4 = j) (hc : c % 4 = 0)
    (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hb : j + 1 < us.length) :
    X86WP.MemRd (Satisfies P) ea .W64 (u64At us j) := by
  subst hk; simp only [IxForm] at hf; subst hf
  rw [X86WP.Heap.WordList.ix4_addr a idx c hc, hj]
  exact MemRd.of_words32_pairU h hb

/-- `movq (%a,%idx,4), r`: a 64-bit load over units `idx`, `idx + 1`. -/
@[xside] theorem MemRd.of_words32_ix0_u64U {P F : SepProp} {a idx ea e : BitVec 64} {us : List (BitVec 32)}
    (hk : ea = e) (hf : Ix0Form e a idx 4) (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F)
    (hb : idx.toNat + 1 < us.length) :
    X86WP.MemRd (Satisfies P) ea .W64 (u64At us idx.toNat) := by
  subst hk; simp only [Ix0Form] at hf; subst hf
  rw [X86WP.Heap.WordList.ix4_addr0]
  exact MemRd.of_words32_pairU h hb

@[xside] theorem MemRd.of_words32_ix_low_setU {P F : SepProp} {a idx ea e : BitVec 64} {us : List (BitVec 32)}
    {c j : Nat} {w : Width} {y : BitVec 32} (hk : ea = e) (hf : IxForm e a idx 4 c) (hj : idx.toNat + c / 4 = j)
    (hc : c % 4 = 0) (h : P ⊢ X86WP.Heap.pointsToWords32 a (us.set j y) ∗ F) (hw : w.bytes ≤ 4) (hb : j < us.length) :
    X86WP.MemRd (Satisfies P) ea w (y.setWidth w.bits) := by
  subst hk; simp only [IxForm] at hf; subst hf
  rw [X86WP.Heap.WordList.ix4_addr a idx c hc, hj]
  exact MemRd.of_words32_unit_low_setU h hw hb

@[xside] theorem MemRd.of_words32_ix0_low_setU {P F : SepProp} {a idx ea e : BitVec 64} {us : List (BitVec 32)}
    {w : Width} {y : BitVec 32} (hk : ea = e) (hf : Ix0Form e a idx 4)
    (h : P ⊢ X86WP.Heap.pointsToWords32 a (us.set idx.toNat y) ∗ F) (hw : w.bytes ≤ 4) (hb : idx.toNat < us.length) :
    X86WP.MemRd (Satisfies P) ea w (y.setWidth w.bits) := by
  subst hk; simp only [Ix0Form] at hf; subst hf
  rw [X86WP.Heap.WordList.ix4_addr0]
  exact MemRd.of_words32_unit_low_setU h hw hb

@[xside] theorem MemRd.of_words32_ix_at_setU {P F : SepProp} {a idx ea e : BitVec 64} {us : List (BitVec 32)}
    {c j o : Nat} {w : Width} {y : BitVec 32} (hk : ea = e) (hf : IxForm e a idx 4 c) (hj : idx.toNat + c / 4 = j)
    (ho : c % 4 = o) (h : P ⊢ X86WP.Heap.pointsToWords32 a (us.set j y) ∗ F) (hin : o + w.bytes ≤ 4)
    (hb : j < us.length) :
    X86WP.MemRd (Satisfies P) ea w ((y >>> (8 * o)).setWidth w.bits) := by
  subst hk; simp only [IxForm] at hf; subst hf
  rw [WordsU.ix4_addr_at, hj, ho]
  exact MemRd.of_words32_unit_setU h hin hb

@[xside] theorem MemRd.of_words32_ix_low_pairU {P F : SepProp} {a idx ea e : BitVec 64} {us : List (BitVec 32)}
    {c j : Nat} {w : Width} {y z : BitVec 32} (hk : ea = e) (hf : IxForm e a idx 4 c) (hj : idx.toNat + c / 4 = j)
    (hc : c % 4 = 0) (h : P ⊢ X86WP.Heap.pointsToWords32 a ((us.set j y).set (j + 1) z) ∗ F) (hw : w.bytes ≤ 4)
    (hb : j + 1 < us.length) :
    X86WP.MemRd (Satisfies P) ea w (y.setWidth w.bits) := by
  subst hk; simp only [IxForm] at hf; subst hf
  rw [X86WP.Heap.WordList.ix4_addr a idx c hc, hj]
  exact MemRd.of_words32_unit_low_pairU h hw hb

@[xside] theorem MemRd.of_words32_ix0_low_pairU {P F : SepProp} {a idx ea e : BitVec 64} {us : List (BitVec 32)}
    {w : Width} {y z : BitVec 32} (hk : ea = e) (hf : Ix0Form e a idx 4)
    (h : P ⊢ X86WP.Heap.pointsToWords32 a ((us.set idx.toNat y).set (idx.toNat + 1) z) ∗ F) (hw : w.bytes ≤ 4)
    (hb : idx.toNat + 1 < us.length) :
    X86WP.MemRd (Satisfies P) ea w (y.setWidth w.bits) := by
  subst hk; simp only [Ix0Form] at hf; subst hf
  rw [X86WP.Heap.WordList.ix4_addr0]
  exact MemRd.of_words32_unit_low_pairU h hw hb

@[xside] theorem MemRd.of_words32_ix_at_pairU {P F : SepProp} {a idx ea e : BitVec 64} {us : List (BitVec 32)}
    {c j o : Nat} {w : Width} {y z : BitVec 32} (hk : ea = e) (hf : IxForm e a idx 4 c) (hj : idx.toNat + c / 4 = j)
    (ho : c % 4 = o) (h : P ⊢ X86WP.Heap.pointsToWords32 a ((us.set j y).set (j + 1) z) ∗ F)
    (hin : o + w.bytes ≤ 4) (hb : j + 1 < us.length) :
    X86WP.MemRd (Satisfies P) ea w ((y >>> (8 * o)).setWidth w.bits) := by
  subst hk; simp only [IxForm] at hf; subst hf
  rw [WordsU.ix4_addr_at, hj, ho]
  exact MemRd.of_words32_unit_pairU h hin hb

/-! ### The general narrow loads -/

/-- `movzbl c(%a,%idx,4)`, `cmpb $k, c(..)`, `movzwl c(..)` with `c % 4 = 0`: a load of at most 4 bytes at byte 0
of unit `j = idx + c / 4`, the unit's low bits. -/
@[xside] theorem MemRd.of_words32_ix_lowU {P F : SepProp} {a idx ea e : BitVec 64} {us : List (BitVec 32)}
    {c j : Nat} {w : Width} (hk : ea = e) (hf : IxForm e a idx 4 c) (hj : idx.toNat + c / 4 = j) (hc : c % 4 = 0)
    (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hw : w.bytes ≤ 4) (hb : j < us.length) :
    X86WP.MemRd (Satisfies P) ea w ((us.getD j 0#32).setWidth w.bits) := by
  subst hk; simp only [IxForm] at hf; subst hf
  rw [X86WP.Heap.WordList.ix4_addr a idx c hc, hj]
  exact MemRd.of_words32_unit_lowU h hw hb

/-- `movzbl (%a,%idx,4)`, `cmpb $k, (%a,%idx,4)`: a load of at most 4 bytes at byte 0 of unit `idx`. -/
@[xside] theorem MemRd.of_words32_ix0_lowU {P F : SepProp} {a idx ea e : BitVec 64} {us : List (BitVec 32)}
    {w : Width} (hk : ea = e) (hf : Ix0Form e a idx 4) (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F)
    (hw : w.bytes ≤ 4) (hb : idx.toNat < us.length) :
    X86WP.MemRd (Satisfies P) ea w ((us.getD idx.toNat 0#32).setWidth w.bits) := by
  subst hk; simp only [Ix0Form] at hf; subst hf
  rw [X86WP.Heap.WordList.ix4_addr0]
  exact MemRd.of_words32_unit_lowU h hw hb

/-- `cmpb $240, 1(%a,%idx,4)`, `movzwl 2(%a,%idx,4)`: a load of width `w` at byte `o = c % 4` of unit
`j = idx + c / 4` (`o + w.bytes ≤ 4`). -/
@[xside] theorem MemRd.of_words32_ix_atU {P F : SepProp} {a idx ea e : BitVec 64} {us : List (BitVec 32)}
    {c j o : Nat} {w : Width} (hk : ea = e) (hf : IxForm e a idx 4 c) (hj : idx.toNat + c / 4 = j)
    (ho : c % 4 = o) (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hin : o + w.bytes ≤ 4)
    (hb : j < us.length) :
    X86WP.MemRd (Satisfies P) ea w ((us.getD j 0#32 >>> (8 * o)).setWidth w.bits) := by
  subst hk; simp only [IxForm] at hf; subst hf
  rw [WordsU.ix4_addr_at, hj, ho]
  exact MemRd.of_words32_unitU h hin hb

/-- `movq r, c(%a,%idx,4)` (`c % 4 = 0`): a 64-bit store over units `j = idx + c / 4` and `j + 1`. -/
@[xside] theorem MemWr.of_words32_ix_u64U {P F : SepProp} {a idx ea e : BitVec 64} {us : List (BitVec 32)}
    {c j : Nat} {v : BitVec 64} (hk : ea = e) (hf : IxForm e a idx 4 c) (hj : idx.toNat + c / 4 = j)
    (hc : c % 4 = 0) (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hb : j + 1 < us.length) :
    X86WP.MemWr (Satisfies P) ea .W64 v
      (Satisfies (X86WP.Heap.pointsToWords32 a ((us.set j (v.extractLsb' 0 32)).set (j + 1) (v.extractLsb' 32 32)) ∗
        F)) := by
  subst hk; simp only [IxForm] at hf; subst hf
  rw [X86WP.Heap.WordList.ix4_addr a idx c hc, hj]
  exact MemWr.of_words32_pairU h hb

/-- `movq r, (%a,%idx,4)`: a 64-bit store over units `idx`, `idx + 1`. -/
@[xside] theorem MemWr.of_words32_ix0_u64U {P F : SepProp} {a idx ea e : BitVec 64} {us : List (BitVec 32)}
    {v : BitVec 64} (hk : ea = e) (hf : Ix0Form e a idx 4) (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F)
    (hb : idx.toNat + 1 < us.length) :
    X86WP.MemWr (Satisfies P) ea .W64 v
      (Satisfies (X86WP.Heap.pointsToWords32 a ((us.set idx.toNat (v.extractLsb' 0 32)).set (idx.toNat + 1)
        (v.extractLsb' 32 32)) ∗ F)) := by
  subst hk; simp only [Ix0Form] at hf; subst hf
  rw [X86WP.Heap.WordList.ix4_addr0]
  exact MemWr.of_words32_pairU h hb

/-- A narrow store at a scaled index into a unit stored before (`us.set j y`): one `set`, `putU y`. -/
@[xside] theorem MemWr.of_words32_ix_at_setU {P F : SepProp} {a idx ea e : BitVec 64} {us : List (BitVec 32)}
    {c j o : Nat} {w : Width} {v : w.type} {y : BitVec 32} (hk : ea = e) (hf : IxForm e a idx 4 c)
    (hj : idx.toNat + c / 4 = j) (ho : c % 4 = o) (h : P ⊢ X86WP.Heap.pointsToWords32 a (us.set j y) ∗ F)
    (hin : o + w.bytes ≤ 4) (hb : j < us.length) :
    X86WP.MemWr (Satisfies P) ea w v (Satisfies (X86WP.Heap.pointsToWords32 a (us.set j (putU y o w v)) ∗ F)) := by
  subst hk; simp only [IxForm] at hf; subst hf
  rw [WordsU.ix4_addr_at, hj, ho]
  exact MemWr.of_words32_unit_setU h hin hb

@[xside] theorem MemWr.of_words32_ix0_low_setU {P F : SepProp} {a idx ea e : BitVec 64} {us : List (BitVec 32)}
    {w : Width} {v : w.type} {y : BitVec 32} (hk : ea = e) (hf : Ix0Form e a idx 4)
    (h : P ⊢ X86WP.Heap.pointsToWords32 a (us.set idx.toNat y) ∗ F) (hw : w.bytes ≤ 4) (hb : idx.toNat < us.length) :
    X86WP.MemWr (Satisfies P) ea w v
      (Satisfies (X86WP.Heap.pointsToWords32 a (us.set idx.toNat (putU y 0 w v)) ∗ F)) := by
  subst hk; simp only [Ix0Form] at hf; subst hf
  have := MemWr.of_words32_unit_setU (o := 0) (v := v) h (by omega) hb
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← X86WP.Heap.WordList.ix4_addr0] at this

/-- `movb r, c(%a,%idx,4)`, `movw r, c(..)`: a store of width `w` at byte `o = c % 4` of unit `j = idx + c / 4`
(`o + w.bytes ≤ 4`); exactly the stored bytes change. -/
@[xside] theorem MemWr.of_words32_ix_atU {P F : SepProp} {a idx ea e : BitVec 64} {us : List (BitVec 32)}
    {c j o : Nat} {w : Width} {v : w.type} (hk : ea = e) (hf : IxForm e a idx 4 c) (hj : idx.toNat + c / 4 = j)
    (ho : c % 4 = o) (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hin : o + w.bytes ≤ 4) (hb : j < us.length) :
    X86WP.MemWr (Satisfies P) ea w v
      (Satisfies (X86WP.Heap.pointsToWords32 a (us.set j (putU (us.getD j 0#32) o w v)) ∗ F)) := by
  subst hk; simp only [IxForm] at hf; subst hf
  rw [WordsU.ix4_addr_at, hj, ho]
  exact MemWr.of_words32_unitU h hin hb

/-- `movb r, (%a,%idx,4)`: a store of at most 4 bytes at byte 0 of unit `idx`. -/
@[xside] theorem MemWr.of_words32_ix0_lowU {P F : SepProp} {a idx ea e : BitVec 64} {us : List (BitVec 32)}
    {w : Width} {v : w.type} (hk : ea = e) (hf : Ix0Form e a idx 4) (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F)
    (hw : w.bytes ≤ 4) (hb : idx.toNat < us.length) :
    X86WP.MemWr (Satisfies P) ea w v
      (Satisfies (X86WP.Heap.pointsToWords32 a (us.set idx.toNat (putU (us.getD idx.toNat 0#32) 0 w v)) ∗ F)) := by
  subst hk; simp only [Ix0Form] at hf; subst hf
  have := MemWr.of_words32_unitU (o := 0) (v := v) h (by omega) hb
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← X86WP.Heap.WordList.ix4_addr0] at this

/-- A 64-bit load inside a unit list (`off % 4 = 0`): units `off / 4`, `off / 4 + 1`. -/
@[xside] theorem MemRd.of_words32_in_u64U {P F : SepProp} {a ea : BitVec 64} {us : List (BitVec 32)} {off : Nat}
    (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hk : (ea - a).toNat = off) (hal : off % 4 = 0)
    (hoff : off / 4 + 1 < us.length) :
    X86WP.MemRd (Satisfies P) ea .W64 (u64At us (off / 4)) := by
  rw [X86WP.Heap.WordList.addr_idx4 hk hal]
  exact MemRd.of_words32_pairU h hoff

/-- A load of at most 4 bytes at byte 0 of a unit inside a unit list: the unit's low bits. -/
@[xside] theorem MemRd.of_words32_in_lowU {P F : SepProp} {a ea : BitVec 64} {us : List (BitVec 32)} {off : Nat}
    {w : Width} (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hk : (ea - a).toNat = off) (hal : off % 4 = 0)
    (hw : w.bytes ≤ 4) (hoff : off / 4 < us.length) :
    X86WP.MemRd (Satisfies P) ea w ((us.getD (off / 4) 0#32).setWidth w.bits) := by
  rw [X86WP.Heap.WordList.addr_idx4 hk hal]
  exact MemRd.of_words32_unit_lowU h hw hoff

/-- **A narrow load at any byte of a unit inside a unit list** (`movzbl 1(%r8)`, `movzwl 2(%r8)`): the unit shifted
right by the byte offset, cut to the width. -/
@[xside] theorem MemRd.of_words32_in_atU {P F : SepProp} {a ea : BitVec 64} {us : List (BitVec 32)} {off : Nat}
    {w : Width} (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hk : (ea - a).toNat = off)
    (hin : off % 4 + w.bytes ≤ 4) (hoff : off / 4 < us.length) :
    X86WP.MemRd (Satisfies P) ea w ((us.getD (off / 4) 0#32 >>> (8 * (off % 4))).setWidth w.bits) := by
  rw [WordsU.addr_idx4_at hk]
  exact MemRd.of_words32_unitU h hin hoff

/-- A 64-bit store inside a unit list (`off % 4 = 0`): unit `off / 4` takes the low half, `off / 4 + 1` the high
half. -/
@[xside] theorem MemWr.of_words32_in_u64U {P F : SepProp} {a ea : BitVec 64} {us : List (BitVec 32)} {off : Nat}
    {v : BitVec 64} (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hk : (ea - a).toNat = off) (hal : off % 4 = 0)
    (hoff : off / 4 + 1 < us.length) :
    X86WP.MemWr (Satisfies P) ea .W64 v
      (Satisfies (X86WP.Heap.pointsToWords32 a ((us.set (off / 4) (v.extractLsb' 0 32)).set (off / 4 + 1)
        (v.extractLsb' 32 32)) ∗ F)) := by
  rw [X86WP.Heap.WordList.addr_idx4 hk hal]
  exact MemWr.of_words32_pairU h hoff

/-- **A narrow store at any byte of a unit inside a unit list** (`movb %al, 1(%r8)`): the unit with exactly the
stored bytes replaced (`putU`). -/
@[xside] theorem MemWr.of_words32_in_atU {P F : SepProp} {a ea : BitVec 64} {us : List (BitVec 32)} {off : Nat}
    {w : Width} {v : w.type} (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hk : (ea - a).toNat = off)
    (hin : off % 4 + w.bytes ≤ 4) (hoff : off / 4 < us.length) :
    X86WP.MemWr (Satisfies P) ea w v
      (Satisfies (X86WP.Heap.pointsToWords32 a (us.set (off / 4) (putU (us.getD (off / 4) 0#32) (off % 4) w v)) ∗
        F)) := by
  rw [WordsU.addr_idx4_at hk]
  exact MemWr.of_words32_unitU h hin hoff

/-! ## The values: `u64At`, `hdrAt`, `pack` and the loaded bytes (helpers for the routine proofs) -/

/-- `u64At` as a number: unit `j` plus unit `j + 1` times `2 ^ 32`. -/
theorem toNat_u64AtU (us : List (BitVec 32)) (j : Nat) :
    (u64At us j).toNat = (us.getD j 0).toNat + (us.getD (j + 1) 0).toNat * 2 ^ 32 := by
  unfold u64At
  rw [BitVec.toNat_append_eq_mul_add]; omega

/-- The low 32 bits of `u64At us j` are unit `j`. -/
theorem fld_u64At_loU (us : List (BitVec 32)) (j : Nat) : fld (u64At us j) 0 32 = (us.getD j 0).toNat := by
  unfold fld
  rw [toNat_u64AtU]
  have := (us.getD j 0).isLt
  omega

/-- The high 32 bits of `u64At us j` are unit `j + 1`. -/
theorem fld_u64At_hiU (us : List (BitVec 32)) (j : Nat) : fld (u64At us j) 32 32 = (us.getD (j + 1) 0).toNat := by
  unfold fld
  rw [toNat_u64AtU]
  have := (us.getD j 0).isLt
  have := (us.getD (j + 1) 0).isLt
  omega

/-- **`u64At us j = pack x y` from the two units** (`x < 2 ^ 32`; `y` is taken modulo `2 ^ 32`, as the unit holds
it). -/
theorem u64At_eq_packU {us : List (BitVec 32)} {j x y : Nat} (hx : us.getD j 0 = BitVec.ofNat 32 x)
    (hy : us.getD (j + 1) 0 = BitVec.ofNat 32 y) (hx' : x < 2 ^ 32) : u64At us j = pack x y := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_u64AtU, hx, hy, pack, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The low half of `pack x y` (`x` modulo `2 ^ 32`). -/
theorem pack_loU (x y : Nat) : (pack x y).extractLsb' 0 32 = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq
  rw [pack, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
  omega

/-- The high half of `pack x y` (`x < 2 ^ 32`). -/
theorem pack_hiU {x y : Nat} (hx : x < 2 ^ 32) : (pack x y).extractLsb' 32 32 = BitVec.ofNat 32 y := by
  apply BitVec.eq_of_toNat_eq
  rw [pack, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Nat.shiftRight_eq_div_pow]
  omega

/-- `u64At` after a 32-bit store into another unit. -/
theorem u64At_set_neU (us : List (BitVec 32)) {j k : Nat} (x : BitVec 32) (h0 : k ≠ j) (h1 : k ≠ j + 1) :
    u64At (us.set k x) j = u64At us j := by
  unfold u64At
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD (l := us.set k x), List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]

/-- `hdrAt` as a number: unit `j`. -/
theorem toNat_hdrAtU (us : List (BitVec 32)) (j : Nat) : (hdrAt us j).toNat = (us.getD j 0).toNat := by
  unfold hdrAt
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (us.getD j 0).isLt (by decide))

/-- `hdrAt` after a 32-bit store into another unit. -/
theorem hdrAt_set_neU (us : List (BitVec 32)) {j k : Nat} (x : BitVec 32) (h : k ≠ j) :
    hdrAt (us.set k x) j = hdrAt us j := by
  unfold hdrAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]

theorem toNat_unit_lowU (us : List (BitVec 32)) (j n : Nat) :
    ((us.getD j 0#32).setWidth n).toNat = fld (hdrAt us j) 0 n := by
  unfold fld
  rw [toNat_hdrAtU, BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one]; rfl

end ConLecheX86.Prove.Store
