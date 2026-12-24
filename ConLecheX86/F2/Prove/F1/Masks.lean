import X86WP.Heap.Store
import ConLecheX86.M1.Store
import ConLecheX86.F2.Prove.F1.MaskImg

open Kraken.X64

open X86WP X86WP.Heap
open ConLecheX86.Model (Handle)

namespace ConLecheX86.F2.Prove.F1.Masks

/-! ## Two lists of 32-bit words as one list of 64-bit words -/

theorem pack_lo (lo hi : BitVec 32) : (pack lo hi).setWidth 32 = lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [pack, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi', decide_true, Bool.true_and, ite_true]

theorem pack_hi (lo hi : BitVec 32) : (pack lo hi >>> 32).setWidth 32 = hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [pack, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, hi', decide_true, Bool.true_and]
  simp

theorem toNat_pack (lo hi : BitVec 32) : (pack lo hi).toNat = hi.toNat * 2 ^ 32 + lo.toNat := by
  rw [pack, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt lo.isLt, Nat.shiftLeft_eq]

theorem putW_lo (lo hi v : BitVec 32) : putW (pack lo hi) 0 .W32 v = pack v hi := by
  apply BitVec.eq_of_toNat_eq
  have e : v.toNat = (show BitVec 32 from v).toNat := rfl
  rw [toNat_putW _ _ _ _ (by decide), toNat_pack, toNat_pack]
  have h1 := lo.isLt
  have h2 := hi.isLt
  simp only [Width.bytes]
  omega

theorem putW_hi (lo hi v : BitVec 32) : putW (pack lo hi) 4 .W32 v = pack lo v := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_putW _ _ _ _ (by decide), toNat_pack, toNat_pack]
  have h1 := lo.isLt
  have h2 := hi.isLt
  simp only [Width.bytes]
  omega

theorem pack_zero : pack 0#32 0#32 = 0#64 := by decide

variable {lo hi : List (BitVec 32)} {i : Nat}

theorem packs_length (h : lo.length = hi.length) : (packs lo hi).length = lo.length := by
  rw [packs, List.length_zipWith, h, Nat.min_self]

/-- Word `i` is the pack of the two words `i` (beyond the end: of two zeros). -/
theorem packs_getD (h : lo.length = hi.length) (i : Nat) : (packs lo hi).getD i 0#64 = pack (lo.getD i 0#32) (hi.getD i 0#32) := by
  rw [packs, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  rcases Nat.lt_or_ge i lo.length with hi' | hi'
  · rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem (h ▸ hi')]; rfl
  · rw [List.getElem?_eq_none hi', List.getElem?_eq_none (h ▸ hi')]; exact pack_zero.symm

/-- **A load of the low half**, `movl (b,i,8)`: the first list's word. -/
theorem packs_lo (h : lo.length = hi.length) (i : Nat) : ((packs lo hi).getD i 0#64).setWidth 32 = lo.getD i 0#32 := by
  rw [packs_getD h, pack_lo]

/-- **A load of the high half**, `movl 4(b,i,8)`: the second list's word. -/
theorem packs_hi (h : lo.length = hi.length) (i : Nat) : ((packs lo hi).getD i 0#64 >>> 32).setWidth 32 = hi.getD i 0#32 := by
  rw [packs_getD h, pack_hi]

theorem packs_hi' (h : lo.length = hi.length) (i : Nat) : ((packs lo hi).getD i 0#64 >>> (8 * 4)).setWidth 32 = hi.getD i 0#32 := packs_hi h i

theorem packs_set (lo hi : List (BitVec 32)) (i : Nat) (v m : BitVec 32) : (packs lo hi).set i (pack v m) = packs (lo.set i v) (hi.set i m) := by
  unfold packs
  induction lo generalizing hi i with
  | nil => simp
  | cons a as ih =>
    cases hi with
    | nil => cases i <;> simp
    | cons b bs =>
      cases i with
      | zero => rfl
      | succ i => simp only [List.zipWith_cons_cons, List.set_cons_succ, ih]

theorem set_getD_self (l : List (BitVec 32)) (i : Nat) : l.set i (l.getD i 0#32) = l := by
  rcases Nat.lt_or_ge i l.length with h | h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some, List.set_getElem_self]
  · exact List.set_eq_of_length_le h

/-- **A store in the low half**, `movl r, (b,i,8)`. -/
theorem packs_set_lo (h : lo.length = hi.length) (i : Nat) (v : BitVec 32) :
    (packs lo hi).set i (putW ((packs lo hi).getD i 0#64) 0 .W32 v) = packs (lo.set i v) hi := by
  rw [packs_getD h, putW_lo, packs_set, set_getD_self]

/-- **A store in the high half**, `movl r, 4(b,i,8)`. -/
theorem packs_set_hi (h : lo.length = hi.length) (i : Nat) (m : BitVec 32) :
    (packs lo hi).set i (putW ((packs lo hi).getD i 0#64) 4 .W32 m) = packs lo (hi.set i m) := by
  rw [packs_getD h, putW_hi, packs_set, set_getD_self]

theorem packs_zero (n : Nat) : packs (List.replicate n 0#32) (List.replicate n 0#32) = List.replicate n 0#64 := by
  rw [packs, List.zipWith_replicate, Nat.min_self, pack_zero]

/-! ## The bits of a number -/

/-- **The bits of the number `k`** (`k < 79`), as `pa_lparam` makes them: one bit below 15, else the page's bit and the place's. -/
def bitsOf (k : Nat) : BitVec 32 := if k < 15 then 1#32 <<< k else (1#32 <<< ((k - 15) % 8 + 23)) ||| (1#32 <<< ((k - 15) / 8 + 15))

theorem getLsbD_one_shl {j b : Nat} (hj : j < 32) : (1#32 <<< j).getLsbD b = decide (b = j) := by
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- Which bits a number has. -/
theorem bit_bitsOf {k b : Nat} (hk : k < 79) : (bitsOf k).getLsbD b = true ↔ (k < 15 ∧ b = k) ∨ (15 ≤ k ∧ (b = (k - 15) % 8 + 23 ∨ b = (k - 15) / 8 + 15)) := by
  unfold bitsOf
  split
  · rw [getLsbD_one_shl (by omega), decide_eq_true_eq]; omega
  · rw [BitVec.getLsbD_or, getLsbD_one_shl (by omega), getLsbD_one_shl (by omega), Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega

/-! ## Bits inside bits -/

/-- `a` has no bit outside `b`. -/
theorem sub_iff {a b : BitVec 32} : a &&& ~~~b = 0#32 ↔ ∀ j, a.getLsbD j = true → b.getLsbD j = true := by
  constructor
  · intro h j hj
    have h1 : (a &&& ~~~b).getLsbD j = false := by rw [h, BitVec.getLsbD_zero]
    have hj32 : j < 32 := BitVec.lt_of_getLsbD hj
    rw [BitVec.getLsbD_and, hj, Bool.true_and, BitVec.getLsbD_not, decide_eq_true hj32, Bool.true_and] at h1
    simpa using h1
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, decide_eq_true hj, Bool.true_and]
    cases ha : a.getLsbD j with
    | false => rfl
    | true => rw [h j ha]; rfl

theorem sub_or_left {a b : BitVec 32} (c : BitVec 32) (h : a &&& ~~~b = 0#32) : a &&& ~~~(b ||| c) = 0#32 :=
  sub_iff.mpr fun j hj => by rw [BitVec.getLsbD_or, sub_iff.mp h j hj, Bool.true_or]

theorem sub_or_right {a c : BitVec 32} (b : BitVec 32) (h : a &&& ~~~c = 0#32) : a &&& ~~~(b ||| c) = 0#32 :=
  sub_iff.mpr fun j hj => by rw [BitVec.getLsbD_or, sub_iff.mp h j hj, Bool.or_true]

theorem sub_self (a : BitVec 32) : a &&& ~~~a = 0#32 := sub_iff.mpr fun _ h => h

/-! ## The names' table -/

namespace NTab

/-- Place `i` is taken by the name `h`. -/
def Has (T : NTab) (i : Nat) (h : Handle) : Prop := T.key i ≠ 0#32 ∧ (T.key i).toNat = h

/-- **The table's law**: at most 79 numbers are given; every taken place has the bits of a number that is given, and different places have different numbers. (That two places
have different keys is not needed and not said.) -/
structure OK (T : NTab) : Prop where
  klen : T.keys.length = 256
  blen : T.bits.length = 256
  nle : T.n ≤ 79
  num : ∃ num : Nat → Nat, (∀ i, T.key i ≠ 0#32 → num i < T.n ∧ T.bit i = bitsOf (num i)) ∧
    ∀ i j, T.key i ≠ 0#32 → T.key j ≠ 0#32 → num i = num j → i = j

theorem Le.has {A B : NTab} (h : A.Le B) {i : Nat} {x : Handle} (hx : A.Has i x) : B.Has i x ∧ B.bit i = A.bit i := by
  obtain ⟨h1, h2⟩ := h i hx.1
  exact ⟨⟨by rw [h1]; exact hx.1, by rw [h1]; exact hx.2⟩, h2⟩

/-- The table before the first name. -/
def empty : NTab := ⟨List.replicate 256 0#32, List.replicate 256 0#32, 0⟩

theorem key_replicate (m i : Nat) : (List.replicate m 0#32).getD i 0#32 = 0#32 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem OK.empty : NTab.empty.OK where
  klen := List.length_replicate
  blen := List.length_replicate
  nle := Nat.zero_le _
  num := ⟨fun _ => 0, fun i h => absurd (key_replicate 256 i) h, fun i _ h => absurd (key_replicate 256 i) h⟩

/-- **A name gets the next number**, at the empty place `i`. -/
def put (T : NTab) (i : Nat) (k : BitVec 32) : NTab := ⟨T.keys.set i k, T.bits.set i (bitsOf T.n), T.n + 1⟩

variable {T : NTab}

theorem key_put {i : Nat} (hi : i < T.keys.length) (k : BitVec 32) (j : Nat) : (T.put i k).key j = if j = i then k else T.key j := by
  show (T.keys.set i k).getD j 0#32 = _
  rw [List.getD_eq_getElem?_getD]
  split
  · rename_i h; subst h; rw [List.getElem?_set_self hi, Option.getD_some]
  · rename_i h; rw [List.getElem?_set_ne fun e => h e.symm, ← List.getD_eq_getElem?_getD]

theorem bit_put {i : Nat} (hi : i < T.bits.length) (k : BitVec 32) (j : Nat) : (T.put i k).bit j = if j = i then bitsOf T.n else T.bit j := by
  show (T.bits.set i (bitsOf T.n)).getD j 0#32 = _
  rw [List.getD_eq_getElem?_getD]
  split
  · rename_i h; subst h; rw [List.getElem?_set_self hi, Option.getD_some]
  · rename_i h; rw [List.getElem?_set_ne fun e => h e.symm, ← List.getD_eq_getElem?_getD]

/-- **The law behind a new name**: the text gives a number only while fewer than 79 are given. -/
theorem OK.put (h : T.OK) {i : Nat} (hi : i < 256) (h0 : T.key i = 0#32) (hn : T.n < 79) (k : BitVec 32) : (T.put i k).OK := by
  obtain ⟨num, h1, h2⟩ := h.num
  have hk := key_put (T := T) (i := i) (by rw [h.klen]; exact hi) k
  have hb := bit_put (T := T) (i := i) (by rw [h.blen]; exact hi) k
  refine ⟨by rw [← h.klen]; exact List.length_set, by rw [← h.blen]; exact List.length_set, hn, fun j => if j = i then T.n else num j, fun j hj => ?_, fun j l hj hl he => ?_⟩
  · rw [hb]
    rw [hk] at hj
    show (if j = i then T.n else num j) < T.n + 1 ∧ (if j = i then bitsOf T.n else T.bit j) = bitsOf (if j = i then T.n else num j)
    split
    · exact ⟨Nat.lt_succ_self _, rfl⟩
    · rename_i hji
      rw [ite_eq_right hji] at hj
      exact ⟨Nat.lt_succ_of_lt (h1 j hj).1, (h1 j hj).2⟩
  · rw [hk] at hj hl
    replace he : (if j = i then T.n else num j) = if l = i then T.n else num l := he
    by_cases e1 : j = i <;> by_cases e2 : l = i
    · rw [e1, e2]
    · rw [ite_eq_right e2] at hl; rw [ite_eq_left e1, ite_eq_right e2] at he
      exact absurd (h1 l hl).1 (by omega)
    · rw [ite_eq_right e1] at hj; rw [ite_eq_right e1, ite_eq_left e2] at he
      exact absurd (h1 j hj).1 (by omega)
    · rw [ite_eq_right e1] at hj; rw [ite_eq_right e2] at hl
      rw [ite_eq_right e1, ite_eq_right e2] at he
      exact h2 j l hj hl he

/-- The new name's place takes nothing from the others. -/
theorem le_put (h : T.OK) {i : Nat} (hi : i < 256) (h0 : T.key i = 0#32) (k : BitVec 32) : T.Le (T.put i k) := fun j hj => by
  have hji : j ≠ i := fun e => hj (e ▸ h0)
  rw [key_put (by rw [h.klen]; exact hi), bit_put (by rw [h.blen]; exact hi), ite_eq_right hji, ite_eq_right hji]
  exact ⟨rfl, rfl⟩

theorem has_put (h : T.OK) {i : Nat} (hi : i < 256) {k : BitVec 32} (hk : k ≠ 0#32) : (T.put i k).Has i k.toNat ∧ (T.put i k).bit i = bitsOf T.n := by
  have e := key_put (T := T) (i := i) (by rw [h.klen]; exact hi) k i
  rw [ite_eq_left rfl] at e
  exact ⟨⟨by rw [e]; exact hk, by rw [e]⟩, by rw [bit_put (by rw [h.blen]; exact hi), ite_eq_left rfl]⟩

/-- **There is an empty place**: at most 79 of the 256 are taken. -/
theorem OK.room (h : T.OK) : ∃ z, z < 256 ∧ T.key z = 0#32 := by
  obtain ⟨num, h1, h2⟩ := h.num
  apply Classical.byContradiction
  intro hno
  have hne : ∀ i, i < 256 → T.key i ≠ 0#32 := fun i hi e => hno ⟨i, hi, e⟩
  have hnd : ((List.range 256).map num).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab he => hab ?_) (List.nodup_iff_pairwise_ne.mp List.nodup_range)
    exact h2 a b (hne a (List.mem_range.mp ha)) (hne b (List.mem_range.mp hb)) he
  have hsub : (List.range 256).map num ⊆ List.range 79 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (Nat.lt_of_lt_of_le (h1 i (hne i (List.mem_range.mp hi))).1 h.nle)
  have := hnd.length_le_of_subset hsub
  rw [List.length_map, List.length_range, List.length_range] at this
  exact absurd this (by decide)

end NTab

/-! ## What a mask says -/

/-- **The mask `m` covers the level names `N`**: bit 31 is set ("beyond": nothing is said), or every name of `N` has a place of the table whose bits are all in `m`. -/
def Covers (T : NTab) (m : BitVec 32) (N : Handle → Prop) : Prop := m.getLsbD 31 = true ∨ ∀ h, N h → ∃ i, T.Has i h ∧ T.bit i &&& ~~~m = 0#32

variable {T T' : NTab} {m m' : BitVec 32} {N N' : Handle → Prop}

/-- The word of "beyond". -/
def beyond : BitVec 32 := 2147483648#32

theorem Covers.beyond (T : NTab) (N : Handle → Prop) : Covers T Masks.beyond N := .inl (by decide)

/-- **No names**: any mask covers them (literals, bound variables, the level 0, the mask of an id that was never written). -/
theorem Covers.none (T : NTab) (m : BitVec 32) (h : ∀ n, ¬ N n) : Covers T m N := .inr fun n hn => absurd hn (h n)

theorem Covers.mono (h : Covers T m N) (hN : ∀ n, N' n → N n) : Covers T m N' := h.imp id fun h n hn => h n (hN n hn)

/-- The table has grown. -/
theorem Covers.grow (h : Covers T m N) (hT : T.Le T') : Covers T' m N := h.imp id fun h n hn => by
  obtain ⟨i, hi, hb⟩ := h n hn
  obtain ⟨h1, h2⟩ := hT.has hi
  exact ⟨i, h1, by rw [h2]; exact hb⟩

/-- More bits. -/
theorem Covers.or_left (h : Covers T m N) (m' : BitVec 32) : Covers T (m ||| m') N := by
  rcases h with h | h
  · exact .inl (by rw [BitVec.getLsbD_or, h, Bool.true_or])
  · exact .inr fun n hn => by obtain ⟨i, hi, hb⟩ := h n hn; exact ⟨i, hi, sub_or_left m' hb⟩

theorem Covers.or_right (h : Covers T m' N) (m : BitVec 32) : Covers T (m ||| m') N := by
  rw [BitVec.or_comm]; exact h.or_left m

/-- **A name that is found**: its place's bits cover it. -/
theorem Covers.found {i : Nat} {h : Handle} (hi : T.Has i h) : Covers T (T.bit i) (· = h) := .inr fun _ e => ⟨i, e ▸ hi, sub_self _⟩

/-- **A new name**: the bits of the number that it gets cover it in the table that has it. -/
theorem Covers.put (hT : T.OK) {i : Nat} (hi : i < 256) {k : BitVec 32} (hk : k ≠ 0#32) : Covers (T.put i k) (bitsOf T.n) (· = k.toNat) := by
  obtain ⟨h1, h2⟩ := NTab.has_put hT hi hk
  rw [← h2]; exact .found h1

/-! ## The own names of a declaration, and the test -/

/-- **What `pa_lps` collects** for the list `P`: every bit of `own` comes from a place whose name is in `P`, and all of that place's bits are in `own`. (A listed name without
a place adds nothing.) -/
def Own (T : NTab) (own : BitVec 32) (P : List Handle) : Prop := ∀ b, own.getLsbD b = true → ∃ i h, T.Has i h ∧ h ∈ P ∧ (T.bit i).getLsbD b = true ∧ T.bit i &&& ~~~own = 0#32

theorem Own.zero (T : NTab) (P : List Handle) : Own T 0#32 P := fun b hb => by rw [BitVec.getLsbD_zero] at hb; cases hb

/-- A listed name that has a place. -/
theorem Own.or {own : BitVec 32} {P : List Handle} (h : Own T own P) {i : Nat} {x : Handle} (hi : T.Has i x) (hx : x ∈ P) : Own T (own ||| T.bit i) P := fun b hb => by
  rw [BitVec.getLsbD_or, Bool.or_eq_true] at hb
  rcases hb with hb | hb
  · obtain ⟨j, y, h1, h2, h3, h4⟩ := h b hb
    exact ⟨j, y, h1, h2, h3, sub_or_left _ h4⟩
  · exact ⟨i, x, hi, hx, hb, sub_or_right _ (sub_self _)⟩

theorem Own.mono {own : BitVec 32} {P Q : List Handle} (h : Own T own P) (hPQ : ∀ x ∈ P, x ∈ Q) : Own T own Q := fun b hb => by
  obtain ⟨i, x, h1, h2, h3⟩ := h b hb
  exact ⟨i, x, h1, hPQ x h2, h3⟩

/-- The word that keeps the bits of the pages: bits 15 to 22. -/
def pageBits : BitVec 32 := 8355840#32

theorem bit_pageBits (b : Nat) : pageBits.getLsbD b = decide (15 ≤ b ∧ b < 23) := by
  rcases Nat.lt_or_ge b 32 with h | h
  · revert b; decide
  · rw [BitVec.getLsbD_of_ge _ _ h]; exact (decide_eq_false (by omega)).symm

/-- A word without two bits: `g &&& (g - 1) = 0`. -/
theorem one_bit {g : BitVec 32} (h : g &&& (g - 1#32) = 0#32) {a b : Nat} (ha : g.getLsbD a = true) (hb : g.getLsbD b = true) : a = b := by
  have h0 : g.toNat ≠ 0 := by
    intro e
    rw [show g = 0#32 from BitVec.eq_of_toNat_eq e, BitVec.getLsbD_zero] at ha; cases ha
  have e : (g - 1#32).toNat = g.toNat - 1 := by have := g.isLt; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have h1 : g.toNat &&& (g.toNat - 1) = 0 := by rw [← e, ← BitVec.toNat_and, h]; rfl
  obtain ⟨k, hk⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo h0).mp h1
  rw [← BitVec.testBit_toNat, hk, Nat.testBit_two_pow, decide_eq_true_eq] at ha hb
  exact ha.symm.trans hb

/-- **THE TEST OF `pa_decl`**: `own` without bit 31 touches one page at most, and the mask `m` has no bit outside it: then every level name that `m` covers is in the list. -/
theorem page_test (hT : T.OK) {own o : BitVec 32} {P : List Handle} (ho : Own T own P) (e : o = own &&& 2147483647#32) (hpg : (o &&& pageBits) &&& ((o &&& pageBits) - 1#32) = 0#32)
    (hm : m &&& ~~~o = 0#32) (hc : Covers T m N) : ∀ h, N h → h ∈ P := by
  obtain ⟨num, h1, h2⟩ := hT.num
  have hnle := hT.nle
  have low : ∀ b, o.getLsbD b = true → b ≠ 31 ∧ own.getLsbD b = true := fun b hb => by
    rw [e, BitVec.getLsbD_and, Bool.and_eq_true] at hb
    exact ⟨fun h31 => by rw [h31] at hb; exact absurd hb.2 (by decide), hb.1⟩
  have high : ∀ b, b < 31 → own.getLsbD b = true → o.getLsbD b = true := fun b h31 hb => by
    rw [e, BitVec.getLsbD_and, hb, Bool.true_and, show (2147483647#32) = BitVec.ofNat 32 (2 ^ 31 - 1) from rfl, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hmo := sub_iff.mp hm
  rcases hc with hc | hc
  · exact absurd rfl (low 31 (hmo 31 hc)).1
  intro h hN
  obtain ⟨i, hi, hb⟩ := hc h hN
  obtain ⟨hki, hbi⟩ := h1 i hi.1
  have hio : ∀ b, (bitsOf (num i)).getLsbD b = true → o.getLsbD b = true := fun b hb' => hmo b (sub_iff.mp hb b (by rw [hbi]; exact hb'))
  have done : ∀ j y, T.Has j y → y ∈ P → num j = num i → h ∈ P := fun j y hj hy hn => by
    have := h2 j i hj.1 hi.1 hn
    subst this
    rw [← hi.2, hj.2]; exact hy
  by_cases hk : num i < 15
  · obtain ⟨j, y, hj, hy, hjb, -⟩ := ho (num i) (low _ (hio _ ((bit_bitsOf (by omega)).mpr (.inl ⟨hk, rfl⟩)))).2
    obtain ⟨hkj, hbj⟩ := h1 j hj.1
    rw [hbj, bit_bitsOf (by omega)] at hjb
    exact done j y hj hy (by omega)
  · have p1 := hio _ ((bit_bitsOf (b := (num i - 15) / 8 + 15) (by omega)).mpr (.inr ⟨by omega, .inr rfl⟩))
    obtain ⟨j, y, hj, hy, hjb, hjo⟩ := ho _ (low _ (hio _ ((bit_bitsOf (b := (num i - 15) % 8 + 23) (by omega)).mpr (.inr ⟨by omega, .inl rfl⟩)))).2
    obtain ⟨hkj, hbj⟩ := h1 j hj.1
    rw [hbj, bit_bitsOf (by omega)] at hjb
    have hj15 : 15 ≤ num j := by omega
    have p2 : o.getLsbD ((num j - 15) / 8 + 15) = true :=
      high _ (by omega) (sub_iff.mp hjo _ (by rw [hbj]; exact (bit_bitsOf (by omega)).mpr (.inr ⟨hj15, .inr rfl⟩)))
    have hpage : ∀ b, 15 ≤ b → b < 23 → o.getLsbD b = true → (o &&& pageBits).getLsbD b = true := fun b h1 h2 hb => by
      rw [BitVec.getLsbD_and, hb, bit_pageBits, decide_eq_true ⟨h1, h2⟩]; rfl
    have := one_bit hpg (hpage _ (by omega) (by omega) p1) (hpage _ (by omega) (by omega) p2)
    exact done j y hj hy (by omega)

end ConLecheX86.F2.Prove.F1.Masks
