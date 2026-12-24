import ConLecheX86.F2.Prove.Store.GenChunkMkLemmas2
import ConLecheX86.Prove.Store.GenChunkMk
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.GenChunkMk.Str
open_if_ns ConLecheX86.Prove.Store.GenChunkMk.Str ConLecheX86.Prove.Store.GenChunkMk ConLecheX86.F2.Prove.Store.GenChunkMk ConLecheX86.Prove.Store ConLecheX86.Prove

set_option linter.unusedSectionVars false

/-! ## The room test and the index forms -/

theorem room_str2 {lim top n : Nat} {r : BitVec 64}
    (h : (BitVec.ofNat 64 lim).ult ((BitVec.ofNat 64 top + 1#64 &&& 18446744073709551614#64) +
      ((r + 7#64) >>> 3 + 2#64) * 2#64) = false)
    (hr : r.toNat = n) (h32 : n < 2 ^ 32) (ht : top ≤ lim) (hl : lim ≤ 2 ^ 32) :
    top + top % 2 + 2 * ((n + 7) / 8 + 2) ≤ lim := by
  rw [place_code (by omega), ConLecheX86.Prove.Store.GenChunkMk.Str.shr3 hr h32] at h
  have h := ult_false h
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat] at h
  omega

/-- `movq $0, -8(%r8,%rdx,8)`: byte offset `4 (p + 2 (m + 1))`, the last word of the candidate. -/
theorem off_last2 {B R8 D : BitVec 64} {c m : Nat} (h8 : B + BitVec.ofNat 64 c * 4#64 = R8) (hD : D.toNat = m + 2)
    (h : c + 2 * m + 4 < 2 ^ 60) : (R8 + D * 8#64 - 8#64 - B).toNat = 4 * (c + 2 * (m + 1)) := by
  subst h8
  have := B.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hD]
  omega

/-- `movq $1052, 0(%r8)`: byte offset `4 p`. -/
theorem off_r8_0 {B R8 : BitVec 64} {c : Nat} (h8 : B + BitVec.ofNat 64 c * 4#64 = R8)
    (h : c < 2 ^ 60) : (R8 - B).toNat = 4 * c := by
  subst h8
  have := B.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- `movq %rsi, 8(%r8)`: byte offset `4 p + 8`. -/
theorem off_r8_8 {B R8 : BitVec 64} {c : Nat} (h8 : B + BitVec.ofNat 64 c * 4#64 = R8)
    (h : c < 2 ^ 60) : (R8 + 8#64 - B).toNat = 4 * c + 8 := by
  subst h8
  have := B.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- The byte offset of the word store `movq %r10, 16(%r8,%rax,8)` (`st_intern_str.s:74`, `r8 = B + 4 c`): unit
`c + 4 + 2 i`. -/
theorem off_r8_16 {B r8 r : BitVec 64} {c i : Nat} (h8 : r8 = B + BitVec.ofNat 64 c * 4#64) (hr : r.toNat = i)
    (h : c + 4 + 2 * i < 2 ^ 60) : (r8 + r * 8#64 + 16#64 - B).toNat = 4 * (c + 4 + 2 * i) := by
  have e : r8 + r * 8#64 + 16#64 - B = BitVec.ofNat 64 c * 4#64 + (r * 8#64 + 16#64) := by
    rw [h8, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm B, BitVec.add_sub_cancel]
  rw [e]
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hr]
  omega

/-! The halves of the candidate's constant header word, in the form the stepper leaves them. -/
theorem lo_1052 : BitVec.extractLsb' 0 32 (1052#64) = 1052#32 := by decide
theorem hi_1052 : BitVec.extractLsb' 32 32 (1052#64) = 0#32 := by decide

/-! ## The invariants of the cuts, over the unit list -/

open ConLecheX86.F2.Prove.Store.InternBytes (Args)

/-- The placement of the candidate: the first even unit at or above the top (`placeU`, a string is not a 12-byte
node; `st_intern_str.s:56-57`). -/
def pl (x : Args) : Nat := x.img.top + x.img.top % 2

/-- The facts of the ghost values that the entry checks establish (the room in units, `st_intern_str.s:58-60`). -/
def Ghost (x : Args) : Prop :=
  GenImgsOK2 x.st x.img x.g ∧ x.bs = (x.b.data.toList).map UInt8.toBitVec ∧ x.bs.length < 2 ^ 32 ∧
    pl x + 2 * ((x.bs.length + 7) / 8 + 2) ≤ x.img.limit

/-- The candidate's words 0 and 1 (units `p .. p + 3`), the units below the old top unchanged, the pad unit 0. -/
def Base (x : Args) (L : List (BitVec 32)) : Prop :=
  L.length = x.img.us.length ∧ (∀ j, j < x.img.top → L.getD j 0 = x.img.us.getD j 0) ∧
    (x.img.top < pl x → L.getD x.img.top 0 = 0) ∧
    u64At L (pl x) = 1052#64 ∧ u64At L (pl x + 2) = BitVec.ofNat 64 x.bs.length

/-- The first `i` payload words of the candidate (word `2 + j` at unit `p + 4 + 2 j`) are the string's chunk words. -/
def Full (x : Args) (L : List (BitVec 32)) (i : Nat) : Prop :=
  ∀ j, j < i → u64At L (pl x + 4 + 2 * j) = (chunk8 (x.b.data.toList)).getD j 0#64

def WordsP (x : Args) (L : List (BitVec 32)) (i : Nat) : Prop :=
  Base x L ∧ Full x L i ∧
    (x.bs.length / 8 < (x.bs.length + 7) / 8 → u64At L (pl x + 4 + 2 * (x.bs.length / 8)) = 0#64)

def DoneP (x : Args) (L : List (BitVec 32)) : Prop :=
  Base x L ∧ Full x L ((x.bs.length + 7) / 8)

/-- The unit list after the entry's stores (`st_intern_str.s:61-66`): the pad, the last word 0, the header word,
the length word. -/
def L0 (x : Args) : List (BitVec 32) :=
  set64 (set64 (set64 (x.img.us.set x.img.top 0#32) (pl x + 2 * ((x.bs.length + 7) / 8 + 1)) 0#64) (pl x) 1052#64)
    (pl x + 2) (BitVec.ofNat 64 x.bs.length)

theorem wordsP_L0 (x : Args) (hroom : pl x + 2 * ((x.bs.length + 7) / 8 + 2) ≤ x.img.us.length)
    (htl : x.img.top < x.img.us.length) : WordsP x (L0 x) 0 := by
  have hp : x.img.top ≤ pl x := by unfold pl; omega
  have hlen : ∀ (l : List (BitVec 32)) (j : Nat) (v : BitVec 64), (set64 l j v).length = l.length :=
    fun l j v => set64_length l j v
  unfold L0
  refine ⟨⟨?_, fun j hj => ?_, fun hlt => ?_, ?_, ?_⟩, fun j hj => absurd hj (Nat.not_lt_zero _), fun hq => ?_⟩
  · simp only [hlen, List.length_set]
  · rw [getD_set64_ne _ _ (by omega) (by omega), getD_set64_ne _ _ (by omega) (by omega),
      getD_set64_ne _ _ (by omega) (by omega)]
    exact getD_set_ne2 (by omega)
  · rw [getD_set64_ne _ _ (by omega) (by omega), getD_set64_ne _ _ (by omega) (by omega),
      getD_set64_ne _ _ (by omega) (by omega)]
    exact getD_set_self2 htl
  · rw [u64At_set64_ne _ _ (by omega), u64At_set64_self _ _ _ (by simp only [hlen, List.length_set]; omega)]
  · rw [u64At_set64_self _ _ _ (by simp only [hlen, List.length_set]; omega)]
  · rw [u64At_set64_ne _ _ (by omega), u64At_set64_ne _ _ (by omega),
      show pl x + 4 + 2 * (x.bs.length / 8) = pl x + 2 * ((x.bs.length + 7) / 8 + 1) by omega,
      u64At_set64_self _ _ _ (by simp only [List.length_set]; omega)]

theorem wordsP_step {x : Args} {L : List (BitVec 32)} {i : Nat} (h : WordsP x L i) (hi : i < x.bs.length / 8)
    (hroom : pl x + 2 * ((x.bs.length + 7) / 8 + 2) ≤ x.img.us.length) :
    WordsP x (set64 L (pl x + 4 + 2 * i) ((chunk8 (x.b.data.toList)).getD i 0#64)) (i + 1) := by
  obtain ⟨⟨hlen, hag, hpad, hc0, hc1⟩, hfull, hz⟩ := h
  have hp : x.img.top ≤ pl x := by unfold pl; omega
  refine ⟨⟨by rw [set64_length]; exact hlen, fun j hj => ?_, fun hlt => ?_, ?_, ?_⟩, fun j hj => ?_, fun hq => ?_⟩
  · rw [getD_set64_ne _ _ (by omega) (by omega)]; exact hag j hj
  · rw [getD_set64_ne _ _ (by omega) (by omega)]; exact hpad hlt
  · rw [u64At_set64_ne _ _ (by omega)]; exact hc0
  · rw [u64At_set64_ne _ _ (by omega)]; exact hc1
  · by_cases hji : j = i
    · subst hji; rw [u64At_set64_self _ _ _ (by omega)]
    · rw [u64At_set64_ne _ _ (by omega)]; exact hfull j (by omega)
  · rw [u64At_set64_ne _ _ (by omega)]; exact hz hq

/-! ## A narrow store that lies across two units -/

theorem ptsW_eq64 (a y : BitVec 64) : (a ↦ₛ bytesW .W64 y) = (a ↦₆₄ y) := (ptsW_eq .W64 a y).symm

/-- A store of width `w` at byte `off % 4` of unit `off / 4` that reaches into the next unit: the 64-bit word over
the two units becomes `putW`. -/
@[xside] theorem _root_.ConLecheX86.Prove.Store.MemWr.of_words32_in_crossU {P F : SepProp} {a ea : BitVec 64}
    {us : List (BitVec 32)} {off : Nat} {w : Width} {v : w.type}
    (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hk : (ea - a).toNat = off)
    (_hc : 4 < off % 4 + w.bytes) (hin : off % 4 + w.bytes ≤ 8) (hoff : off / 4 + 1 < us.length) :
    X86WP.MemWr (Satisfies P) ea w v
      (Satisfies (X86WP.Heap.pointsToWords32 a (set64 us (off / 4) (putW (u64At us (off / 4)) (off % 4) w v)) ∗ F)) := by
  rw [ConLecheX86.Prove.Store.WordsU.addr_idx4_at hk]
  rw [ConLecheX86.Prove.Store.WordsU.words32_pair a us _ hoff, sepConj_assoc, ← ptsW_eq64] at h
  refine X86WP.Heap.MemWr.weaken (X86WP.Heap.MemWr.of_bytes_at (v := v) h (by rw [bytesW_length]; exact hin)) ?_
  intro m hm
  rw [← bytesW_putW _ _ _ _ hin, ptsW_eq64, ← sepConj_assoc,
    ConLecheX86.Prove.Store.WordsU.words32_pair_set a us _ hoff] at hm
  exact hm

/-! ## The last word -/

/-- A store into the last word keeps what is before it. -/
theorem doneP_of_last {x : Args} {L L' : List (BitVec 32)} (hB : Base x L) (hF : Full x L (x.bs.length / 8))
    (hbs : x.bs = (x.b.data.toList).map UInt8.toBitVec) (hlt : 8 * (x.bs.length / 8) < x.bs.length)
    (hlen : L'.length = L.length)
    (hag : ∀ k, k < pl x + 4 + 2 * (x.bs.length / 8) → L'.getD k 0 = L.getD k 0)
    (hw : (u64At L' (pl x + 4 + 2 * (x.bs.length / 8))).toNat =
      X86WP.Heap.leNat (x.bs.drop (8 * (x.bs.length / 8)))) : DoneP x L' := by
  obtain ⟨hl, hb, hpad, hc0, hc1⟩ := hB
  have hp : x.img.top ≤ pl x := by unfold pl; omega
  have hu : ∀ k, k + 1 < pl x + 4 + 2 * (x.bs.length / 8) → u64At L' k = u64At L k := fun k hk => by
    unfold u64At; rw [hag _ (by omega), hag _ (by omega)]
  refine ⟨⟨hlen.trans hl, fun j hj => (hag j (by omega)).trans (hb j hj), fun h => (hag _ (by omega)).trans (hpad h),
    (hu _ (by omega)).trans hc0, (hu _ (by omega)).trans hc1⟩, fun j hj => ?_⟩
  by_cases hjq : j < x.bs.length / 8
  · exact (hu _ (by omega)).trans (hF j hjq)
  · have e : j = x.bs.length / 8 := by omega
    rw [e]
    refine ConLecheX86.Prove.Store.GenChunkMk.Str.last_chunk hbs rfl rfl hlt ?_
    rw [hw, List.take_of_length_le (by rw [List.length_drop]; omega)]

/-- `andl $7, %ecx` after `movl %esi, %ecx`: the length modulo 8. -/
theorem and7 {r : BitVec 64} {n : Nat} (h : r.toNat = n) (h32 : n < 2 ^ 32) :
    BitVec.setWidth 32 r &&& 7#32 = BitVec.ofNat 32 (n % 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, h, show (7#32).toNat = 2 ^ 3 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  omega

/-- `negl %ecx; shll $3, %ecx; shrq %cl, ..`: the count is `8 (8 - r)`. -/
theorem cnt7 {r : Nat} (h0 : 0 < r) (h8 : r < 8) :
    ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 ((-(BitVec.ofNat 32 r)) <<< 3))).toNat &&& 63) = 8 * (8 - r) := by
  rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The byte offset of the narrow stores `c(%r8,%rsi)` into the last word (`r8 = B + 4 p`). -/
theorem offl {B r8 r d : BitVec 64} {c i e : Nat} (h8 : r8 = B + BitVec.ofNat 64 c * 4#64) (hr : r.toNat = i)
    (hd : d.toNat = e) (h : 4 * c + i + e < 2 ^ 62) : (r8 + r + d - B).toNat = 4 * c + i + e := by
  have e : r8 + r + d - B = BitVec.ofNat 64 c * 4#64 + (r + d) := by
    rw [h8, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm B, BitVec.add_sub_cancel]
  rw [e]
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hr, hd]
  omega

/-- The byte offset of `16(%r8)`. -/
theorem offl0 {B r8 : BitVec 64} {c : Nat} (h8 : r8 = B + BitVec.ofNat 64 c * 4#64)
    (h : 4 * c + 16 < 2 ^ 62) : (r8 + 16#64 - B).toNat = 4 * (c + 4) := by
  have e : r8 + 16#64 - B = BitVec.ofNat 64 c * 4#64 + 16#64 := by
    rw [h8, BitVec.add_assoc, BitVec.add_comm B, BitVec.add_sub_cancel]
  rw [e]
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- The byte offset of a load `-d(%rdi,%rsi)` that ends inside the text. -/
theorem offr {D r d : BitVec 64} {n e : Nat} (hr : r.toNat = n) (hd : d.toNat = e) (h : e ≤ n) :
    (D + r - d - D).toNat = n - e := by
  have e1 : D + r - d - D = r - d := by
    rw [BitVec.sub_eq_add_neg (x := D + r), BitVec.add_assoc, BitVec.add_comm D, BitVec.add_sub_cancel,
      ← BitVec.sub_eq_add_neg]
  rw [e1, BitVec.toNat_sub, hr, hd]
  have := r.isLt
  omega

/-- **The last word of a text with at least one full word** (`r = n % 8 > 0`): the 8 bytes that end at the text's
end, shifted down by `8 (8 - r)` bits, are the bytes from `8 (n / 8)` on. -/
theorem last_word {bs : List (BitVec 8)} {n : Nat} (hn : bs.length = n) (h8 : 8 ≤ n) :
    (wordOfBytes .W64 ((bs.drop (n - 8)).take 8)).toNat / 2 ^ (8 * (8 - n % 8)) =
      X86WP.Heap.leNat (bs.drop (8 * (n / 8))) := by
  rw [toNat_wordOfBytes (by rw [List.length_take]; exact Nat.min_le_left _ _),
    List.take_of_length_le (by rw [List.length_drop]; omega), leNat_drop, leNat_drop, Nat.div_div_eq_div_mul,
    ← Nat.pow_add]
  congr 2; omega

/-- A comparison of the length with a small number (`cmpl $c, %esi; jb`). -/
theorem cmp_len {r : BitVec 64} {n : Nat} (h : r.toNat = n)
    (h32 : n < 2 ^ 32) (c : Nat) (hc : c < 2 ^ 32) :
    (BitVec.setWidth 32 r).ult (BitVec.ofNat 32 c) = decide (n < c) := by
  rw [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, h, Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt hc]

/-- The first `k` bytes of a text as a number. -/
theorem val_take (bs : List (BitVec 8)) {k : Nat} {w : Width} (hk : k ≤ w.bytes) :
    (wordOfBytes w (bs.take k)).toNat = X86WP.Heap.leNat bs % 2 ^ (8 * k) := by
  rw [toNat_wordOfBytes (by rw [List.length_take]; omega), X86WP.Heap.leNat_take]; unfold X86WP.Heap.fld; simp

/-- The last `e` bytes of a text as a number. -/
theorem val_drop {bs : List (BitVec 8)} {n e : Nat} {w : Width} (hn : bs.length = n) (he : e ≤ w.bytes) (hen : e ≤ n) :
    (wordOfBytes w ((bs.drop (n - e)).take e)).toNat = X86WP.Heap.leNat bs / 2 ^ (8 * (n - e)) := by
  rw [toNat_wordOfBytes (by rw [List.length_take]; omega),
    List.take_of_length_le (by rw [List.length_drop]; omega), leNat_drop]

/-- The units of a last word that was 0. -/
theorem units_zero {L : List (BitVec 32)} {j : Nat} (h : u64At L j = 0#64) :
    (L.getD j 0).toNat = 0 ∧ (L.getD (j + 1) 0).toNat = 0 := by
  have := congrArg BitVec.toNat h
  rw [toNat_u64AtU, show (0#64).toNat = 0 from rfl] at this
  omega

/-- 5 to 7 bytes: the first 4, then the last 4 over them. -/
theorem word_567 {L : List (BitVec 32)} {bs : List (BitVec 8)} {j n : Nat} (hn : bs.length = n) (h5 : 5 ≤ n) (h8 : n < 8)
    (hj : j + 1 < L.length) (hz : u64At L j = 0#64) :
    (u64At (set64 (L.set j (wordOfBytes .W32 (bs.take 4))) j
      (putW (u64At (L.set j (wordOfBytes .W32 (bs.take 4))) j) (n - 4) .W32
        (wordOfBytes .W32 ((bs.drop (n - 4)).take 4)))) j).toNat = X86WP.Heap.leNat bs := by
  obtain ⟨-, z1⟩ := units_zero hz
  have hlt := X86WP.Heap.leNat_lt bs
  rw [hn] at hlt
  rw [u64At_set64_self _ _ _ (by rw [List.length_set]; exact hj), toNat_putW _ _ _ _ (by show n - 4 + 4 ≤ 8; omega),
    toNat_u64AtU, getD_set_self2 (by omega), getD_set_ne2 (by omega), z1]
  erw [val_take bs (w := .W32) (k := 4) (Nat.le_refl _), val_drop (w := .W32) (e := 4) hn (Nat.le_refl _) (by omega)]
  generalize X86WP.Heap.leNat bs = N at *
  rcases (by omega : n = 5 ∨ n = 6 ∨ n = 7) with rfl | rfl | rfl <;>
    simp only [Width.bytes, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow] at hlt ⊢ <;> omega

/-- 4 bytes, written twice. -/
theorem word_4 {L : List (BitVec 32)} {bs : List (BitVec 8)} {j n : Nat} (hn : bs.length = n) (h4 : n = 4)
    (hj : j + 1 < L.length) (hz : u64At L j = 0#64) :
    (u64At (L.set j (wordOfBytes .W32 ((bs.drop (n - 4)).take 4))) j).toNat = X86WP.Heap.leNat bs := by
  obtain ⟨-, z1⟩ := units_zero hz
  rw [toNat_u64AtU, getD_set_self2 (by omega), getD_set_ne2 (by omega), z1]
  erw [val_drop (w := .W32) (e := 4) hn (Nat.le_refl _) (by omega)]
  subst h4
  simp

/-- 2 or 3 bytes: the first 2, then the last one. -/
theorem word_23 {L : List (BitVec 32)} {bs : List (BitVec 8)} {j n : Nat} (hn : bs.length = n) (h2 : 2 ≤ n) (h4 : n < 4)
    (hj : j + 1 < L.length) (hz : u64At L j = 0#64) :
    (u64At (L.set j
      (putU ((L.set j (putU (L.getD j 0#32) 0 .W16 (wordOfBytes .W16 (bs.take 2)))).getD j 0#32) (n - 1) .W8
        (wordOfBytes .W8 ((bs.drop (n - 1)).take 1)))) j).toNat = X86WP.Heap.leNat bs := by
  obtain ⟨z0, z1⟩ := units_zero hz
  have hlt := X86WP.Heap.leNat_lt bs
  rw [hn] at hlt
  have z0' : (L.getD j 0#32).toNat = 0 := z0
  rw [toNat_u64AtU, getD_set_self2 (by omega), getD_set_ne2 (by omega), z1,
    toNat_putU _ _ _ _ (by show n - 1 + 1 ≤ 4; omega)]
  erw [getD_set_self2 (by omega), toNat_putU _ _ _ _ (by show 0 + 2 ≤ 4; omega), z0',
    val_take bs (w := .W16) (k := 2) (Nat.le_refl _), val_drop (w := .W8) (e := 1) hn (Nat.le_refl _) (by omega)]
  generalize X86WP.Heap.leNat bs = N at *
  rcases (by omega : n = 2 ∨ n = 3) with rfl | rfl <;>
    simp only [Width.bytes, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow] at hlt ⊢ <;> omega

/-- One byte. -/
theorem word_1 {L : List (BitVec 32)} {bs : List (BitVec 8)} {j n : Nat} (hn : bs.length = n) (h1 : n = 1)
    (hj : j + 1 < L.length) (hz : u64At L j = 0#64) :
    (u64At (L.set j (putU (L.getD j 0#32) 0 .W8 (wordOfBytes .W8 (bs.take 1)))) j).toNat = X86WP.Heap.leNat bs := by
  obtain ⟨z0, z1⟩ := units_zero hz
  have hlt := X86WP.Heap.leNat_lt bs
  rw [hn] at hlt
  have z0' : (L.getD j 0#32).toNat = 0 := z0
  rw [toNat_u64AtU, getD_set_self2 (by omega), getD_set_ne2 (by omega), z1]
  erw [toNat_putU _ _ _ _ (by show 0 + 1 ≤ 4; omega), z0', val_take bs (w := .W8) (k := 1) (Nat.le_refl _)]
  generalize X86WP.Heap.leNat bs = N at *
  subst h1
  simp only [Width.bytes, Nat.reduceMul, Nat.reduceAdd, Nat.reducePow] at hlt ⊢; omega

/-- **The candidate of `st_intern_str` at unit `c`, second form**: header word 1052
(`T_STR | F_NRES`), the length word at unit `c + 2`, the chunk words from unit `c + 4`. -/
theorem cand_str2 {st : Store} {L : List (BitVec 32)} {c : Nat} {b : ByteArray} {n : Nat}
    (hn : n = b.size)
    (h0 : u64At L c = 1052#64) (h1 : u64At L (c + 2) = BitVec.ofNat 64 n)
    (hfull : ∀ j, j < (n + 7) / 8 → u64At L (c + 4 + 2 * j) = (chunk8 b.data.toList).getD j 0#64) :
    GenVar.CandOK st L c (bytesNode b) := by
  have hh := hdrAt_of_u64At h0 (by decide)
  have hnb : ∀ n, bytesNode b ≠ .e (.natLit n) := fun n h => by
    have := tagOf_bytes b
    rw [h] at this; cases this
  refine ⟨?_, ?_, ?_, (fun n h => absurd h (hnb n)), (fun n h => absurd h (hnb n)), ?_⟩
  · rw [h0]; decide
  · rw [hh, hdrOf_bytes, resOf_bytes]
    exact ⟨by rw [tagOf_bytes]; decide, propext (by decide), propext (by decide),
      propext (by decide), by decide⟩
  · rcases ConLecheX86.Link.bytesNode_cases b with ⟨s, -, h⟩ | ⟨-, h⟩ <;> rw [h] <;> trivial
  · intro j hj
    have hl : (genKeyWords (bytesNode b)).length = 1 + (n + 7) / 8 := by
      rw [genKeyWords_bytes, List.length_cons, gen_chunk8_length _ _ (Nat.le_refl _), Array.length_toList, hn]
      show (b.size + 7) / 8 + 1 = _
      omega
    rw [hl] at hj
    rw [genOff_bytes, genKeyWords_bytes]
    cases j with
    | zero => rw [List.getD_cons_zero, ← hn, show c + 2 * (0 + 1 + 0) = c + 2 by omega]; exact h1
    | succ j =>
      rw [List.getD_cons_succ, show c + 2 * (0 + 1 + (j + 1)) = c + 4 + 2 * j by omega]
      exact hfull j (by omega)

/-- A STRING node is not a 12-byte node: its placement is `top + top % 2`. -/
theorem placeU_bytes (top : Nat) (b : ByteArray) : placeU top (bytesNode b) = top + top % 2 := by
  rcases ConLecheX86.Link.bytesNode_cases b with ⟨s, rfl, h⟩ | ⟨-, h⟩ <;> rw [h] <;> rfl

theorem units_bytes (b : ByteArray) : (bytesNode b).units = 2 * (2 + (b.size + 7) / 8) := by
  rcases ConLecheX86.Link.bytesNode_cases b with ⟨s, rfl, h⟩ | ⟨-, h⟩ <;> rw [h] <;> rfl

theorem isLs_bytes (b : ByteArray) : (bytesNode b).isLs = false := by
  rcases ConLecheX86.Link.bytesNode_cases b with ⟨s, rfl, h⟩ | ⟨-, h⟩ <;> rw [h] <;> rfl

theorem chunk2_bytes (b : ByteArray) : (bytesNode b).chunk2 = true := by
  rcases ConLecheX86.Link.bytesNode_cases b with ⟨s, rfl, h⟩ | ⟨-, h⟩ <;> rw [h] <;> rfl

end ConLecheX86.F2.Prove.Store.GenChunkMk.Str
