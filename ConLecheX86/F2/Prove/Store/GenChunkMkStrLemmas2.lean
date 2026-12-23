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

/-- The byte offset of the byte store `movb %r10b, 16(%r8,%rax)` (`st_intern_str.s:84`, `r8 = B + 4 c`):
byte `4 (c + 4) + i`. -/
theorem offb_r8_16 {B r8 r : BitVec 64} {c i : Nat} (h8 : r8 = B + BitVec.ofNat 64 c * 4#64) (hr : r.toNat = i)
    (h : 4 * c + 16 + i < 2 ^ 62) : (r8 + r + 16#64 - B).toNat = 4 * (c + 4) + i := by
  have e : r8 + r + 16#64 - B = BitVec.ofNat 64 c * 4#64 + (r + 16#64) := by
    rw [h8, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm B, BitVec.add_sub_cancel]
  rw [e]
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hr]
  omega

/-! The halves of the candidate's constant header word, in the form the stepper leaves them. -/
theorem lo_1052 : BitVec.extractLsb' 0 32 (1052#64) = 1052#32 := by decide
theorem hi_1052 : BitVec.extractLsb' 32 32 (1052#64) = 0#32 := by decide

/-! ## A byte store into the two units of a 64-bit word -/

/-- The unit list after a byte store at byte `o` (`o < 8`) of the 64-bit word at unit `c`: unit `c + o / 4`, byte
`o % 4` (the form `MemWr.of_words32_in_atU` leaves). -/
def putB (L : List (BitVec 32)) (c o : Nat) (v : BitVec 8) : List (BitVec 32) :=
  L.set (c + o / 4) (putU (L.getD (c + o / 4) 0#32) (o % 4) .W8 v)

theorem putB_length (L : List (BitVec 32)) (c o : Nat) (v : BitVec 8) : (putB L c o v).length = L.length := by
  unfold putB; rw [List.length_set]

theorem getD_putB_ne (L : List (BitVec 32)) {c o k : Nat} (v : BitVec 8) (h : k ≠ c + o / 4) :
    (putB L c o v).getD k 0 = L.getD k 0 := by
  unfold putB; exact getD_set_ne2 (by omega)

theorem u64At_putB_ne (L : List (BitVec 32)) {c o k : Nat} (v : BitVec 8) (ho : o < 8) (h : k + 1 < c ∨ c + 1 < k) :
    u64At (putB L c o v) k = u64At L k := by
  unfold u64At
  rw [getD_putB_ne L v (by omega), getD_putB_ne L v (by omega)]

theorem u64At_putB {L : List (BitVec 32)} {c o : Nat} (v : BitVec 8) (ho : o < 8) (hc : c + 1 < L.length) :
    u64At (putB L c o v) c = putW (u64At L c) o .W8 v := by
  apply BitVec.eq_of_toNat_eq
  have hx := (L.getD c 0#32).isLt
  have hy := (L.getD (c + 1) 0#32).isLt
  have hv := v.isLt
  rw [toNat_u64AtU, toNat_putW _ _ _ _ (by show o + 1 ≤ 8; omega), toNat_u64AtU]
  unfold putB
  by_cases h4 : o < 4
  · have e : c + o / 4 = c := by omega
    have e2 : o % 4 = o := by omega
    rw [e, e2, getD_set_self2 (by omega), getD_set_ne2 (by omega),
      toNat_putU _ _ _ _ (by show o + 1 ≤ 4; omega)]
    generalize (L.getD c 0#32).toNat = X at *
    generalize (L.getD (c + 1) 0#32).toNat = Y at *
    generalize v.toNat = V at *
    rcases (by omega : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3) with rfl | rfl | rfl | rfl <;>
      simp only [Width.bytes, Nat.reduceMul, Nat.reduceAdd, Nat.reducePow] <;> omega
  · have e : c + o / 4 = c + 1 := by omega
    have e2 : o % 4 = o - 4 := by omega
    rw [e, e2, getD_set_ne2 (by omega), getD_set_self2 (by omega),
      toNat_putU _ _ _ _ (by show o - 4 + 1 ≤ 4; omega)]
    generalize (L.getD c 0#32).toNat = X at *
    generalize (L.getD (c + 1) 0#32).toNat = Y at *
    generalize v.toNat = V at *
    rcases (by omega : o = 4 ∨ o = 5 ∨ o = 6 ∨ o = 7) with rfl | rfl | rfl | rfl <;>
      simp only [Width.bytes, Nat.reduceMul, Nat.reduceAdd, Nat.reducePow, Nat.reduceSub] <;> omega

/-! ## The invariants of the cuts, over the unit list -/

open ConLecheX86.F2.Prove.Store.InternBytes (Args internBytesC)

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

def BytesP (x : Args) (L : List (BitVec 32)) (i : Nat) : Prop :=
  Base x L ∧ Full x L (x.bs.length / 8) ∧
    (u64At L (pl x + 4 + 2 * (x.bs.length / 8))).toNat =
      X86WP.Heap.leNat ((x.bs.drop (8 * (x.bs.length / 8))).take (i - 8 * (x.bs.length / 8)))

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

theorem bytesP_step {x : Args} {L : List (BitVec 32)} {i : Nat} (h : BytesP x L i)
    (hi8 : 8 * (x.bs.length / 8) ≤ i) (hi : i < x.bs.length)
    (hroom : pl x + 2 * ((x.bs.length + 7) / 8 + 2) ≤ x.img.us.length) :
    BytesP x (putB L (pl x + 4 + 2 * (x.bs.length / 8)) (i - 8 * (x.bs.length / 8)) (x.bs.getD i 0#8)) (i + 1) := by
  obtain ⟨⟨hlen, hag, hpad, hc0, hc1⟩, hfull, hz⟩ := h
  have hp : x.img.top ≤ pl x := by unfold pl; omega
  have ho : i - 8 * (x.bs.length / 8) < 8 := by omega
  refine ⟨⟨by rw [putB_length]; exact hlen, fun j hj => ?_, fun hlt => ?_, ?_, ?_⟩, fun j hj => ?_, ?_⟩
  · rw [getD_putB_ne _ _ (by omega)]; exact hag j hj
  · rw [getD_putB_ne _ _ (by omega)]; exact hpad hlt
  · rw [u64At_putB_ne _ _ ho (by omega)]; exact hc0
  · rw [u64At_putB_ne _ _ ho (by omega)]; exact hc1
  · rw [u64At_putB_ne _ _ ho (by omega)]; exact hfull j hj
  · rw [u64At_putB _ ho (by omega), show i + 1 - 8 * (x.bs.length / 8) = (i - 8 * (x.bs.length / 8)) + 1 by omega]
    exact ConLecheX86.Prove.Store.GenChunkMk.Str.putW_byte (by rw [List.length_drop]; omega) ho hz
      (by rw [ConLecheX86.Prove.Store.GenChunkMk.Str.getD_drop8]; congr 1; omega)

theorem doneP_of_bytes {x : Args} {L : List (BitVec 32)} (h : BytesP x L x.bs.length)
    (hbs : x.bs = (x.b.data.toList).map UInt8.toBitVec) (hlt : 8 * (x.bs.length / 8) < x.bs.length) :
    DoneP x L := by
  obtain ⟨hb, hfull, hz⟩ := h
  refine ⟨hb, fun j hj => ?_⟩
  by_cases hjq : j < x.bs.length / 8
  · exact hfull j hjq
  · have e : j = x.bs.length / 8 := by omega
    rw [e]
    exact ConLecheX86.Prove.Store.GenChunkMk.Str.last_chunk hbs rfl rfl hlt hz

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
  refine ⟨?_, ?_, ?_, (fun n h => absurd h (hnb n)), ?_⟩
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
