module

public import Leap.Bytes.Place
public import Leap.Binary.Machine
public import Leap.Start.Heap

/-!
# The tables of a section as the image of a Kraken program

The statements of `Leap/Statement/` ask for the image of the text's data directives in memory (`textImage`): one
read-only block for each data directive, at the address the layout gives it. The statements of `Leap/Binary/` ask
for the bytes of a section, read-only, at its address (`Section.ro`). This file proves that the two are the same
memory when the section holds the program (`Seg`). Nothing here is trusted.

* `Section.num_byte`: the byte `j` of a reading of several bytes is the reading of one byte at that place, for a
  section whose chunks are numbers of `chunkBytes` bytes (`Section.WF`).
* `image_none`: a part without a data directive has the empty image.
* `Seg.image`: a part without an instruction, whose data directives have at most `chunkBytes` bytes each, has as
  its image the read-only block of the bytes of the section it is laid over.
-/

public section

namespace Leap.Bytes

open Kraken (Labels label? label! Layout WellFormedLayout)
open ConLecheX86.Check
open ConLecheX86.Start (roBlock holds_roBlock holds_ro_unique)
open X86WP.Heap
open Leap.Machine

/-! ## One byte of a reading of several -/

/-- **Every chunk of the section is a number of `chunkBytes` bytes.** -/
@[expose] def Section.WF (s : Section) : Prop := ∀ q, s.chunk q < 2 ^ (8 * chunkBytes)

/-- The chunks of a section are numbers of `chunkBytes` bytes when each row's are: a test on the data. -/
theorem Section.wf_of_rows (s : Section)
    (h : (s.rows.all fun row => row.all fun c => decide (c < 2 ^ (8 * chunkBytes))) = true) : s.WF := by
  intro q
  unfold Section.chunk
  simp only [List.getD_eq_getElem?_getD]
  cases hr : s.rows[q / rowChunks]? with
  | none => exact Nat.two_pow_pos _
  | some row =>
    have hrow := List.all_eq_true.mp h row (List.mem_of_getElem? hr)
    simp only [Option.getD_some]
    cases hc : row[q % rowChunks]? with
    | none => exact Nat.two_pow_pos _
    | some c => exact of_decide_eq_true (List.all_eq_true.mp hrow c (List.mem_of_getElem? hc))

theorem leBytes_getElem? : ∀ (n v j : Nat), j < n → (leBytes n v)[j]? = some (v / 256 ^ j % 256)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, v, 0, _ => by simp [leBytes]
  | n + 1, v, j + 1, h => by
    rw [leBytes, List.getElem?_cons_succ, leBytes_getElem? n (v / 256) j (by omega),
      Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

theorem leBytes_len (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytes, ih]

/-- The byte `j` of the low `n` bytes of `T >>> 8 r`. -/
theorem shift_byte (T r n j : Nat) (hj : j < n) :
    (T >>> (8 * r)) % 256 ^ n / 256 ^ j % 256 = T / 2 ^ (8 * (r + j)) % 256 := by
  have hn : 256 ^ n = 256 ^ j * 256 ^ (n - j) := by rw [← Nat.pow_add]; congr 1; omega
  have hd : (256 : Nat) ∣ 256 ^ (n - j) := by
    have : n - j = (n - j - 1) + 1 := by omega
    rw [this, Nat.pow_succ]
    exact Nat.dvd_mul_left _ _
  have h256 : (256 : Nat) ^ j = 2 ^ (8 * j) := by rw [Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, hn, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd,
    Nat.div_div_eq_div_mul, h256, ← Nat.pow_add, ← Nat.mul_add]

/-- Past the first of two chunks, a reading is a reading of the second. -/
theorem cross_byte (c0 c1 C k : Nat) (h0 : c0 < 2 ^ (8 * C)) (hk : C ≤ k) :
    (c0 + c1 <<< (8 * C)) / 2 ^ (8 * k) % 256 = c1 / 2 ^ (8 * (k - C)) % 256 := by
  have e : 8 * k = 8 * C + 8 * (k - C) := by omega
  rw [Nat.shiftLeft_eq, e, Nat.pow_add, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h0, Nat.zero_add]

/-- Inside the first of two chunks, the low byte of a reading does not see the second. -/
theorem low_byte (c1 c2 C r : Nat) (hr : r < C) :
    (c1 + c2 <<< (8 * C)) / 2 ^ (8 * r) % 256 = c1 / 2 ^ (8 * r) % 256 := by
  have e : 8 * C = 8 * (C - r) - 8 + 8 + 8 * r := by omega
  have e2 : c2 * 2 ^ (8 * C) = (c2 * 2 ^ (8 * (C - r) - 8) * 2 ^ 8) * 2 ^ (8 * r) := by
    rw [e, Nat.pow_add, Nat.pow_add, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
  have h256 : (256 : Nat) = 2 ^ 8 := rfl
  rw [Nat.shiftLeft_eq, e2, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), h256, Nat.add_mul_mod_self_right]

/-- **The byte `j` of a reading of `n` bytes at `o` is the reading of one byte at `o + j`**, when the reading does
not go past the chunk after the one that holds `o`. -/
theorem Section.num_byte (s : Section) (hwf : s.WF) {o n j : Nat} (hj : j < n)
    (hn : o % chunkBytes + n ≤ 2 * chunkBytes) : s.num o n / 256 ^ j % 256 = s.num (o + j) 1 := by
  have hC : chunkBytes = 1024 := rfl
  have hq := hwf (o / chunkBytes)
  simp only [Section.num, Nat.pow_one]
  rw [shift_byte _ _ _ _ hj, Nat.shiftRight_eq_div_pow]
  by_cases hc : o % chunkBytes + j < chunkBytes
  · have e1 : (o + j) / chunkBytes = o / chunkBytes := by rw [hC] at hc ⊢; omega
    have e2 : (o + j) % chunkBytes = o % chunkBytes + j := by rw [hC] at hc ⊢; omega
    rw [e1, e2]
  · have e1 : (o + j) / chunkBytes = o / chunkBytes + 1 := by rw [hC] at hc hn ⊢; omega
    have e2 : (o + j) % chunkBytes = o % chunkBytes + j - chunkBytes := by rw [hC] at hc hn ⊢; omega
    have hr : o % chunkBytes + j - chunkBytes < chunkBytes := by rw [hC] at hc hn ⊢; omega
    rw [e1, e2, cross_byte _ _ _ _ hq (by omega), low_byte _ _ _ _ hr]

/-- A reading of at most `chunkBytes` bytes is the bytes of the section at that place. -/
theorem Section.bytes_range (s : Section) (hwf : s.WF) (o : Nat) {n : Nat} (hn : n ≤ chunkBytes) :
    (s.bytes o n).map (BitVec.ofNat 8) = range s o (o + n) := by
  have hC : chunkBytes = 1024 := rfl
  apply List.ext_getElem?
  intro j
  unfold Section.bytes Leap.Machine.range
  rw [List.getElem?_map, List.getElem?_map, Nat.add_sub_cancel_left]
  by_cases hj : j < n
  · rw [leBytes_getElem? n _ j hj, List.getElem?_range hj, Option.map_some, Option.map_some]
    unfold byteAt
    rw [s.num_byte hwf hj (by rw [hC] at hn ⊢; omega)]
  · rw [List.getElem?_eq_none (by rw [leBytes_len]; omega),
      List.getElem?_eq_none (by rw [List.length_range]; omega)]
    rfl

/-- The bytes up to `o'` are the bytes up to `m` and then the bytes from `m`. -/
theorem range_append (s : Section) {o m o' : Nat} (h1 : o ≤ m) (h2 : m ≤ o') :
    range s o o' = range s o m ++ range s m o' := by
  have e : o' - o = (m - o) + (o' - m) := by omega
  unfold Leap.Machine.range
  rw [e, List.range_add, List.map_append, List.map_map]
  refine congrArg (_ ++ ·) ?_
  apply List.map_congr_left
  intro j _
  show byteAt s (o + (m - o + j)) = byteAt s (m + j)
  rw [show o + (m - o + j) = m + j by omega]

/-! ## Two blocks side by side -/

theorem sub_add_ofNat_toNat {a x : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) (h : n ≤ (x - a).toNat) :
    (x - (a + BitVec.ofNat 64 n)).toNat = (x - a).toNat - n := by
  have : (BitVec.ofNat 64 n).toNat = n := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  bv_omega

theorem sub_add_ofNat_big {a x : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) (h : (x - a).toNat < n) :
    (x - (a + BitVec.ofNat 64 n)).toNat = 2 ^ 64 + (x - a).toNat - n := by
  have : (BitVec.ofNat 64 n).toNat = n := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  bv_omega

/-- A read-only block of `xs ++ ys` is the block of `xs` and, after it, the block of `ys`. -/
theorem roBlock_append (a : BitVec 64) (xs ys : List (BitVec 8)) (hl : (xs ++ ys).length < 2 ^ 64) :
    (roBlock a xs).Disjoint (roBlock (a + BitVec.ofNat 64 xs.length) ys) ∧
      roBlock a (xs ++ ys) = (roBlock a xs).union (roBlock (a + BitVec.ofNat 64 xs.length) ys) := by
  have hx : xs.length < 2 ^ 64 := by simp only [List.length_append] at hl; omega
  have hy : xs.length + ys.length < 2 ^ 64 := by simpa using hl
  refine ⟨⟨fun x => ?_, fun _ => Or.inl rfl⟩, ?_⟩
  · by_cases hi : (x - a).toNat < xs.length
    · refine Or.inr (Or.inl ?_)
      show (ys[(x - (a + BitVec.ofNat 64 xs.length)).toNat]?).map HeapCell.ro = none
      rw [sub_add_ofNat_big hx hi, List.getElem?_eq_none (by omega)]
      rfl
    · refine Or.inl ?_
      show (xs[(x - a).toNat]?).map HeapCell.ro = none
      rw [List.getElem?_eq_none (by omega)]
      rfl
  · apply Heap.ext
    · funext x
      show ((xs ++ ys)[(x - a).toNat]?).map HeapCell.ro =
        ((xs[(x - a).toNat]?).map HeapCell.ro).or
          ((ys[(x - (a + BitVec.ofNat 64 xs.length)).toNat]?).map HeapCell.ro)
      by_cases hi : (x - a).toNat < xs.length
      · rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
        rfl
      · rw [List.getElem?_append_right (by omega), sub_add_ofNat_toNat hx (by omega),
          List.getElem?_eq_none (l := xs) (by omega)]
        rfl
    · rfl

/-- `P` of a block, then `Q` of the block after it. -/
theorem holds_ro_append {Q : SepProp} (a : BitVec 64) (xs ys : List (BitVec 8))
    (hl : (xs ++ ys).length < 2 ^ 64) (hQ : Q.holds (roBlock (a + BitVec.ofNat 64 xs.length) ys)) :
    (pointsToBytesRO a xs ∗ Q).holds (roBlock a (xs ++ ys)) := by
  obtain ⟨hd, he⟩ := roBlock_append a xs ys hl
  have hx : xs.length ≤ 2 ^ 64 := by simp only [List.length_append] at hl; omega
  exact ⟨roBlock a xs, _, hd, he, holds_roBlock xs a hx, hQ⟩

/-! ## The image of a part -/

/-- A directive of a code part: an instruction or a label. -/
@[expose] def isCodeDir : Directive → Bool
  | .instr _ => true
  | .label _ => true
  | _ => false

/-- A directive of a table part: a label, or a byte array or a word that holds a number, of at most `chunkBytes`
bytes. -/
@[expose] def isTableDir : Directive → Bool
  | .label _ => true
  | .byteArray arr => decide (arr.size ≤ chunkBytes)
  | .word n (.int64 _) => decide (n ≤ chunkBytes)
  | _ => false

theorem emp_sepConj_emp : (emp ∗ emp : SepProp) = emp := by
  apply SepProp.ext
  funext h
  apply propext
  constructor
  · rintro ⟨h₁, h₂, -, rfl, e1, e2⟩
    have e1' : h₁ = Heap.empty := e1
    have e2' : h₂ = Heap.empty := e2
    subst e1' e2'
    rfl
  · intro e
    have e' : h = Heap.empty := e
    subst e'
    exact ⟨Heap.empty, Heap.empty, ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩, rfl, rfl, rfl⟩

/-- **A part without a data directive has the empty image.** -/
theorem image_none [Labels] (addr : Nat → Int64) :
    ∀ (ds : Program) (i : Nat), (∀ d ∈ ds, isCodeDir d = true) → imageFrom addr ds i = emp
  | [], _, _ => rfl
  | d :: ds, i, h => by
    have ih := image_none addr ds (i + 1) fun d hd => h d (List.mem_cons_of_mem _ hd)
    have hd := h d List.mem_cons_self
    show pointsToBytesRO _ (dirImage d (addr i)) ∗ imageFrom addr ds (i + 1) = emp
    rw [ih]
    cases d with
    | instr _ => exact emp_sepConj_emp
    | label _ => exact emp_sepConj_emp
    | byteArray _ => exact nomatch hd
    | word _ _ => exact nomatch hd

theorem range_self (s : Section) (o : Nat) : range s o o = [] := by
  simp [range]

theorem range_length (s : Section) (o o' : Nat) : (range s o o').length = o' - o := by
  simp [range]

theorem at_toBitVec (s : Section) (o : Nat) : (s.at o).toBitVec = BitVec.ofNat 64 (s.addr + o) := by
  unfold Section.at
  rw [Int64.toBitVec_ofNat']

/-- The image of a table directive that `step` has taken is the bytes of the section at its place, with any
labels (the directive names none). -/
theorem step_image {L : Labels} (L' : Labels) (s : Section) (hwf : s.WF) {o o' : Nat} {d : Directive}
    (hd : isTableDir d = true) (h : @step L s o d = some o') :
    @dirImage L' d (s.at o) = range s o o' := by
  cases d with
  | instr _ => exact nomatch hd
  | label l =>
    obtain ⟨rfl, -⟩ := @step_label L s _ _ _ h
    rw [range_self]
    rfl
  | byteArray arr =>
    obtain ⟨rfl, himg⟩ := @step_byteArray L s _ _ _ h
    rw [← s.bytes_range hwf o (of_decide_eq_true hd), himg]
    rfl
  | word n e =>
    cases e with
    | int64 v =>
      obtain ⟨rfl, himg⟩ := @step_word L s _ _ _ _ h
      rw [← s.bytes_range hwf o (of_decide_eq_true hd), himg]
      rfl
    | _ => exact nomatch hd

/-- **The image of a part of tables is the read-only block of the bytes of the section it is laid over**: from
the directive `i` of the part on, the block of the bytes from the offset the walk has reached up to the end. -/
theorem Seg.image_from {L : Labels} {prog : Program} {l : Layout prog} {s : Section} {K o o' : Nat}
    {ds : Program} (h : Seg L prog l s K o ds o') (hK : prog.toExecutable.addrOf K = s.at o) (hwf : s.WF)
    (hend : s.addr + o' < 2 ^ 64) (L' : Labels) :
    ∀ (rest : Program) (i oi : Nat), ds.drop i = rest → @walk L s o (ds.take i) = some oi →
      (∀ d ∈ rest, isTableDir d = true) →
      (@imageFrom L' (fun i => prog.toExecutable.addrOf (K + i)) rest i).holds
        (roBlock (BitVec.ofNat 64 (s.addr + oi)) (range s oi o')) := by
  intro rest
  induction rest with
  | nil =>
    intro i oi hdrop hw _
    have hi : ds.length ≤ i := List.drop_eq_nil_iff.mp hdrop
    rw [List.take_of_length_le hi] at hw
    obtain rfl : oi = o' := Option.some.inj (hw.symm.trans h.holds)
    rw [range_self]
    rfl
  | cons d rest ih =>
    intro i oi hdrop hw htab
    have hlt : i < ds.length := by
      refine Nat.lt_of_not_le fun hle => ?_
      rw [List.drop_eq_nil_iff.mpr hle] at hdrop
      exact nomatch hdrop
    have hdc : ds.drop i = ds[i] :: ds.drop (i + 1) := List.drop_eq_getElem_cons hlt
    rw [hdc] at hdrop
    obtain ⟨rfl, hdrop'⟩ := List.cons.inj hdrop
    have hd : ds[i]? = some ds[i] := List.getElem?_eq_getElem hlt
    obtain ⟨oi₂, oi', h1, h2, h3⟩ := @walk_at L s _ _ _ h.holds _ _ hd
    obtain rfl : oi₂ = oi := Option.some.inj (h1.symm.trans hw)
    have hle : oi₂ ≤ oi' := @step_le L s _ _ _ h2
    have hle' : oi' ≤ o' := by
      obtain ⟨o₂, h4, h5⟩ := @walk_take L s _ _ _ h.holds (i + 1)
      obtain rfl : o₂ = oi' := Option.some.inj (h4.symm.trans h3)
      exact @walk_le L s _ _ _ h5
    have ih' := ih (i + 1) oi' hdrop' h3 fun d hd => htab d (List.mem_cons_of_mem _ hd)
    have haddr := h.addr hK (Nat.le_of_lt hlt) hw
    have himg := step_image L' s hwf (htab _ List.mem_cons_self) h2
    show (pointsToBytesRO (prog.toExecutable.addrOf (K + i)).toBitVec
      (@dirImage L' ds[i] (prog.toExecutable.addrOf (K + i))) ∗
        @imageFrom L' (fun i => prog.toExecutable.addrOf (K + i)) rest (i + 1)).holds _
    rw [haddr, himg, range_append s hle hle', at_toBitVec]
    refine holds_ro_append _ _ _ ?_ ?_
    · rw [← range_append s hle hle', range_length]
      omega
    · rw [range_length, ← BitVec.ofNat_add, show s.addr + oi₂ + (oi' - oi₂) = s.addr + oi' by omega]
      exact ih'

/-- **The image of a part of tables that fills a section is the section in memory** (`Loaded`). -/
theorem Seg.image {L : Labels} {prog : Program} {l : Layout prog} {s : Section} {K : Nat} {ds : Program}
    (h : Seg L prog l s K 0 ds s.size) (hK : prog.toExecutable.addrOf K = s.at 0) (hwf : s.WF)
    (hend : s.addr + s.size < 2 ^ 64) (htab : ∀ d ∈ ds, isTableDir d = true) (L' : Labels) :
    @imageFrom L' (fun i => prog.toExecutable.addrOf (K + i)) ds 0 = Loaded s := by
  have hh := h.image_from hK hwf hend L' ds 0 0 rfl rfl htab
  apply SepProp.ext
  funext hp
  apply propext
  constructor
  · intro e
    rw [@ConLecheX86.Start.imageFrom_unique L' _ _ _ _ _ e hh]
    exact holds_roBlock _ _ (by rw [range_length]; omega)
  · intro e
    have e2 : (pointsToBytesRO (BitVec.ofNat 64 s.addr) (range s 0 s.size)).holds
        (roBlock (BitVec.ofNat 64 (s.addr + 0)) (range s 0 s.size)) :=
      holds_roBlock _ _ (by rw [range_length]; omega)
    rw [holds_ro_unique _ _ _ _ e e2]
    exact hh

/-! ## A section in memory, as a heap -/

open Std Std.ExtHashMap in
/-- **The heap of a section in memory**: its bytes as read-only cells at its address. -/
@[expose] def sectionHeap (s : Section) : Heap := roBlock (BitVec.ofNat 64 s.addr) (range s 0 s.size)

/-- The heap of a section is a heap of `Loaded`. -/
theorem sectionHeap_holds (s : Section) (h : s.addr + s.size < 2 ^ 64) : (Loaded s).holds (sectionHeap s) :=
  holds_roBlock _ _ (by rw [range_length]; omega)

open Std Std.ExtHashMap in
/-- A memory that has the bytes of a section at its address matches the heap of the section. -/
theorem sectionHeap_matches (s : Section) {m : DataMem}
    (h : ∀ i, i < s.size → m[BitVec.ofNat 64 (s.addr + i)]? = some (UInt8.ofBitVec (byteAt s i))) :
    (sectionHeap s).KMatches m := by
  intro a c hc
  obtain ⟨hi, rfl⟩ := ConLecheX86.Start.block_some hc
  have hi' : (a - BitVec.ofNat 64 s.addr).toNat < s.size := by
    rw [range_length] at hi
    omega
  have ht := h _ hi'
  rw [BitVec.ofNat_add, ← ConLecheX86.Start.eq_add_of_sub] at ht
  rw [get?_eq_getElem?, ht]
  simp [range, HeapCell.byte]

/-- An address inside a block that does not wrap. -/
theorem in_block {a n : Nat} (h : a + n < 2 ^ 64) {x : BitVec 64} (hx : (x - BitVec.ofNat 64 a).toNat < n) :
    a ≤ x.toNat ∧ x.toNat < a + n := by
  have e := ConLecheX86.Start.eq_add_of_sub (BitVec.ofNat 64 a) x
  have hx' : x.toNat = a + (x - BitVec.ofNat 64 a).toNat := by
    conv => lhs; rw [e]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (x - BitVec.ofNat 64 a).toNat < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  omega

/-- The heap of a section has no cell outside the section's addresses. -/
theorem sectionHeap_none (s : Section) (hf : s.addr + s.size < 2 ^ 64) {x : BitVec 64}
    (hx : ¬ (s.addr ≤ x.toNat ∧ x.toNat < s.addr + s.size)) : (sectionHeap s).phys x = none :=
  ConLecheX86.Start.block_none _ fun hlt => hx (in_block hf (by rw [range_length] at hlt; omega))

end Leap.Bytes
