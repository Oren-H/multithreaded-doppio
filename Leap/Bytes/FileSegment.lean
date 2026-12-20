module

public import Leap.Bytes.File

/-!
# What a section that is a segment gives: its bytes are the bytes of the file

`Section.IsSegment s f g` (`Leap/Bytes/File.lean`) states that the rows of the section `s` are the rows that
`File.sliceRows` cuts out of the file `f` at the segment `g`. The theorems of `Leap/Bytes` read a section with
`Section.num`, and a loader is described by the bytes of the file. This file proves that the two readings agree,
so that a theorem about `s.num` is a theorem about the bytes of the file at the segment's offset. Nothing here is
trusted.

* `Section.IsSegment.chunk_eq`: a chunk of the section is the chunk of the file at the same place, cut to the
  bytes of the segment that are in it.
* `Section.IsSegment.chunk_lt`: every chunk of the section is a number of `chunkBytes` bytes. This is
  `Section.WF` of `Leap/Bytes/PlaceImage.lean`, which is otherwise a test on the section's data
  (`Section.wf_of_rows`).
* `Section.IsSegment.byte_eq`: the byte of the section at the offset `o < s.size` is the byte of the file at the
  offset `g.offset + o`. No side condition.
* `Section.IsSegment.num_eq`: a reading of `n ≤ chunkBytes` bytes inside the section is the same reading of the
  file. It has one side condition, on a reading that goes from one chunk into the next: the chunk of the file
  where the reading starts is a number of `chunkBytes` bytes. `File.num` puts two chunks of the file side by side
  by adding them, and `IsSegment` says nothing of a chunk of the file above its `chunkBytes` bytes.
* `Section.IsSegment.bytewise`: what `IsSegment` states, with the bytes in the place of the rows: the segment is
  a loaded one with as many bytes in memory as in the file, the section's address and size are the segment's, and
  every byte of the section is the byte of the file.
-/

public section

namespace Leap.Bytes

/-- The entry `i` of a list written as `F 0, F 1, .., F (a - 1)`. -/
private theorem getD_map_range {α : Type} (F : Nat → α) (a i : Nat) (d : α) :
    ((List.range a).map F).getD i d = if i < a then F i else d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : i < a
  · rw [List.getElem?_range h, ite_eq_left h]
    rfl
  · rw [List.getElem?_eq_none (by rw [List.length_range]; omega), ite_eq_right h]
    rfl

/-- **The chunk `k` of the rows that `sliceRows` cuts out of a file**: the chunk of the file, cut to the bytes
that are left of `size` (none past the last chunk). -/
theorem File.sliceRows_chunk (f : File) (off size k : Nat) :
    ((f.sliceRows off size).getD (k / rowChunks) []).getD (k % rowChunks) 0 =
      f.chunk (off / chunkBytes + k) % 256 ^ min chunkBytes (size - chunkBytes * k) := by
  have hC : chunkBytes = 1024 := rfl
  have hR : rowChunks = 64 := rfl
  have zero : size ≤ chunkBytes * k →
      (0 : Nat) = f.chunk (off / chunkBytes + k) % 256 ^ min chunkBytes (size - chunkBytes * k) := by
    intro h
    rw [Nat.sub_eq_zero_of_le h, Nat.min_zero, Nat.pow_zero, Nat.mod_one]
  unfold File.sliceRows
  simp only [getD_map_range]
  split
  · rw [getD_map_range]
    split
    · rw [Nat.div_add_mod]
    · exact zero (by rw [hC, hR] at *; omega)
  · exact zero (by rw [hC, hR] at *; omega)

variable {s : Section} {f : File} {g : Segment}

/-- **A chunk of a section that is a segment is the chunk of the file at the same place**, cut to the bytes of
the segment that are in it. -/
theorem Section.IsSegment.chunk_eq (h : s.IsSegment f g) (k : Nat) :
    s.chunk k = f.chunk (g.offset / chunkBytes + k) % 256 ^ min chunkBytes (s.size - chunkBytes * k) := by
  obtain ⟨-, -, -, hsize, -, hrows⟩ := h
  rw [Section.chunk, hrows, hsize, File.sliceRows_chunk]

/-- A number of `n` bytes, as `Section.WF` writes the bound and as the readings write it. -/
private theorem two_pow_bytes (n : Nat) : 2 ^ (8 * n) = 256 ^ n :=
  Nat.pow_mul 2 8 n

/-- **Every chunk of a section that is a segment is a number of `chunkBytes` bytes.** -/
theorem Section.IsSegment.chunk_lt (h : s.IsSegment f g) (k : Nat) : s.chunk k < 2 ^ (8 * chunkBytes) := by
  rw [h.chunk_eq, two_pow_bytes]
  exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    (Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _))

/-- The low `m` bytes of the low `k ≥ m` bytes of a number. -/
private theorem mod_mod_pow (a : Nat) {m k : Nat} (h : m ≤ k) : a % 256 ^ k % 256 ^ m = a % 256 ^ m :=
  Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ h)

/-- The digits of a number from the place `d` on, `e` of them, are those of the number below the place `d * e`.
(`Nat.mod_mul_right_div_self` says as much with `Classical.choice`; this proof has no need of it.) -/
private theorem div_mod_low (x e : Nat) {d : Nat} (hd : 0 < d) : x / d % e = x % (d * e) / d % e := by
  have h := Nat.div_add_mod x (d * e)
  rw [Nat.mul_assoc] at h
  calc x / d % e = (d * (e * (x / (d * e))) + x % (d * e)) / d % e := by rw [h]
    _ = x % (d * e) / d % e := by rw [Nat.mul_add_div hd, Nat.mul_add_mod]

/-- **A reading of two chunks side by side**, `n` bytes from the byte `r` on: the bytes `r` to `r + n - 1` of
their low `r + n` bytes. -/
private theorem window (a b C r n : Nat) :
    ((a + (b <<< (8 * C))) >>> (8 * r)) % 256 ^ n = (a + b * 256 ^ C) % 256 ^ (r + n) / 256 ^ r % 256 ^ n := by
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, two_pow_bytes, two_pow_bytes, Nat.pow_add,
    ← div_mod_low _ _ (Nat.pow_pos (by decide))]

/-- The low `m` bytes of two chunks side by side, for `m` bytes inside the first: those of the first. -/
private theorem low_first (a b : Nat) {C m : Nat} (h : m ≤ C) : (a + b * 256 ^ C) % 256 ^ m = a % 256 ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_right_comm, Nat.add_mul_mod_self_right]

/-- The low `C + t` bytes of two chunks side by side, the first a number of `C` bytes: the first, and the low `t`
bytes of the second. -/
private theorem low_both (a b t : Nat) {C : Nat} (ha : a < 256 ^ C) :
    (a + b * 256 ^ C) % 256 ^ (C + t) = a + b % 256 ^ t * 256 ^ C := by
  have hlt : a + b % 256 ^ t * 256 ^ C < 256 ^ t * 256 ^ C :=
    calc a + b % 256 ^ t * 256 ^ C
        < 256 ^ C + b % 256 ^ t * 256 ^ C := Nat.add_lt_add_right ha _
      _ = (b % 256 ^ t + 1) * 256 ^ C := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ ≤ 256 ^ t * 256 ^ C := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide))))
  have ha' : a < 256 ^ t * 256 ^ C := Nat.lt_of_lt_of_le ha (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  rw [Nat.pow_add, Nat.mul_comm (256 ^ C), Nat.add_mod, Nat.mul_mod_mul_right, Nat.mod_eq_of_lt ha',
    Nat.mod_eq_of_lt hlt]

/-- **A reading of a section that is a segment is the same reading of the file**: for `n ≤ chunkBytes` bytes
from the offset `o` on that are inside the section, `s.num o n` is the `n` bytes of the file from the offset
`g.offset + o` on. The side condition `hc`: the reading stays inside one chunk, or the chunk of the file where it
starts is a number of `chunkBytes` bytes. -/
theorem Section.IsSegment.num_eq (h : s.IsSegment f g) {o n : Nat} (hn : n ≤ chunkBytes) (hon : o + n ≤ s.size)
    (hc : o % chunkBytes + n ≤ chunkBytes ∨ f.chunk ((g.offset + o) / chunkBytes) < 2 ^ (8 * chunkBytes)) :
    s.num o n = f.num (g.offset + o) n := by
  have hC : chunkBytes = 1024 := rfl
  have hoff : g.offset % chunkBytes = 0 := h.2.2.2.2.1
  have e1 : (g.offset + o) / chunkBytes = g.offset / chunkBytes + o / chunkBytes := by rw [hC] at hoff ⊢; omega
  have e2 : (g.offset + o) % chunkBytes = o % chunkBytes := by rw [hC] at hoff ⊢; omega
  rw [e1, two_pow_bytes] at hc
  simp only [Section.num, File.num, e1, e2]
  rw [window, window, h.chunk_eq, h.chunk_eq, Nat.add_assoc (g.offset / chunkBytes)]
  by_cases hin : o % chunkBytes + n ≤ chunkBytes
  · -- inside one chunk: the bytes of that chunk that are the segment's
    rw [low_first _ _ hin, low_first _ _ hin, mod_mod_pow _ (by rw [hC] at hin ⊢; omega)]
  · -- into the next chunk: the first chunk is whole, and the bytes of the second that are the segment's
    have ha := hc.resolve_left hin
    have hm : min chunkBytes (s.size - chunkBytes * (o / chunkBytes)) = chunkBytes := by
      rw [hC] at hin ⊢; omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hin)
    rw [hm, Nat.mod_eq_of_lt ha, ht, low_both _ _ _ ha, low_both _ _ _ ha,
      mod_mod_pow _ (by rw [hC] at hn hin ht ⊢; omega)]

/-- **A byte of a section that is a segment is the byte of the file**: the byte at the offset `o` of the section
is the byte at the offset `g.offset + o` of the file. -/
theorem Section.IsSegment.byte_eq (h : s.IsSegment f g) {o : Nat} (ho : o < s.size) :
    s.num o 1 = f.num (g.offset + o) 1 :=
  h.num_eq (by decide) ho (Or.inl (Nat.mod_lt _ (by decide)))

/-- **What a section that is a segment gives, byte by byte.** A loader puts the `g.filesz` bytes of the file at
the offset `g.offset` at the address `g.vaddr`, and nothing after them when `g.memsz = g.filesz`. For a section
that is the segment, those are the `s.size` bytes of the section at the address `s.addr`: the byte at
`s.addr + o` is `s.num o 1`. -/
theorem Section.IsSegment.bytewise (h : s.IsSegment f g) :
    g.type = 1 ∧ g.memsz = g.filesz ∧ s.addr = g.vaddr ∧ s.size = g.filesz ∧
      ∀ o, o < s.size → s.num o 1 = f.num (g.offset + o) 1 :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ ho => h.byte_eq ho⟩

end Leap.Bytes
