module

public import Doppio.Headline.File

/-!
# A section of a binary: a view of its file

A `Section` names a stretch of a file and the address where the loader puts it. It holds no byte of its own: a byte
of the section is the byte of the file at the section's offset (`Section.byte`). The program headers of the file say
which sections a loader maps (`Doppio/Headline/File.lean`).

The proofs lay a program over a section by evaluation in Lean's kernel, which reads the bytes many at a time:
`Section.window` is a stretch of the section as one number. `Section.window_byte` says that it holds the same bytes,
for a file whose numbers are numbers of 1024 bytes (`File.WF`, a test on the data).
-/

@[expose] public section

namespace Doppio.Bytes

/-- The number of bytes in one number of a file. -/
def chunkBytes : Nat := 1024

/-- **A section**: a stretch of a file, and the address of its first byte in the running program. -/
structure Section where
  /-- The file. -/
  file : File
  /-- Where the section starts in the file. -/
  offset : Nat
  /-- The address of its first byte in the running program. -/
  addr : Nat
  /-- Its size in bytes. -/
  size : Nat

/-- **The bytes of a segment as a section**: the view of the file that its program header describes. -/
def _root_.Doppio.Segment.section (g : Segment) (f : File) : Section := ⟨f, g.offset, g.addr, g.filesz⟩

/-- **The byte at the offset `o` of the section.** -/
def Section.byte (s : Section) (o : Nat) : Nat := s.file.byte (s.offset + o)

/-- **The `n` bytes of the section from the offset `o` on.** -/
def Section.bytes (s : Section) (o n : Nat) : List Nat := s.file.bytes (s.offset + o) n

/-- The address of the offset `o` of the section, as a 64-bit number. -/
def Section.at (s : Section) (o : Nat) : Int64 := Int64.ofNat (s.addr + o)

/-! ## A stretch of the file as one number -/

/-- The low `n` bytes of the number `v`, the lowest first. -/
def leBytes : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => v % 256 :: leBytes n (v / 256)

/-- The numbers `q .. q + k - 1` of the file side by side, the first the lowest. -/
def fileChunks (f : File) : Nat → Nat → Nat
  | _, 0 => 0
  | q, k + 1 => Nat.add (f.chunk q) (Nat.shiftLeft (fileChunks f (q + 1) k) 8192)

/-- **The `n` bytes of the section from the offset `o` on, as one number**, the first byte the lowest. -/
def Section.window (s : Section) (o n : Nat) : Nat :=
  let i := s.offset + o
  Nat.mod (Nat.shiftRight (fileChunks s.file (i / 1024) ((i % 1024 + n + 1023) / 1024)) (8 * (i % 1024)))
    (Nat.pow 2 (8 * n))

/-- **Every number of the file is a number of 1024 bytes.** -/
def _root_.Doppio.File.WF (f : File) : Prop := ∀ q, f.chunk q < 2 ^ (8 * chunkBytes)

/-- The test on the data: every number of every row. -/
def fileOk (f : File) : Bool := f.rows.all fun row => row.all fun c => Nat.beq (Nat.shiftRight c 8192) 0

theorem _root_.Doppio.File.wf_of_ok {f : File} (h : fileOk f = true) : f.WF := by
  intro q
  unfold File.chunk
  simp only [List.getD_eq_getElem?_getD]
  cases hr : f.rows[q / 64]? with
  | none => exact Nat.two_pow_pos _
  | some row =>
    have hrow := List.all_eq_true.mp h row (List.mem_of_getElem? hr)
    simp only [Option.getD_some]
    cases hc : row[q % 64]? with
    | none => exact Nat.two_pow_pos _
    | some c =>
      have h0 : c >>> (8 * chunkBytes) = 0 :=
        Nat.eq_of_beq_eq_true (List.all_eq_true.mp hrow c (List.mem_of_getElem? hc))
      rw [Nat.shiftRight_eq_div_pow] at h0
      exact Nat.lt_of_div_eq_zero (Nat.two_pow_pos _) h0

/-- Past the first of two numbers side by side, a byte is a byte of the second. -/
theorem cross_byte (c0 c1 C k : Nat) (h0 : c0 < 2 ^ (8 * C)) (hk : C ≤ k) :
    (c0 + c1 <<< (8 * C)) / 256 ^ k % 256 = c1 / 256 ^ (k - C) % 256 := by
  have h256 (k : Nat) : (256 : Nat) ^ k = 2 ^ (8 * k) := by rw [Nat.pow_mul]
  have e : 8 * k = 8 * C + 8 * (k - C) := by omega
  rw [h256, h256, Nat.shiftLeft_eq, e, Nat.pow_add, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h0, Nat.zero_add]

/-- Inside the first of two numbers side by side, a byte is a byte of the first. -/
theorem low_byte (c1 c2 C r : Nat) (hr : r < C) :
    (c1 + c2 <<< (8 * C)) / 256 ^ r % 256 = c1 / 256 ^ r % 256 := by
  have h256 (k : Nat) : (256 : Nat) ^ k = 2 ^ (8 * k) := by rw [Nat.pow_mul]
  have e : 8 * C = 8 * (C - r) - 8 + 8 + 8 * r := by omega
  have e2 : c2 * 2 ^ (8 * C) = (c2 * 2 ^ (8 * (C - r) - 8) * 2 ^ 8) * 2 ^ (8 * r) := by
    rw [e, Nat.pow_add, Nat.pow_add, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
  rw [h256, Nat.shiftLeft_eq, e2, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
  exact Nat.add_mul_mod_self_right _ _ _

/-- The byte `j` of the numbers `q ..` side by side is the byte of the file at that place. -/
theorem fileChunks_byte {f : File} (hw : f.WF) : ∀ (k q j : Nat), j < chunkBytes * k → chunkBytes * q + j < f.size →
    fileChunks f q k / 256 ^ j % 256 = f.byte (chunkBytes * q + j)
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | k + 1, q, j, h, hs => by
    have hC : chunkBytes = 1024 := rfl
    have hu : fileChunks f q (k + 1) = f.chunk q + fileChunks f (q + 1) k <<< (8 * chunkBytes) := rfl
    rw [hu]
    by_cases hj : j < chunkBytes
    · rw [low_byte _ _ _ _ hj]
      have e1 : (chunkBytes * q + j) / 1024 = q := by rw [hC] at hj ⊢; omega
      have e2 : (chunkBytes * q + j) % 1024 = j := by rw [hC] at hj ⊢; omega
      unfold File.byte
      rw [ite_eq_left hs, e1, e2]
    · have e : chunkBytes * (q + 1) + (j - chunkBytes) = chunkBytes * q + j := by rw [hC] at hj ⊢; omega
      rw [cross_byte _ _ _ _ (hw q) (by omega), fileChunks_byte hw k (q + 1) (j - chunkBytes)
        (by rw [hC] at h hj ⊢; omega) (by rw [e]; exact hs), e]

/-- **The byte `j` of a window is the byte of the section at that place**, for a window inside the file. -/
theorem Section.window_byte {s : Section} (hw : s.file.WF) {o n j : Nat} (hj : j < n)
    (hs : s.offset + o + n ≤ s.file.size) : s.window o n / 256 ^ j % 256 = s.byte (o + j) := by
  have h256 (k : Nat) : (256 : Nat) ^ k = 2 ^ (8 * k) := by rw [Nat.pow_mul]
  have hd : (256 : Nat) ∣ 256 ^ (n - j) := ⟨256 ^ (n - j - 1), by rw [← Nat.pow_succ']; congr 1; omega⟩
  have hu : s.window o n = fileChunks s.file ((s.offset + o) / 1024) (((s.offset + o) % 1024 + n + 1023) / 1024) /
      256 ^ ((s.offset + o) % 1024) % 256 ^ n := by
    show (_ >>> (8 * ((s.offset + o) % 1024))) % 2 ^ (8 * n) = _
    rw [Nat.shiftRight_eq_div_pow, h256, h256]
  have e : chunkBytes * ((s.offset + o) / 1024) + ((s.offset + o) % 1024 + j) = s.offset + (o + j) := by
    show 1024 * ((s.offset + o) / 1024) + ((s.offset + o) % 1024 + j) = _
    omega
  rw [hu, show (256 : Nat) ^ n = 256 ^ j * 256 ^ (n - j) by rw [← Nat.pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd, Nat.div_div_eq_div_mul, ← Nat.pow_add,
    fileChunks_byte hw _ _ _ (by show _ < 1024 * _; omega) (by rw [e]; omega), e]
  rfl

theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytes, ih]

theorem leBytes_getElem? : ∀ (n v j : Nat), j < n → (leBytes n v)[j]? = some (v / 256 ^ j % 256)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, v, 0, _ => by simp [leBytes]
  | n + 1, v, j + 1, h => by
    rw [leBytes, List.getElem?_cons_succ, leBytes_getElem? n (v / 256) j (by omega),
      Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

/-- The low bytes of a number are the bytes of the section when the number's bytes are. -/
theorem leBytes_eq_bytes {s : Section} {o n v : Nat} (h : ∀ j, j < n → v / 256 ^ j % 256 = s.byte (o + j)) :
    leBytes n v = s.bytes o n := by
  apply List.ext_getElem?
  intro j
  unfold Section.bytes File.bytes
  by_cases hj : j < n
  · rw [leBytes_getElem? n v j hj, h j hj, List.getElem?_map, List.getElem?_range hj, Option.map_some, Section.byte,
      Nat.add_assoc]
  · rw [List.getElem?_eq_none (by rw [leBytes_length]; omega),
      List.getElem?_eq_none (by rw [List.length_map, List.length_range]; omega)]

end Doppio.Bytes
