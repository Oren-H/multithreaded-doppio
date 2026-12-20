module

public import Leap.Bytes.Section
public import Leap.Bytes.Sha256

/-!
# A binary file as Lean data, and what its headers say of its sections

`Leap/Bytes/Binary/Text.lean` and `Rodata.lean` hold the bytes of two sections of the binary of record, and the
theorems of `Leap/Bytes/Theorems.lean` are about those bytes. This file says how the WHOLE file is held, so that
two more things can be theorems (`Leap/Bytes/Binary/FileTheorems.lean`): the bytes Lean holds have the SHA-256 of
the file, and each of the two sections is a loaded segment of that file, by the file's own headers.
`Leap/Bytes/LeapAsm/FileTheorems.lean` states the same of `checker/bin/leap-asm` and its four sections, and
`Leap/Bytes/FileSegment.lean` proves what `Section.IsSegment` gives byte by byte: a byte of the section is the
byte of the file at the segment's offset.

* `File`: the size of a file, its sections whose bytes are kept as `Section`s (each with its offset in the file),
  and every other byte of the file. `File.chunk` puts the two together: the 1024 bytes of the file from the
  offset `1024 * q` on, as one number.
* `File.sha256`: the SHA-256 of the file's bytes (`Leap/Bytes/Sha256.lean`).
* The headers, as a 64-bit ELF file has them: `File.isElf64`, `File.entry`, `File.segments` (the program
  headers, which say what a loader puts where).
* `Section.IsSegment`: a section is a loaded segment of the file: the segment's address and size, and the bytes
  of the file at the segment's offset.

**What is trusted here**: `File.chunk` and `File.num` (how the bytes of the file are read from the data), the
reading of the headers (`File.segment` and the definitions before it, to be read against the ELF-64 object file
format: the header of 64 bytes and the program header of 56 bytes), and `File.sliceRows` with `Section.IsSegment`
(what it means that a section's bytes are the file's). About 40 lines.
-/

@[expose] public section

namespace Leap.Bytes

/-- **A file as data.** -/
structure File where
  /-- Its size in bytes. -/
  size : Nat
  /-- The sections whose bytes are kept as `Section`s, each with its offset in the file (a multiple of
  `chunkBytes`). -/
  sections : List (Nat × Section)
  /-- Every other byte of the file, in pieces: the number of a piece's first chunk and its chunks, `chunkBytes`
  bytes to a chunk as in a `Section`. A byte of one of the `sections` is 0 here. -/
  rest : List (Nat × List Nat)

/-- The chunk `q` of the pieces; 0 where no piece has it. -/
def restChunk : List (Nat × List Nat) → Nat → Nat
  | [], _ => 0
  | (start, cs) :: ps, q => if start ≤ q ∧ q < start + cs.length then cs.getD (q - start) 0 else restChunk ps q

/-- What the sections hold of the chunk `q` of the file: the chunk `q - off / chunkBytes` of a section at the
offset `off` (0 past the section's last chunk). -/
def sectionChunks : List (Nat × Section) → Nat → Nat
  | [], _ => 0
  | (off, s) :: ss, q =>
    (if off / chunkBytes ≤ q then s.chunk (q - off / chunkBytes) else 0) + sectionChunks ss q

/-- **The chunk `q` of the file**: its `chunkBytes` bytes from the offset `chunkBytes * q` on, as one number (the
first byte the lowest). Each byte is a byte of a section or of the rest, and the other is 0 there, so the sum
puts them side by side. -/
def File.chunk (f : File) (q : Nat) : Nat := restChunk f.rest q + sectionChunks f.sections q

/-- **The `n` bytes of the file from the offset `o` on, as one number** (the first byte the lowest), for
`n ≤ chunkBytes`; a byte past the end reads as 0. As `Section.num`. -/
def File.num (f : File) (o n : Nat) : Nat :=
  let q := o / chunkBytes
  ((f.chunk q + (f.chunk (q + 1) <<< (8 * chunkBytes))) >>> (8 * (o % chunkBytes))) % 256 ^ n

/-- **The SHA-256 of the file's bytes**, as one number of 256 bits. -/
def File.sha256 (f : File) : Nat := Sha256.sha256 f.chunk f.size

/-! ## The headers of an ELF-64 file -/

/-- The file starts as a 64-bit little-endian ELF file: the bytes `7f 45 4c 46`, the class 2, the data encoding
1. -/
def File.isElf64 (f : File) : Bool := f.num 0 4 == 0x464c457f && f.num 4 1 == 2 && f.num 5 1 == 1

/-- `e_type` (2: an executable file, not relocated when it is loaded). -/
def File.etype (f : File) : Nat := f.num 16 2

/-- `e_machine` (62: x86-64). -/
def File.machine (f : File) : Nat := f.num 18 2

/-- `e_entry`: the address of the first instruction a process of the file executes. -/
def File.entry (f : File) : Nat := f.num 24 8

/-- `e_phoff`, `e_phentsize`, `e_phnum`: where the program headers are, the size of one, their number. -/
def File.phoff (f : File) : Nat := f.num 32 8
def File.phentsize (f : File) : Nat := f.num 54 2
def File.phnum (f : File) : Nat := f.num 56 2

/-- **A program header**: `p_type` (1: a loaded segment), `p_flags` (4: read, 2: write, 1: execute), `p_offset`
(where its bytes are in the file), `p_vaddr` (the address the loader puts them at), `p_paddr`, `p_filesz` (how
many bytes of the file), `p_memsz` (how many bytes of memory), `p_align`. -/
structure Segment where
  type : Nat
  flags : Nat
  offset : Nat
  vaddr : Nat
  paddr : Nat
  filesz : Nat
  memsz : Nat
  align : Nat
  deriving DecidableEq, Repr

/-- The program header `i` of the file. -/
def File.segment (f : File) (i : Nat) : Segment :=
  let b := f.phoff + i * f.phentsize
  ⟨f.num b 4, f.num (b + 4) 4, f.num (b + 8) 8, f.num (b + 16) 8, f.num (b + 24) 8, f.num (b + 32) 8,
    f.num (b + 40) 8, f.num (b + 48) 8⟩

/-- **The program headers of the file.** -/
def File.segments (f : File) : List Segment := (List.range f.phnum).map f.segment

/-! ## A section is a segment of the file -/

/-- **The `size` bytes of the file from the offset `off` on (a multiple of `chunkBytes`), as the rows of a
`Section`**: `chunkBytes` bytes to a chunk, the last chunk the bytes that are left, `rowChunks` chunks to a row. -/
def File.sliceRows (f : File) (off size : Nat) : List (List Nat) :=
  let chunks := (size + chunkBytes - 1) / chunkBytes
  (List.range ((chunks + rowChunks - 1) / rowChunks)).map fun i =>
    (List.range (min rowChunks (chunks - rowChunks * i))).map fun j =>
      f.chunk (off / chunkBytes + (rowChunks * i + j)) % 256 ^ min chunkBytes (size - chunkBytes * (rowChunks * i + j))

/-- **The section `s` is the loaded segment `g` of the file `f`**: `g` is a loaded segment that takes as many
bytes in memory as in the file; the section's address and size are the segment's; and the section's bytes are the
bytes of the file from the segment's offset on. -/
def Section.IsSegment (s : Section) (f : File) (g : Segment) : Prop :=
  g.type = 1 ∧ g.memsz = g.filesz ∧ s.addr = g.vaddr ∧ s.size = g.filesz ∧ g.offset % chunkBytes = 0 ∧
    s.rows = f.sliceRows g.offset g.filesz

instance (s : Section) (f : File) (g : Segment) : Decidable (s.IsSegment f g) := by
  unfold Section.IsSegment
  infer_instance

end Leap.Bytes
