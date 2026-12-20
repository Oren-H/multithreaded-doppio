module

/-!
# A section of the binary of record as Lean data

`Leap/Bytes/Binary/` holds the bytes of the two sections of `checker/bin/leap` that the theorems are about, as
values of `Section`. `checker/maker/bytes_lean.py` writes those files from the binary; this file says how the bytes
are read back.
-/

@[expose] public section

namespace Leap.Bytes

/-- The number of bytes in one chunk of a section. -/
def chunkBytes : Nat := 1024

/-- The number of chunks in one row of a section. -/
def rowChunks : Nat := 64

/-- **A section of a binary**: where it comes from, where the loader puts it, and its bytes. -/
structure Section where
  /-- The sha256 of the file the section was read from. -/
  sha256 : String
  /-- The section's name in that file. -/
  name : String
  /-- The address of its first byte in the running program. -/
  addr : Nat
  /-- Its size in bytes. -/
  size : Nat
  /-- Its bytes, `chunkBytes` to a chunk, each chunk one number (byte `k` of a chunk `c` is `c / 256 ^ k % 256`),
  `rowChunks` chunks to a row. -/
  rows : List (List Nat)

/-- The chunk `q` of the section; 0 past the last. -/
def Section.chunk (s : Section) (q : Nat) : Nat :=
  (s.rows.getD (q / rowChunks) []).getD (q % rowChunks) 0

/-- The low `n` bytes of the number `v`, the lowest first. -/
def leBytes : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => v % 256 :: leBytes n (v / 256)

/-- **The `n` bytes of the section from the offset `o` on, as one number** (the first byte the lowest), for
`n ≤ chunkBytes`: the chunk that holds the offset `o` and the chunk after it are put together, the bytes below `o`
are shifted out, and the low `n` bytes are kept. A byte past the last chunk reads as 0. -/
def Section.num (s : Section) (o n : Nat) : Nat :=
  let q := o / chunkBytes
  let two := s.chunk q + (s.chunk (q + 1) <<< (8 * chunkBytes))
  (two >>> (8 * (o % chunkBytes))) % 256 ^ n

/-- **The `n` bytes of the section from the offset `o` on**, for `n ≤ chunkBytes`. -/
def Section.bytes (s : Section) (o n : Nat) : List Nat :=
  leBytes n (s.num o n)

/-- The address of the offset `o` of the section, as a 64-bit number. -/
def Section.at (s : Section) (o : Nat) : Int64 := Int64.ofNat (s.addr + o)

end Leap.Bytes
