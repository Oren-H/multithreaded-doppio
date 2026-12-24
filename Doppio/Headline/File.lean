module

public import Doppio.Bytes.Sha256

/-!
# The binary: a file, its bytes, and what its own headers say of it

DEFINITIONS ONLY. The theorem about the checker (`Doppio/Headline.lean`) names the program by ONE value of the type
`File`: all bytes of the executable file, in the order in which they lie on the disk. Everything else that the
theorem needs of the program is read from these bytes by the definitions below, as an operating system reads them:

* `File.sha256`: the SHA-256 of the file. It is how a reader recognises the file: the same number as `sha256sum`
  prints for it.
* `File.entry`: the address of the first instruction.
* `File.loaded`: the parts of the file (`Segment`) that the loader copies into the memory of a new process, each with
  its place in the file, its address in memory and its size.
* `File.image`: the addresses that these parts take.

The format is ELF-64, for a program whose addresses are fixed (`e_type` = 2): a file header of 64 bytes, and one
program header of 56 bytes for each segment. All numbers are little-endian.
-/

@[expose] public section

namespace Doppio

/-- **A file as Lean data**: its number of bytes, and its bytes, 1024 to a number (the first byte is the lowest: byte
`k` of a number `c` is `c / 256 ^ k % 256`) and 64 numbers to a row. -/
structure File where
  size : Nat
  rows : List (List Nat)

namespace File

variable (f : File)

/-- The number that holds the 1024 bytes from the offset `1024 * q` on. -/
def chunk (q : Nat) : Nat := (f.rows.getD (q / 64) []).getD (q % 64) 0

/-- **The byte at the offset `o` of the file**; 0 past its end. -/
def byte (o : Nat) : Nat := if o < f.size then f.chunk (o / 1024) / 256 ^ (o % 1024) % 256 else 0

/-- The `n` bytes from the offset `o` on. -/
def bytes (o n : Nat) : List Nat := (List.range n).map fun i => f.byte (o + i)

/-- The number that the `n` bytes from the offset `o` on hold, the first byte the lowest. -/
def num (o n : Nat) : Nat := (f.bytes o n).foldr (fun b v => b + 256 * v) 0

/-- **The SHA-256 of the file.** -/
def sha256 : Nat := Bytes.Sha256.sha256 f.chunk f.size

end File

/-- **A segment of the file**, as its program header describes it. -/
structure Segment where
  /-- What it is (`p_type`): 1 for a part that the loader puts into memory. -/
  type : Nat
  /-- What the process may do there (`p_flags`): 1 execute, 2 write, 4 read, added. -/
  flags : Nat
  /-- Where its bytes begin in the file (`p_offset`). -/
  offset : Nat
  /-- The address of its first byte in memory (`p_vaddr`). -/
  addr : Nat
  /-- How many bytes it takes from the file (`p_filesz`). -/
  filesz : Nat
  /-- How many bytes it takes in memory (`p_memsz`); those after the first `filesz` are zero. -/
  memsz : Nat
  deriving DecidableEq, Repr

namespace File

variable (f : File)

/-- **The address of the first instruction** (`e_entry`). -/
def entry : Nat := f.num 24 8

/-- **The segments of the file**: the program header table begins at the offset `e_phoff` and has `e_phnum` entries of
`e_phentsize` bytes. -/
def segments : List Segment :=
  (List.range (f.num 56 2)).map fun i =>
    let h := f.num 32 8 + i * f.num 54 2
    ⟨f.num h 4, f.num (h + 4) 4, f.num (h + 8) 8, f.num (h + 16) 8, f.num (h + 32) 8, f.num (h + 40) 8⟩

/-- **The segments that the loader puts into memory.** -/
def loaded : List Segment := f.segments.filter fun g => g.type == 1

/-- **The segments that the process may execute and may not write** (of the flags, 1 is set and 2 is not). -/
def code : List Segment := f.loaded.filter fun g => g.flags % 4 == 1

/-- **An address of the program's own image**: the address of a byte of a loaded segment. -/
def image (x : Nat) : Prop := ∃ g ∈ f.loaded, g.addr ≤ x ∧ x < g.addr + g.memsz

end File

end Doppio
