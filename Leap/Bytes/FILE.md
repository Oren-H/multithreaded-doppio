# The data files are the binary

The theorems of `Leap/Bytes/Theorems.lean` are about two data files, `Binary/Text.lean` and `Binary/Rodata.lean`:
the bytes, the address and the size of the sections `.hand.text` and `.hand.rodata` of `checker/bin/leap`. A Python
script writes those files from the binary, and until now a reader had to trust that script, or run it again and
compare. The theorems here put Lean's kernel in its place: the bytes Lean holds are the file, and each of the two
sections is a loaded segment of that file by the file's own headers.

| Theorem (`Leap/Bytes/Binary/FileTheorems.lean`) | What it says |
|---|---|
| `Leap.Bytes.Binary.file_sha256` | `file.sha256 = 0x287a0f1d4ebb4363391d1501699422317b9c301a72bf23f06031b6fb4b1b4aa5 ∧ file.size = 2984536`: the bytes of `file` (the two section data files and every other byte of the file, `Binary/File.lean`) have the SHA-256 that `sha256sum` gives `checker/bin/leap`, and there are as many as the file has. |
| `Leap.Bytes.Binary.file_elf` | Read from those bytes, the file is a 64-bit little-endian ELF executable for x86-64 with its first instruction at `0x401000` and five program headers of 56 bytes at the offset 64. |
| `Leap.Bytes.Binary.file_segments` | `file.segments = [..]`: the five program headers, field by field: the four loaded segments that `readelf -l` shows, and the stack's. |
| `Leap.Bytes.Binary.text_is_segment` | `text.IsSegment file (file.segment 2) ∧ (file.segment 2).flags = 5`: the segment is a loaded one with as many bytes in memory as in the file; `Binary.text.addr` is its address `0x20000000`, `Binary.text.size` its size 128,156; the rows of `Binary.text` are the bytes of the file from its offset `0x3000` on; it is loaded to read and execute. |
| `Leap.Bytes.Binary.rodata_is_segment` | The same of `Binary.rodata` and the segment 3: `0x30000000`, 2,688,800 bytes, from the offset `0x23000`, loaded to read. |

**How it is proved.** By evaluation in Lean's kernel (`decide +kernel`). For the SHA-256 the kernel runs the
function of `Leap/Bytes/Sha256.lean` over all 2,984,536 bytes: 46,624 blocks of 64 bytes in 183 theorems of at
most 16 chunks each (`Binary/FileSha/`, 23 files; each theorem states the hash value before and after its chunks), put
together in `Binary/FileSha.lean`, and the last 600 bytes with the padding in `file_sha256` itself. No
`native_decide`; `file_sha256` depends on `propext` and `Quot.sound`, the others on `propext`.

## Checking

    bash checker/file.sh

1. writes `Binary/File.lean`, `Binary/FileSha.lean`, `Binary/FileSha/` and `Binary/FileTheorems.lean` again from
   `checker/bin/leap` and compares;
2. compares the number in `file_sha256` with what `sha256sum checker/bin/leap` prints;
3. looks for a hole, native evaluation or an axiom in the Lean files;
4. `lake build Leap.Bytes.Binary.FileTheorems`: Lean's kernel checks every theorem;
5. prints the axioms of the theorems and of the test vectors of SHA-256.

On the machine this was written on (192 threads) step 4 takes 32 s after `lake build Leap.Bytes`, 7 min 46 s of
processor time in all; a file of `Binary/FileSha/` takes 15 s and 0.7 GB, `FileTheorems.lean` 6 s and 1.6 GB.
`bash checker/file.sh --quick` runs steps 1 to 3 only.

## Files

| Path | What | Trusted |
|---|---|---|
| `Sha256.lean` | SHA-256 as a function on numbers that the kernel computes, and five test vectors checked by the kernel (the empty message, `abc`, the standard message of two blocks, 1024 and 3000 times `a`) | yes: that it is SHA-256. About 110 lines of definitions |
| `File.lean` | `File` (a file as data: its size, its sections as `Section`s with their offsets, every other byte), `File.chunk` and `File.num` (how its bytes are read), the ELF-64 header fields and `File.segments` (the program headers), `File.sliceRows` and `Section.IsSegment` (a section is a loaded segment of the file) | yes: about 40 lines, to be read against the ELF-64 format (a header of 64 bytes, program headers of 56) |
| `Binary/File.lean` | `Binary.file`: the 2,984,536 bytes of `checker/bin/leap`: the two sections by name, and the 167,580 other bytes in five pieces | no: `file_sha256` |
| `Binary/FileSha/`, `Binary/FileSha.lean` | the hash value after every 16 chunks, and the runs put together | no: Lean checks them |
| `Binary/FileTheorems.lean` | the theorems of the table above | |

Under `checker/`: `maker/file_lean.py` (writes the four `Binary/File*` items; not trusted: every number it writes
is checked by the kernel against the others) and `file.sh` (the checks above).

## What is trusted, and what no longer is

That the data files hold the bytes the loader puts at the sections' addresses now rests on four things:

- **`sha256sum`**: the file you run has the SHA-256 `287a0f1d…4aa5`, the number of `file_sha256` (step 2 of
  `checker/file.sh` compares the two, and `checker/bin/SHA256SUMS` names the same).
- **SHA-256**: `Leap/Bytes/Sha256.lean` computes it (the test vectors say so of five messages), and no two
  different files with the same SHA-256 are at hand.
- **The reading of the file**: `File.chunk`, `File.num` and the header fields of `Leap/Bytes/File.lean`, with
  `File.sliceRows` and `Section.IsSegment`.
- **The loader**: it puts the `p_filesz` bytes at `p_offset` of the file at the address `p_vaddr`, readable and,
  for the code, executable, as each program header says. No theorem is about the loader.

No longer trusted: `checker/maker/bytes_lean.py` for what `Text.lean` and `Rodata.lean` hold (a wrong byte, a
wrong address or a wrong size in either makes `file_sha256`, `text_is_segment` or `rodata_is_segment` false),
`checker/maker/elf64.py`, and `checker/maker/file_lean.py`. `Binary/Symbols.lean` is as before: not trusted,
because `Holds` checks every address it gives.

## What is not said

- **The loader**, as above; and that the pages of the two segments keep these bytes while the program runs (the
  code's segment is not writable by its flags, 5; the tables' by its flags, 4).
- **The section headers and the symbol table** of the file are bytes of `file` like any other; no theorem reads
  them. The theorems are about the program headers, which are what a loader reads.
- **A general lemma** from `Section.IsSegment` to "`s.num o n = f.num (g.offset + o) n` for every `o + n ≤ s.size`"
  is not proved; `IsSegment` states the equality of the rows themselves.

## The same for another binary

`file_lean.py` takes the binary, its sha256 and the names of the section data. For `checker/bin/leap-asm`, with
its four sections as `Section`s named `startText`, `startRodata`, `text` and `rodata` in modules `StartText`,
`StartRodata`, `Text` and `Rodata` of a folder `Leap/Bytes/Asm` (the names are the caller's):

    python3 -I -B checker/maker/file_lean.py --binary checker/bin/leap-asm \
      --sha256 f00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df \
      --out Leap/Bytes/Asm --module Leap.Bytes.Asm --namespace Leap.Bytes.Asm \
      --section .text=startText@StartText --section .rodata=startRodata@StartRodata \
      --section .hand.text=text@Text --section .hand.rodata=rodata@Rodata

It was run so on `leap-asm` into a scratch folder (the script accepts the file: four sections at offsets that are
multiples of 1024, 183 theorems); the result was not built, since the section data of `leap-asm` is not in this
branch.

## To merge

`Leap/Bytes.lean` does not import these modules (no existing file was changed). To have `lake build Leap.Bytes`
check them, add `public import Leap.Bytes.Binary.FileTheorems` there; `checker/bytes.sh` could then call
`checker/file.sh`.
