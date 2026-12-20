# The data files are the binaries

The theorems of `Leap/Bytes/Theorems.lean` and `Leap/Bytes/LeapAsm/Theorems.lean` are about data files: the
bytes, the address and the size of the sections `.hand.text` and `.hand.rodata` of `checker/bin/leap`
(`Binary/Text.lean`, `Binary/Rodata.lean`), and of the four loaded sections of `checker/bin/leap-asm`
(`LeapAsm/StartText.lean`, `StartRodata.lean`, `Text.lean`, `Rodata.lean`). A Python script writes those files
from the binaries, and a reader had to trust that script, or run it again and compare. The theorems here put
Lean's kernel in its place: for each binary, the bytes Lean holds are the file, and each section is a loaded
segment of that file by the file's own headers.

## `checker/bin/leap`, the binary of record

| Theorem (`Leap/Bytes/Binary/FileTheorems.lean`) | What it says |
|---|---|
| `Leap.Bytes.Binary.file_sha256` | `file.sha256 = 0x287a0f1d4ebb4363391d1501699422317b9c301a72bf23f06031b6fb4b1b4aa5 ∧ file.size = 2984536`: the bytes of `file` (the two section data files and every other byte of the file, `Binary/File.lean`) have the SHA-256 that `sha256sum` gives `checker/bin/leap`, and there are as many as the file has. |
| `Leap.Bytes.Binary.file_elf` | Read from those bytes, the file is a 64-bit little-endian ELF executable for x86-64 with its first instruction at `0x401000` and five program headers of 56 bytes at the offset 64. |
| `Leap.Bytes.Binary.file_segments` | `file.segments = [..]`: the five program headers, field by field: the four loaded segments that `readelf -l` shows, and the stack's. |
| `Leap.Bytes.Binary.text_is_segment` | `text.IsSegment file (file.segment 2) ∧ (file.segment 2).flags = 5`: the segment is a loaded one with as many bytes in memory as in the file; `Binary.text.addr` is its address `0x20000000`, `Binary.text.size` its size 128,156; the rows of `Binary.text` are the bytes of the file from its offset `0x3000` on; it is loaded to read and execute. |
| `Leap.Bytes.Binary.rodata_is_segment` | The same of `Binary.rodata` and the segment 3: `0x30000000`, 2,688,800 bytes, from the offset `0x23000`, loaded to read. |

## `checker/bin/leap-asm`

| Theorem (`Leap/Bytes/LeapAsm/FileTheorems.lean`) | What it says |
|---|---|
| `Leap.Bytes.LeapAsm.file_sha256` | `file.sha256 = 0xf00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df ∧ file.size = 2986064`: the bytes of `file` (the four section data files and every other byte of the file, `LeapAsm/File.lean`) have the SHA-256 that `sha256sum` gives `checker/bin/leap-asm`, and there are as many as the file has. |
| `Leap.Bytes.LeapAsm.file_elf` | The file is a 64-bit little-endian ELF executable for x86-64 with its first instruction at `0x401000` and five program headers of 56 bytes at the offset 64. |
| `Leap.Bytes.LeapAsm.file_entry` | `file.entry = startText.addr`: the address where the kernel starts a process of the file is the address of the first byte of the section `.text`. `start_is_code` (`LeapAsm/Theorems.lean`) says what is there: the start code, from the offset 0 of that section. |
| `Leap.Bytes.LeapAsm.file_segments` | `file.segments = [..]`: the five program headers, field by field: four loaded segments, and the stack's. |
| `Leap.Bytes.LeapAsm.startText_is_segment` | `startText.IsSegment file (file.segment 0) ∧ (file.segment 0).flags = 5`: the section `.text` is the segment 0: 1,016 bytes from the offset `0x1000`, at `0x401000`, loaded to read and execute. |
| `Leap.Bytes.LeapAsm.startRodata_is_segment` | `.rodata` is the segment 1: 460 bytes from the offset `0x2000`, at `0x402000`, loaded to read (flags 4). |
| `Leap.Bytes.LeapAsm.text_is_segment` | `.hand.text` is the segment 2: 128,156 bytes from the offset `0x3000`, at `0x20000000`, loaded to read and execute (flags 5). |
| `Leap.Bytes.LeapAsm.rodata_is_segment` | `.hand.rodata` is the segment 3: 2,688,800 bytes from the offset `0x23000`, at `0x30000000`, loaded to read (flags 4). |

Each of the four sections is the whole of its segment: no segment of `leap-asm` holds more bytes than its
section, so `IsSegment` is stated of each as it is of the sections of `leap`. The four loaded segments of
`file_segments` are these four, so every byte that a loader maps from `leap-asm` is a byte of a section that Lean
holds. Of `leap` that is true of the segments 2 and 3 only (see "What is not said").

## What `IsSegment` gives

`Section.IsSegment` states that the rows of the section are the rows cut out of the file. The other theorems of
`Leap/Bytes` read a section with `Section.num`. `Leap/Bytes/FileSegment.lean` proves that the two agree, for any
section `s`, file `f` and segment `g` with `h : s.IsSegment f g`:

| Theorem (`Leap/Bytes/FileSegment.lean`) | What it says |
|---|---|
| `Section.IsSegment.byte_eq` | `o < s.size → s.num o 1 = f.num (g.offset + o) 1`: a byte of the section is the byte of the file at the segment's offset. No side condition. |
| `Section.IsSegment.bytewise` | `g.type = 1 ∧ g.memsz = g.filesz ∧ s.addr = g.vaddr ∧ s.size = g.filesz ∧ ∀ o, o < s.size → s.num o 1 = f.num (g.offset + o) 1`: what `IsSegment` states, with the bytes in the place of the rows. |
| `Section.IsSegment.num_eq` | `n ≤ chunkBytes → o + n ≤ s.size → (o % chunkBytes + n ≤ chunkBytes ∨ f.chunk ((g.offset + o) / chunkBytes) < 2 ^ (8 * chunkBytes)) → s.num o n = f.num (g.offset + o) n`: a reading of several bytes of the section is the same reading of the file. The side condition is about a reading that goes from one chunk into the next: the chunk of the file where it starts has to be a number of 1024 bytes. `File.num` puts two chunks side by side by adding them, and `IsSegment` says nothing of a chunk of the file above its 1024 bytes; a file whose chunk is a larger number gives another reading there (tried). |
| `Section.IsSegment.chunk_lt` | `s.chunk k < 2 ^ (8 * chunkBytes)`: every chunk of the section is a number of 1024 bytes. This is `Section.WF` of `PlaceImage.lean`, which is otherwise a test on the section's data (`Section.wf_of_rows`). |
| `Section.IsSegment.chunk_eq`, `File.sliceRows_chunk` | A chunk of the section is the chunk of the file at the same place, cut to the bytes of the segment that are in it. |

So, for either binary, `text_is_segment.1.byte_eq` says of every offset `o` below 128,156 that the byte
`text.num o 1` is the byte of the file at the offset `(file.segment 2).offset + o`, and `file_segments` gives that
offset as `0x3000`.

## How it is proved

The theorems of the two `FileTheorems.lean` are proved by evaluation in Lean's kernel (`decide +kernel`). For the
SHA-256 of `leap` the kernel runs the function of `Leap/Bytes/Sha256.lean` over all 2,984,536 bytes: 46,624
blocks of 64 bytes in 183 theorems of at most 16 chunks each (`Binary/FileSha/`, 23 files; each theorem states
the hash value before and after its chunks), put together in `Binary/FileSha.lean`, and the last 600 bytes with
the padding in `file_sha256` itself. For `leap-asm` the same over 2,986,064 bytes: 46,656 blocks in 183 theorems
(`LeapAsm/FileSha/`, 23 files) and the last 80 bytes. The two files hold the same bytes in `.hand.text` and
`.hand.rodata`, and a hash value depends on every byte before it, so each file is computed whole.

No `native_decide`. The two `file_sha256` depend on `propext` and `Quot.sound`, the other theorems of the two
`FileTheorems.lean` on `propext`. The theorems of `FileSegment.lean` are proved from the definitions, with
`propext` and `Quot.sound`.

## Checking

    bash checker/file.sh

1. writes `File.lean`, `FileSha.lean`, `FileSha/` and `FileTheorems.lean` of `Binary/` and of `LeapAsm/` again
   from the two binaries and compares;
2. compares the number in each `file_sha256` with what `sha256sum` prints for the binary;
3. looks for a hole, native evaluation or an axiom in the Lean files;
4. `lake build Leap.Bytes.FileSegment Leap.Bytes.Binary.FileTheorems Leap.Bytes.LeapAsm.FileTheorems`: Lean's
   kernel checks every theorem;
5. prints the axioms of the theorems and of the test vectors of SHA-256.

`bash checker/file.sh --quick` runs steps 1 to 3 only.

On the machine this was written on (192 threads), with the section data files built, step 4 takes 35 s and the
whole script 49 s, 17 min 27 s of processor time. One binary alone takes 34 s and 8 min 40 s of processor time. A
file of `FileSha/` takes 16 s and 0.8 GB, a `FileTheorems.lean` 8 s and 1.8 GB.

`Leap/Bytes.lean` imports the three modules of step 4, so `lake build Leap.Bytes` checks these theorems with the
others of `Leap/Bytes` (`checker/bytes.sh` runs that build; it runs none of the other steps above). On the same
machine a build of all the modules under `Leap/Bytes` went from 60 s to 64 s, and from 23 min 45 s to 46 min 41 s
of processor time (the mean of two runs each): the processor time doubles, and on 192 threads the new modules
are checked beside the others.

## Files

| Path | What | Trusted |
|---|---|---|
| `Sha256.lean` | SHA-256 as a function on numbers that the kernel computes, and five test vectors checked by the kernel (the empty message, `abc`, the standard message of two blocks, 1024 and 3000 times `a`) | yes: that it is SHA-256. About 110 lines of definitions |
| `File.lean` | `File` (a file as data: its size, its sections as `Section`s with their offsets, every other byte), `File.chunk` and `File.num` (how its bytes are read), the ELF-64 header fields and `File.segments` (the program headers), `File.sliceRows` and `Section.IsSegment` (a section is a loaded segment of the file) | yes: about 40 lines, to be read against the ELF-64 format (a header of 64 bytes, program headers of 56) |
| `FileSegment.lean` | from `Section.IsSegment`: a byte of the section is the byte of the file, a reading of the section is the reading of the file, the section's chunks are numbers of 1024 bytes | no: proofs |
| `Binary/File.lean` | `Binary.file`: the 2,984,536 bytes of `checker/bin/leap`: the two sections by name, and the 167,580 other bytes in five pieces | no: `Binary.file_sha256` |
| `LeapAsm/File.lean` | `LeapAsm.file`: the 2,986,064 bytes of `checker/bin/leap-asm`: the four sections by name, and the 167,632 other bytes in five pieces | no: `LeapAsm.file_sha256` |
| `Binary/FileSha/`, `Binary/FileSha.lean`, `LeapAsm/FileSha/`, `LeapAsm/FileSha.lean` | the hash value after every 16 chunks, and the runs put together | no: Lean checks them |
| `Binary/FileTheorems.lean`, `LeapAsm/FileTheorems.lean` | the theorems of the first two tables above | |

Under `checker/`: `maker/file_lean.py` (writes the four `File*` items of each binary; not trusted: every number
it writes is checked by the kernel against the others) and `file.sh` (the checks above).

## What is trusted, and what no longer is

That the data files hold the bytes the loader puts at the sections' addresses rests on four things, for each
binary:

- **`sha256sum`**: the file you run has the SHA-256 that `file_sha256` states: `287a0f1d…4aa5` for
  `checker/bin/leap`, `f00ffb0a…76df` for `checker/bin/leap-asm` (step 2 of `checker/file.sh` compares the two;
  `checker/bin/SHA256SUMS` and `checker/maker/BYTES-SHA256SUMS` name the same).
- **SHA-256**: `Leap/Bytes/Sha256.lean` computes it (the test vectors say so of five messages), and no two
  different files with the same SHA-256 are at hand.
- **The reading of the file**: `File.chunk`, `File.num` and the header fields of `Leap/Bytes/File.lean`, with
  `File.sliceRows` and `Section.IsSegment`.
- **The loader**: it puts the `p_filesz` bytes at `p_offset` of the file at the address `p_vaddr`, readable and,
  for the code, executable, as each program header says, and it starts the process at `e_entry`. No theorem is
  about the loader.

No longer trusted: `checker/maker/bytes_lean.py` for what the six section data files hold (a wrong byte, a wrong
address or a wrong size in one of them makes `file_sha256` or the section's `_is_segment` theorem false: tried
with one bit of `.text` of `leap-asm`, a size, an address and the wrong segment), `checker/maker/elf64.py`, and
`checker/maker/file_lean.py`. The two `Symbols.lean` are as before: not trusted, because `Holds` checks every
address they give.

## What is not said

- **The loader**, as above; and that the pages of the segments keep these bytes while the program runs (a code
  segment is not writable by its flags, 5; a table segment by its flags, 4).
- **The other two loaded segments of `leap`**: its segments 0 and 1 (1,186 and 469 bytes at `0x401000` and
  `0x402000`: the harness, compiled from C, and its strings) are loaded, and Lean holds no `Section` of them.
  Their bytes are among the rest of `Binary.file`, under the SHA-256, and no theorem reads them. `leap-asm` has
  no such segment.
- **The section headers and the symbol table** of each file are bytes of `file` like any other; no theorem reads
  them. The theorems are about the program headers, which are what a loader reads.
- **That every chunk of a file is a number of 1024 bytes**, which `Section.IsSegment.num_eq` asks of the chunk
  where a reading that crosses into the next chunk starts. It is true of the two files and a `decide +kernel`
  over the chunks of a file proves it in about 10 s (tried); it is not among the theorems. A reading of one byte
  needs no such condition.

## Another binary

`file_lean.py` takes its binaries from the table `BINARIES` at its head: the file, the file that pins its
sha256, the folder, module prefix and namespace of its Lean files, the sections whose data files
`bytes_lean.py` writes, and the section whose address is the entry address (`None` for `leap`, whose first
instruction is in the harness, compiled from C). A new binary is a new line there and a new line of `binaries`
in `checker/file.sh`. The script stops on a section that is not the whole of exactly one loaded segment, or whose
offset in the file is not a multiple of 1024: it states nothing weaker.
