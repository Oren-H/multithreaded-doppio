# Leap/Bytes: the bytes of the binaries are the programs the theorems are about

The six theorems of `Challenge.lean` are about a Lean term: the program that the reader of `Leap/AsmReader/` and
Kraken's parser make of the 383 assembly files (`ConLecheX86.Text.Version5.code` and `.rodata`). The binary of
record, `checker/bin/leap`, is made from the same files by GNU as and GNU ld. The theorems of this folder join the
two ends without the files: the bytes of the binary's two written sections, read back, are that program.

| Theorem (`Leap/Bytes/Theorems.lean`) | What it says |
|---|---|
| `Leap.Bytes.text_is_code` | The section `.hand.text`, decoded instruction after instruction from its first byte, is `Version5.code`: every label is at the address the binary's symbol table gives it, every instruction is what the decoder reads at its place with the labels replaced by their addresses, and the last instruction ends at the last byte of the section. |
| `Leap.Bytes.rodata_is_image` | The section `.hand.rodata` holds, directive after directive from its first byte to its last, the bytes that the statement's own `ConLecheX86.Check.dirImage` gives the directives of `Version5.rodata` (the memory the theorems ask for, `textImage`), every label at its address. |
| `Leap.Bytes.binary_is_text` | The two together for some assignment of addresses to labels, without the symbol table. |
| `Leap.Bytes.resolve_meaning` (`Meaning.lean`) | Replacing the labels of an instruction by their addresses keeps its meaning in Kraken's semantics. |

**Coverage.** 33,926 of 33,926 instructions and 3,581 of 3,581 labels of the code; all 128,156 bytes of
`.hand.text`. 337,820 of 337,820 data directives and 29 of 29 labels of the tables; all 2,688,800 bytes of
`.hand.rodata`. The code holds no data directive.

**How it is proved.** By evaluation in Lean's kernel (`decide +kernel`), one part of the text at a time (the lists
the reader declares: a file's code, or its segments of 256 directives), then put together. No `native_decide`, no
axiom beyond `propext`, `Quot.sound` and `Classical.choice`; the two main theorems use `propext` and `Quot.sound`.

## The binary `leap-asm`

`checker/bin/leap-asm` is the checker linked with the start code in assembly (`checker/start/`). It has four
loaded sections, and the theorems of `Leap/Bytes/LeapAsm/Theorems.lean` cover every byte of them, with one
assignment of addresses to labels for the whole binary: `Leap.Bytes.LeapAsm.labels`, the symbols of its own symbol
table (3,651 of them).

| Section | Bytes | What it holds | Theorem (`Leap.Bytes.LeapAsm.`) |
|---|---|---|---|
| `.text` | 0 to 967 | the start code `ConLecheX86.Text.Start.code` (`_start.s`): 216 instructions, 23 labels | `start_is_code` |
| `.text` | 967 to 1,016 | the six routines of `os.s`: 18 instructions | `os_routines`; for each routine `os_<name>_at` (its symbol's offset), `os_<name>_mov`, `os_<name>_syscall` and `os_<name>_ret` (`os_exit_jmp`): what the decoder reads at each instruction's offset (`LeapAsm/Os.lean`) |
| `.rodata` | 460 | the tables of the start code, `ConLecheX86.Text.Start.rodata`: 460 data directives, 12 labels | `start_rodata_is_image` |
| `.hand.text` | 128,156 | the checker's code `Version5.code`, as in the binary of record | `text_is_code` |
| `.hand.rodata` | 2,688,800 | the checker's tables `Version5.rodata`, as in the binary of record | `rodata_is_image` |

**Coverage.** `.text`: 234 of 234 instructions (216 of the start code and the 18 of `os.s`), all 1,016 bytes. With
`.hand.text`, the executable bytes of the binary are 129,172 bytes of 34,160 instructions, each stated in Lean. Of
these, 34,154 are in Kraken's syntax and have Kraken's meaning. The other six are the `syscall` of the six
routines: the decoder reads them as `Decoded.syscall` and gives them no meaning (`Leap/Start/Os.lean` states what
each call is taken to do).

The two written sections hold the bytes of those of the binary of record at the same addresses: the script
compares them, and the data files of `leap-asm` take the bytes from `Leap/Bytes/Binary/` (`text_rows`,
`rodata_rows`). Their theorems are proved again for this binary, because the labels are another table.

## Checking

    bash checker/bytes.sh

1. writes the data files again from `checker/bin/leap` and `checker/bin/leap-asm` and compares them with
   `Leap/Bytes/Binary/` and `Leap/Bytes/LeapAsm/`;
2. looks for a hole, native evaluation or an axiom in the Lean files of this folder;
3. `lake build Leap.Bytes`: Lean's kernel checks every theorem, for both binaries;
4. prints the axioms of the theorems;
5. writes the files of `Leap/Bytes/Version5/` and of `Leap/Bytes/LeapAsm/Parts/` again and compares.

On the machine this was written on (192 threads) step 3 takes 60 s after `lake build Challenge`, 21 minutes of
processor time in all, half of it for each binary; the largest single file takes 26 s.
`bash checker/bytes.sh --quick` runs steps 1 and 2 only.

## Files

| Path | What | Trusted |
|---|---|---|
| `Decode.lean` | the decoder: what an x86-64 processor reads from the bytes of one instruction, as a table of the opcode rows the two binaries use | yes |
| `Section.lean` | a section as Lean data, and how its bytes are read back | yes |
| `Walk.lean` | `resolve` (an instruction of the text with its labels as addresses), `step` and `walk` (the text laid over a section), `Holds` | `step`, `walk`, `Holds`: yes; `resolve`: no (see `Meaning.lean`) |
| `Meaning.lean` | what a decoded instruction means (`Decoded.interp`: Kraken's semantics); `resolve_meaning` | `Decoded.interp`: yes |
| `Binary/Text.lean`, `Binary/Rodata.lean` | the two sections of the binary: address, size, bytes. Written by `checker/maker/bytes_lean.py` | yes |
| `Binary/Symbols.lean`, `Labels.lean` | the symbols of the two sections, and the labels they give | no: `Holds` checks every address |
| `Fast.lean` | a faster comparison of a data word, proved to give `Holds` | no |
| `Version5/`, `Version5.lean` | one theorem per part of the text, and the parts put together. Written by `checker/maker/bytes_theorems.lean` | no: Lean checks them |
| `Theorems.lean` | the theorems of the table above | |
| `LeapAsm/StartText.lean`, `StartRodata.lean`, `Text.lean`, `Rodata.lean` | the four sections of `leap-asm`: address, size, bytes (the two written sections take their bytes from `Binary/`). Written by `checker/maker/bytes_lean.py` | yes |
| `LeapAsm/Symbols.lean`, `LeapAsm/Labels.lean` | the symbols of the four sections, and the labels they give | no: `Holds` checks every address |
| `LeapAsm/Parts/`, `LeapAsm/Parts.lean` | one theorem per part of the three texts over `leap-asm`, and the parts put together. Written by `checker/maker/bytes_theorems.lean` | no: Lean checks them |
| `LeapAsm/Os.lean` | the six routines of `os.s`: the offsets of their symbols and what the decoder reads there | |
| `LeapAsm/Theorems.lean` | the theorems about `leap-asm` | |
| `Sha256.lean`, `File.lean`, `FileSegment.lean`, `Binary/File*.lean`, `Binary/FileSha/`, `LeapAsm/File*.lean`, `LeapAsm/FileSha/` | the data files are the files: `FILE.md` | `Sha256.lean` and `File.lean`: yes (definitions) |
| `Place.lean`, `PlaceRun.lean`, `PlaceImage.lean`, `PlaceTwo.lean`, `PlaceChain.lean` | the placement of a binary's parts as a placement of Kraken, its runs as runs of the machine that fetches from the bytes, and the image of its tables as a section in memory; used by `Leap/Binary/` | no |

Under `checker/`: `maker/bytes_lean.py` (a binary to its data files; trusted, it copies bytes and addresses),
`maker/BYTES-SHA256SUMS` (the sha256 of `leap-asm`, which the script asks of the file it reads; that of the binary
of record is in `bin/SHA256SUMS`), `maker/bytes_theorems.lean` (the offsets of the parts; not trusted),
`maker/bytes_flips.lean` (a test of the decoder), `bytes.sh` (the checks above).

## What is trusted, and what no longer is

For these theorems a reader trusts, besides Lean's kernel:

- **The decoder and Kraken's semantics**: that a processor in 64-bit mode takes as many bytes for an instruction as
  `decode` says and runs it as Kraken's semantics runs the instruction `decode` gives. The decoder is about 190
  lines of Lean, written from the opcode map of the processor manuals. It uses neither the assembly text nor the
  assembler nor Kraken's parser, and it answers for every valid encoding of an instruction it covers, so it does
  not depend on the assembler's choice among encodings.
- **The data files**: that they hold the bytes of the two sections of `checker/bin/leap`, and of the four of
  `checker/bin/leap-asm`, at the addresses where the loader puts them. The script that writes them checks each
  binary's sha256 and that each section is alone in a loaded segment at its own address.
- **The loader**: that the running program has those bytes at those addresses.

No longer trusted, for these bytes: the reader of the assembly text, Kraken's parser, GNU as and GNU ld. Had any of
them read or assembled an instruction, an operand, a constant or a label differently from the others, the bytes
would not decode to the program, and the theorems would not hold.

A test of the decoder, outside the proofs: `lake env lean checker/maker/bytes_flips.lean` changes every bit of a
code section in turn and decodes again. In `.hand.text`: of 1,025,248 changes of one bit, 1,000,380 make the
theorem false. The 24,868 others are bits a processor ignores (a REX bit the instruction has no use for, the scale
of a SIB byte with no index, the register field of a `setcc`) or the other encoding of the same instruction (the
direction bit of an operation whose two operands are one register). In `.text` of `leap-asm`: of 8,128 changes,
7,971 make a theorem false, and the 157 others are of the same kinds.

## What is not said

- **The placement** is no longer left open. The theorems of `Challenge.lean` hold at every placement Kraken
  admits, and the files `Place*.lean` of this folder build the binary's own placement from `Holds`: `Place.lean`
  (a part of a program over a section: its addresses, its labels, Kraken's step at one of its instructions),
  `PlaceRun.lean` (a run of the program is a run of the machine that fetches from the bytes), `PlaceImage.lean`
  (the image of the tables is the section in memory), `PlaceTwo.lean` (a checker: a code section and a table
  section) and `PlaceChain.lean` (any number of parts, for `leap-asm`). `Leap/Binary/` uses them to state and prove
  the theorems about the bytes. None of these files is trusted.
- **The file.** That the data files are the binaries is a theorem: `FILE.md`.
- **The harness** of the binary of record: its sections `.text` and `.rodata` (compiled C) are under no theorem.
  `leap-asm` has no such sections: its `.text` and `.rodata` are read here.
- **The system calls** of `leap-asm`: the bytes of the six `syscall` are read here and given no meaning.
  `Leap/Binary/Process.lean` gives them one, the contract of the operating system, for the theorem of the whole
  process.
- **The processor**: that it runs an instruction as Kraken's semantics says.
