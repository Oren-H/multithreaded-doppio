# Leap/Bytes: the bytes of the binary of record are the program the theorems are about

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

## Checking

    bash checker/bytes.sh

1. writes the data files again from `checker/bin/leap` and compares them with `Leap/Bytes/Binary/`;
2. looks for a hole, native evaluation or an axiom in the Lean files of this folder;
3. `lake build Leap.Bytes`: Lean's kernel checks every theorem;
4. prints the axioms of the theorems;
5. writes the files of `Leap/Bytes/Version5/` again and compares.

On the machine this was written on (192 threads) step 3 takes 58 s after `lake build Challenge`, 10 minutes of
processor time in all; the largest single file takes 24 s. `bash checker/bytes.sh --quick` runs steps 1 and 2 only.

## Files

| Path | What | Trusted |
|---|---|---|
| `Decode.lean` | the decoder: what an x86-64 processor reads from the bytes of one instruction, as a table of the opcode rows the binary uses | yes |
| `Section.lean` | a section as Lean data, and how its bytes are read back | yes |
| `Walk.lean` | `resolve` (an instruction of the text with its labels as addresses), `step` and `walk` (the text laid over a section), `Holds` | `step`, `walk`, `Holds`: yes; `resolve`: no (see `Meaning.lean`) |
| `Meaning.lean` | what a decoded instruction means (`Decoded.interp`: Kraken's semantics); `resolve_meaning` | `Decoded.interp`: yes |
| `Binary/Text.lean`, `Binary/Rodata.lean` | the two sections of the binary: address, size, bytes. Written by `checker/maker/bytes_lean.py` | yes |
| `Binary/Symbols.lean`, `Labels.lean` | the symbols of the two sections, and the labels they give | no: `Holds` checks every address |
| `Fast.lean` | a faster comparison of a data word, proved to give `Holds` | no |
| `Version5/`, `Version5.lean` | one theorem per part of the text, and the parts put together. Written by `checker/maker/bytes_theorems.lean` | no: Lean checks them |
| `Theorems.lean` | the theorems of the table above | |

Under `checker/`: `maker/bytes_lean.py` (the binary to the data files; trusted, it copies bytes and addresses),
`maker/bytes_theorems.lean` (the offsets of the parts; not trusted), `maker/bytes_flips.lean` (a test of the
decoder), `bytes.sh` (the checks above).

## What is trusted, and what no longer is

For these theorems a reader trusts, besides Lean's kernel:

- **The decoder and Kraken's semantics**: that a processor in 64-bit mode takes as many bytes for an instruction as
  `decode` says and runs it as Kraken's semantics runs the instruction `decode` gives. The decoder is about 190
  lines of Lean, written from the opcode map of the processor manuals. It uses neither the assembly text nor the
  assembler nor Kraken's parser, and it answers for every valid encoding of an instruction it covers, so it does
  not depend on the assembler's choice among encodings.
- **The data files**: that they hold the bytes of the two sections of `checker/bin/leap` at the addresses where the
  loader puts them. The script that writes them checks the binary's sha256 and that each section is alone in a
  loaded segment at its own address.
- **The loader**: that the running program has those bytes at those addresses.

No longer trusted, for these bytes: the reader of the assembly text, Kraken's parser, GNU as and GNU ld. Had any of
them read or assembled an instruction, an operand, a constant or a label differently from the others, the bytes
would not decode to the program, and the theorems would not hold.

A test of the decoder, outside the proofs: `lake env lean checker/maker/bytes_flips.lean` changes every bit of the
code section in turn and decodes again. Of 1,025,248 changes of one bit, 1,000,380 make the theorem false. The
24,868 others are bits a processor ignores (a REX bit the instruction has no use for, the scale of a SIB byte with no
index, the register field of a `setcc`) or the other encoding of the same instruction (the direction bit of an
operation whose two operands are one register).

## What is not said

- **The placement.** The theorems of `Challenge.lean` hold at every placement Kraken admits. That the binary's
  placement is one of them (its instruction lengths, its two section addresses, its labels unique) is read off
  `Holds` and `Kraken/Layout.lean`; no theorem here builds that placement.
- **The file.** That the data files are the binary is checked by a script and a sha256, not by Lean.
- **The harness**: the sections `.text` and `.rodata` of the binary are under no theorem.
- **The processor**: that it runs an instruction as Kraken's semantics says.
