module

public import Leap.Bytes.Version5

/-!
# The bytes of the binary of record are the program the theorems are about

The six theorems of `Challenge.lean` are about `ConLecheX86.Text.Version5.code` and
`ConLecheX86.Text.Version5.rodata`: the program that the reader of `Leap/AsmReader/` and Kraken's parser make of
the 383 assembly files. The binary of record, `checker/bin/leap`, is made from the same files by GNU as and GNU ld.
The two theorems below join the two ends without the files: the bytes of the binary's two written sections,
read back, are that program.

* `text_is_code`: the section `.hand.text`, decoded instruction after instruction from its first byte, is
  `Version5.code`: every label at the address the binary's symbol table gives it, every instruction what `decode`
  reads at its address with the labels replaced by their addresses, and the last instruction ends at the last byte
  of the section. 33,926 instructions and 3,581 labels; 128,156 bytes, all of them.
* `rodata_is_image`: the section `.hand.rodata` holds, directive after directive from its first byte, the bytes
  that the statement's own `ConLecheX86.Check.dirImage` gives the directives of `Version5.rodata` (the bytes of
  `textImage`, the memory the theorems ask for), every label at its address, to the last byte of the section.
  337,820 data directives and 29 labels; 2,688,800 bytes, all of them. `Version5.code` holds no data directive.

Both are proved by evaluation in Lean's kernel (`decide +kernel`), one part of the text at a time, in the files of
`Leap/Bytes/Version5/` (the tables by the faster comparison of `Leap/Bytes/Fast.lean`, which is proved to give
`Holds`), and put together in `Leap/Bytes/Version5.lean`. No axiom but `propext` and `Quot.sound`.

## What is trusted for these two theorems, and what no longer is

Trusted, besides Lean's kernel:

* **`decode`** (`Leap/Bytes/Decode.lean`) **and the meaning of what it gives** (`Decoded.interp`,
  `Leap/Bytes/Meaning.lean`): that an x86-64 processor in 64-bit mode takes as many bytes for the instruction as
  `decode` says and runs it as Kraken's semantics runs the instruction `decode` gives. The decoder is a table of
  the opcode rows the binary uses, to be read against the processor manuals. `checker/maker/bytes_flips.lean`
  changes every bit of the code section in turn: of 1,025,248 changes the decoder refuses 1,000,380, and the
  24,868 it accepts are bits a processor ignores or the other encoding of the same instruction.
* **The data files** `Leap/Bytes/Binary/Text.lean` and `Rodata.lean`: that they hold the bytes of the two sections
  of `checker/bin/leap` at the addresses where the loader puts them. `checker/maker/bytes_lean.py` writes them from
  the binary, and `checker/bytes.sh` writes them again and compares.
* The loader: that the running program has the section's bytes at the section's address.

Not trusted, though the theorems name them:

* **`resolve`** (`Leap/Bytes/Walk.lean`), which replaces the labels of an instruction of the text by their
  addresses before the comparison: `resolve_meaning` (`Leap/Bytes/Meaning.lean`) proves that the result means, in
  Kraken's semantics and at the same addresses, what the instruction of the text means.
* **The symbol table** (`Binary.labels`): `Holds` asks of every label that its address in the table is the address
  the layout reaches, so a wrong table would make the theorems false.

No longer trusted, for these bytes: the reader of the assembly text (`Leap/AsmReader/`), Kraken's parser, GNU as and
GNU ld. If any of them had read or assembled an instruction, an operand, a constant or a label differently from the
others, the bytes would not decode to the program and these theorems would not hold.

Not said here: that the placement of the binary is one of the placements of the theorems of `Challenge.lean`
(they hold at every placement Kraken admits; here the instruction lengths and the two section addresses are the
binary's, and the two are joined by reading `Holds` against `Kraken/Layout.lean`, not by a theorem); anything
about the harness (the sections `.text` and `.rodata` of the binary), which is under no theorem.
-/

public section

namespace Leap.Bytes

/-- **The code section of the binary of record is the code of version 5.** Laid over the section `.hand.text`
from its first byte with the binary's symbols as labels, the directives of `Version5.code` are what the section
holds, and they end at its last byte: every label is at its symbol's address, and every instruction is what
`decode` reads at its place, with its labels replaced by their addresses (`step`, `resolve`). -/
theorem text_is_code :
    Holds Binary.labels Binary.text 0 ConLecheX86.Text.Version5.code Binary.text.size :=
  Version5.code

/-- **The table section of the binary of record is the image of the tables of version 5.** Laid over the section
`.hand.rodata` from its first byte, the directives of `Version5.rodata` are what the section holds, and they end
at its last byte: every label is at its symbol's address, and every data directive has at its place the bytes that
`ConLecheX86.Check.dirImage` gives it there. -/
theorem rodata_is_image :
    Holds Binary.labels Binary.rodata 0 ConLecheX86.Text.Version5.rodata Binary.rodata.size :=
  Version5.rodata

/-- **The two together, without the symbol table**: some assignment of addresses to labels makes the text of
version 5 what the two sections hold. The text is closed (`ConLecheX86.Check.ClosedText`, a part of what the
theorems of `Challenge.lean` state): every label an instruction names is a label of `code` or of `rodata`, and
`Holds` fixes the address of each of those. -/
theorem binary_is_text :
    ∃ L : Kraken.Labels,
      Holds L Binary.text 0 ConLecheX86.Text.Version5.code Binary.text.size ∧
      Holds L Binary.rodata 0 ConLecheX86.Text.Version5.rodata Binary.rodata.size :=
  ⟨Binary.labels, text_is_code, rodata_is_image⟩

/-- The number written beside every name of the symbol table is the number of that name (`nameKey`). -/
theorem symbols_keys :
    (Binary.symbols.all fun row => row.all fun (n, k, _) => nameKey n == k) = true := by
  decide +kernel

/-- The two sections are sections of one file. -/
theorem same_binary : Binary.text.sha256 = Binary.rodata.sha256 := by
  decide +kernel

end Leap.Bytes
