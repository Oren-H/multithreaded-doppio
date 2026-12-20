module

public import Leap.Bytes.LeapAsm.Parts
public import Leap.Bytes.LeapAsm.Os

/-!
# The bytes of `leap-asm` are the two texts and the six system-call routines

`checker/bin/leap-asm` is the checker linked with the start code in assembly (`checker/start/`): no C in it. It
has four loaded sections, and Lean reads every byte of them. The theorems below are those of
`Leap/Bytes/Theorems.lean` for this binary, with ONE assignment of addresses to labels for the whole of it,
`LeapAsm.labels`, the symbols of its own symbol table.

| Section | Bytes | What it holds | Theorem |
|---|---|---|---|
| `.text` | 0 to 967 | the start code `ConLecheX86.Text.Start.code`: 216 instructions, 23 labels | `start_is_code` |
| `.text` | 967 to 1,016 | the six routines of `checker/start/os.s`: 18 instructions | `os_routines`, and one equation for each instruction (`Leap/Bytes/LeapAsm/Os.lean`) |
| `.rodata` | 460 | the tables of the start code, `ConLecheX86.Text.Start.rodata` | `start_rodata_is_image` |
| `.hand.text` | 128,156 | the checker's code, `ConLecheX86.Text.Version5.code`: 33,926 instructions | `text_is_code` |
| `.hand.rodata` | 2,688,800 | the checker's tables, `ConLecheX86.Text.Version5.rodata` | `rodata_is_image` |

So the executable bytes of the binary, 129,172 of them, are the bytes of 34,160 instructions that are stated in
Lean: 34,142 of the two texts, which Kraken's semantics gives a meaning, and the 18 of the six routines, of which
the six `syscall` have none here (`Decoded.syscall`).

The two written sections hold the same bytes at the same addresses as those of the binary of record
(`text_rows`, `rodata_rows`: the data files take them from there). The theorems about them are proved again for
this binary and not carried over, because the labels are another table: the symbols of `leap-asm`.

What is trusted is what `Leap/Bytes/Theorems.lean` lists, with the data files of `Leap/Bytes/LeapAsm/` in place of
those of `Leap/Bytes/Binary/`. What the six routines do when the processor executes `syscall` is outside these
theorems and outside Kraken: `Leap/Start/Os.lean` states what each call is taken to do.
-/

public section

namespace Leap.Bytes.LeapAsm

/-- **The code section `.hand.text` of `leap-asm` is the code of version 5**, with the symbols of `leap-asm` as
labels: `Leap.Bytes.text_is_code` for this binary. -/
theorem text_is_code : Holds labels text 0 ConLecheX86.Text.Version5.code text.size :=
  Version5.code

/-- **The table section `.hand.rodata` of `leap-asm` is the image of the tables of version 5**:
`Leap.Bytes.rodata_is_image` for this binary. -/
theorem rodata_is_image : Holds labels rodata 0 ConLecheX86.Text.Version5.rodata rodata.size :=
  Version5.rodata

/-- **The section `.text` of `leap-asm` holds the start code from its first byte to the offset `oOs`**, where the
six routines of `os.s` begin: every label of `ConLecheX86.Text.Start.code` is at its symbol's address, and every
instruction is what `decode` reads at its place, with its labels replaced by their addresses. The labels the start
code names in the other sections (the checker's three entries, the six routines, its own tables) are read from the
same table. -/
theorem start_is_code : Holds labels startText 0 ConLecheX86.Text.Start.code oOs :=
  Start.code

/-- **The section `.rodata` of `leap-asm` is the image of the tables of the start code**, from its first byte to
its last. -/
theorem start_rodata_is_image : Holds labels startRodata 0 ConLecheX86.Text.Start.rodata startRodata.size :=
  Start.rodata

/-- The bytes of `.hand.text` are those of the binary of record, by the definition of the data. -/
theorem text_rows : text.rows = Binary.text.rows := rfl

/-- The bytes of `.hand.rodata` are those of the binary of record, by the definition of the data. -/
theorem rodata_rows : rodata.rows = Binary.rodata.rows := rfl

/-- The number written beside every name of the symbol table of `leap-asm` is the number of that name
(`nameKey`). -/
theorem symbols_keys :
    (symbols.all fun row => row.all fun (n, k, _) => nameKey n == k) = true := by
  decide +kernel

/-- The four sections are sections of one file. -/
theorem same_binary :
    startText.sha256 = text.sha256 ∧ startRodata.sha256 = text.sha256 ∧ rodata.sha256 = text.sha256 := by
  decide +kernel

end Leap.Bytes.LeapAsm
