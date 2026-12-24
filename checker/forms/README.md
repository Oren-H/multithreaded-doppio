# Does a real processor do what the theorem assumes?

The theorem of this repository is about the bytes of a program, `checker/bin/doppio`. What the bytes do is said by two
definitions: the **decoder** (`Doppio/Bytes/Decode.lean`) says which instruction they are, and the **semantics** says
what that instruction does. The semantics is [Kraken](https://github.com/AeneasVerif/kraken), a public Lean model of
x86-64 by other authors. If one of them were wrong, the theorem would be true of a machine that does not exist. Lean
cannot check that.

So this folder compares the semantics with a processor and the decoder with an assembler, on random programs. **For
the program in this repository nothing differed**; "Limits" says what does not run and what is not read. This is a
test, beside the proof: the proof does not use it.

## What is compared

A *form* is an instruction with the kinds of its operands: `addq m64,r64` adds 8 bytes of memory to a 64-bit register.
`FORMS.tsv` lists every form that the program has. The list is made with `llvm-objdump`, not with our decoder, and the
test makes it again and compares.

**The semantics,** every form but `syscall`. Example: a test program for `addq m64,r64` sets the flags by a compare,
puts random numbers into memory and a register, runs `addq -424(%rsp), %r11`, and loads the memory back. It runs on
the processor and in the semantics (the theorem's own definitions, compiled). At the end the 16 general registers, one
of which holds the memory that was loaded back, and the flags have to be equal. As a control, more programs are run
with an error planted on purpose, a changed register or changed flags on the side of the semantics: the test passes
only if every one of them is reported.

**The decoder,** every form but `syscall`, the jumps and the calls. GNU as assembles the instructions of such
programs, and the decoder has to read each as it was written, or not at all: there are encodings that it does not
know, such as the short ones for `push` of a 32-bit constant and for `xchg` with `rax`. `checker/bin/doppio` has none
of these.

**The program's own bytes** are covered by more than a test. GNU as made them from the text in `checker/asm` and
`checker/start`, and Lean proves that the decoder reads from them the instructions that Kraken's parser reads in that
text, with every jump target and address (`Doppio/Bytes/Binary/Layer.lean`). The six short routines of `os.s`, which
make the system calls, are given to Lean as bytes: it proves that the program holds these bytes, and what the decoder
reads from them.

**`syscall`** calls Linux. What Linux then does is an assumption of its own (`Doppio/Start/Os.lean`).

## Run it

    bash checker/forms/test.sh [<programs per form>] [<seed>] [<new output folder>]

Run it after `lake build`. Its first lines name the processor, the assembler and the SHA-256 of the program, the next
ones say how much was compared, and it ends with `forms: PASS`. Another seed gives other programs. It needs Linux on
x86-64, Python 3.12 or later, GNU as, ld, objcopy and objdump, and llvm-objdump.

## Limits

- **It is a sample,** on one processor.
- **Encodings that the decoder does not know** are counted and not compared (above). The program has none like them.
- **`syscall`** is in neither test, and the jumps and calls are not in the decoder's. Where each jump and call of the
  program goes is proved (see above).
- **Memory** is compared where the instruction should read or write. A write to another place would not be noticed.
- **Flags** that Intel's manual leaves undefined are not compared. The semantics leaves them open too, and the theorem
  holds for every value of them.
- **Addresses counted from the instruction** (`%rip`) do not run. That each names the right place is proved (see
  above); how a processor adds them up is taken from the manual.
- **A division that faults** does not run. The theorem says that it never happens.
- **`bsrq` and `bsrl` of zero** do not run; Intel's manual has long called their result undefined. The program comes
  to one of them only with a source that the proof has shown not to be zero.
- **`prefetcht0`** asks the processor to bring a piece of memory nearer. The test shows that it changes no register,
  no flag and no byte that the program looks at; that is all the semantics says of it.
