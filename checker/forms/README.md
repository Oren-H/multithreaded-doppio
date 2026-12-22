# Does a real processor do what the theorem assumes?

The theorem of this repository is about the bytes of a program, `checker/bin/leap`. What the bytes do is said by two
definitions: the **decoder** (`Leap/Bytes/Decode.lean`) says which instruction they are, and the **semantics** says what that
instruction does. The semantics is [Kraken](https://github.com/AeneasVerif/kraken), a public Lean model of x86-64 by other
authors. If one of them were wrong, the theorem would be true of a machine that does not exist. Lean cannot check that.

So this folder compares the semantics with a processor and the decoder with an assembler. **In 30,200 random programs and
32,000 instructions nothing differed**; "Limits" says what did not run. This is a test, beside the proof: the proof does not
use it.

## What was compared

A *form* is an instruction with the kinds of its operands: `addq m64,r64` adds 8 bytes of memory to a 64-bit register. The
program has 38,243 instructions of 152 forms (`FORMS.tsv`, listed by `llvm-objdump`, not by our decoder).

**The semantics, 151 forms.** Example: a test program for `addq m64,r64` sets the flags by a compare, puts random numbers into
memory and a register, runs `addq -424(%rsp), %r11`, and loads the memory back. It runs on the processor and in the semantics
(the theorem's own definitions, compiled). At the end the 16 general registers, and so the memory, and the flags have to be
equal. All 30,200 programs, 200 for each form, agreed. In 200 more, the semantics got a changed register or changed flags: all
200 were reported.

**The decoder, 141 forms** (all but `syscall` and ten jumps and calls). GNU as assembled 32,000 instructions of such programs.
The decoder read 31,800 as written and none otherwise. The other 200 it does not know: encodings of their own for `push` of a
32-bit constant, `xchg` with `rax` and `test` of `al` with a constant. `checker/bin/leap` has none of them.

**The program's own bytes** are covered by more than a test. GNU as made them from the text in `checker/asm` and
`checker/start`, and Lean proves that the decoder reads from them the instructions that Kraken's parser reads in that text,
with every jump target and address (`Leap/Bytes/Binary/Layer.lean`; `os.s`, six short routines, stands in Lean as bytes).

**`syscall`**, the last form, calls Linux. What Linux then does is an assumption of its own (`Leap/Start/Os.lean`).

## Run it

    bash checker/forms/test.sh [<programs per form>] [<seed>] [<new output folder>]

Run it after `lake build`. Without arguments it takes 100 programs per form and seed 1, about a quarter of an hour, and ends
with `forms: PASS`. The figures above add up `test.sh 100 1` and `test.sh 100 2`. It needs Linux on x86-64, Python 3.12 or later,
GNU as, ld, objcopy and objdump, and llvm-objdump.

Measured on an AMD EPYC 9R14 (microcode 0xa10115b), Linux 6.18, GNU as 2.41, for the program with SHA-256
`18f8a0cae7351e74e5b6744ef0838cc3a66738dc7f16bde618618b8f7e639059`.

## Limits

- **It is a sample,** on one processor.
- **Memory** is compared where the instruction should read or write. A write to another place would not be noticed.
- **Flags** that Intel's manual leaves undefined are not compared. The semantics leaves them open too, and the theorem holds
  for every value of them.
- **Addresses counted from the instruction** (`%rip`, 78 instructions) did not run. That each names the right place is proved
  (see above); how a processor adds them up is taken from the manual.
- **A division that faults** did not run. The theorem says that it never happens.
- **`bsrq` of zero** did not run; Intel's manual leaves its result undefined. The proof uses `bsrq` only where it has shown that
  the source is not zero.
