# The instruction forms the assembly uses, and their test on a processor

The theorems are about the assembly as Kraken reads it. So they hold of a processor only where the processor does
what Kraken says. This folder says which part of Kraken that is, and tests it.

## The forms in use

`FORMS.tsv` lists every instruction form that the 383 files of `checker/asm/` use: the mnemonic, the kinds of its
operands, the number of instructions of that form, and the operation of Kraken that gives the form its meaning. A
form is a row of the reader's list of allowed instructions (`Leap/AsmReader/allowed-instructions.tsv`).

| | |
|---|---:|
| instructions | 33,926 |
| forms in use, of the 612 the reader allows | 151 |
| mnemonics | 74 |
| operations of Kraken (`Kraken.X64.Operation`), of the 49 that the allowed forms name | 32 |
| vector forms, floating-point forms, forms that need a processor feature beyond x86-64 | 0 |

The 32 operations: `adc add and bsr bswap call cmovcc cmp dec div imul inc jcc jmp lea mov movzx mul neg not or pop
push ret sbb setcc shl shr sub test xchg xor`. What a reader has to trust of Kraken's instruction semantics is the
meaning of these 32 at the widths and operand kinds of the 151 rows, with the machine state they act on.

`checker/forms/forms.sh` makes the list again and compares it with `FORMS.tsv`; a passing run ends with `PASS` and
the counts above. It classifies each line with the reader's own functions (`AsmRead.classify`, `AsmRead.lexInstr`,
`AsmRead.formKeys`), the ones `asm_text` checks a line with.

## The test on a processor

`processor_test.py` writes, for each form, small programs: registers and memory loaded with random values, the
flags set by a compare of two random values, one instruction of the form with operands of the form's kinds, and a
load of every memory operand back into a register. Each program runs on the processor and in Kraken's semantics,
with Kraken's own harness (`Kraken/X64/Test/asm_tests.py` and its runner `krakenrunner_x64`), and the two final
states are compared: the 16 general registers and every flag the instruction does not leave undefined. A control
follows: programs that run on the processor as written and in Kraken with one planted change (another value in a
register, or the carry flag set instead of cleared). Each has to be reported as a difference.

```
lake build @Kraken/krakenrunner_x64
python3 checker/forms/processor_test.py .lake/packages/Kraken checker/forms/FORMS.tsv --cases 100 --controls 100 --seed 1
```

The first command builds Kraken's runner from the package that Lake fetched for the statements, at the pinned
commit and with Lean 4.36.0, the toolchain of the proofs (not the nightly that Kraken's own toolchain file names):
what is tested is Kraken's text as Lean 4.36.0 reads it. The test needs Linux on x86-64, GNU as and ld, and Python
3.12 or later (Kraken's harness). A passing run ends with `PASS`.

### Measured

2026-12-20, one machine with an Intel Xeon Platinum 8488C, Linux 6.12, GNU as and ld 2.41, Python 3.13, natively
(no emulator), Kraken at `5d7685b8` built with Lean 4.36.0.

| Test | Cases | Result |
|---|---:|---|
| `processor_test.py`: 100 cases for each of the 151 forms, seed 1 | 15,100 | 15,100 agree, 0 differ |
| its control: planted differences | 100 | 100 of 100 reported |
| Kraken's own assembly tests (`asm_tests.py Kraken/X64/Test/asm --skip-sde`) | 90 files | 90 of 90 pass |
| Kraken's own differential fuzzer (`fuzz_x64.py`), its whole pool of 218 mnemonics: seed 42 with 1,000 sequences, seeds 1 to 4 with 5,000 each, 12 instructions to a sequence | 21,000 sequences | 0 failures |
| the same fuzzer on the mnemonics in use (`--only`, seed 7): 58 mnemonics of its pool | 5,000 sequences | 0 failures; each mnemonic ran 907 times or more, `popq` 79 times |

### What the test does not do

- It samples the inputs, on one processor. It is a test, and nothing here is proved.
- It compares memory only through loads back into registers.
- It does not use a `rip`-relative operand: Kraken's runner takes instructions only, no data block. The assembly
  addresses its tables that way.
- It does not run `bsr` with a source of zero (the destination is undefined there) or a division that faults.
- The branch forms (`jcc`, `jmp`, `callq`, `retq`) are tested by which instructions ran: a register is set on the
  path that a taken branch skips. Kraken's fuzzer takes no branch, and its pool has no `movabsq`; for those forms
  `processor_test.py` and Kraken's assembly tests are the tests.
- The programs were not run under Intel's emulator of other processors, and no other formal model of x86-64 was
  compared with Kraken here.
