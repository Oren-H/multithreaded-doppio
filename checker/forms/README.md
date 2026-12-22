# The instruction forms of the binary, and their test on a processor

The theorem is about the bytes of `checker/bin/leap`. What these bytes do is said by two definitions that a reader trusts:
the decoder (`Leap/Bytes/Decode.lean`: which instruction a processor reads from given bytes) and the instruction semantics
(Kraken: what an instruction does). This folder says which part of them the binary uses, and tests that part against a
processor. It is a test: no proof takes anything from it.

## The forms in use

`FORMS.tsv` lists every instruction form of the binary, the start code included, made from its bytes by
`forms_of_binary.py`: the mnemonic, the kinds of its operands, how many instructions have the form, and how many of them
have an operand relative to the instruction pointer. The
binary has 38,243 instructions of 152 forms and 74 mnemonics; 78 of them, in 3 forms, have an operand relative to the
instruction pointer. No form needs a processor feature beyond x86-64.

One form, `syscall`, has no meaning in the instruction semantics: what a system call does is said by the contract
(`Leap/Start/Os.lean`). It is not part of this test.

## The test

    bash checker/forms/test.sh [<cases per form>] [<seed>] [<new output folder>]

1. The list of the forms is made again and compared with `FORMS.tsv`.
2. **The semantics against the processor** (`processor_test.py`). For each form it writes small programs: registers and
   memory with random values, the flags set by a compare, one instruction of the form, and a load of every memory operand
   back into a register. Each program runs on the processor, and the semantics is evaluated on the same program. The final
   states are compared: the 16 general registers and every flag that the instruction does not leave undefined. A control
   follows, with one planted change in what the semantics is given: every planted difference has to be reported.
3. **The decoder against an assembler** (`decoder_lines.py`, `DecoderTest.lean`). The instructions of these programs,
   without the branches, are assembled by GNU as; the decoder has to read from the bytes the instruction that the text
   says, with its length. An encoding that the decoder's table does not have is refused and listed: a refusal can make a
   theorem unprovable, never false.

It needs Linux on x86-64, Python 3.12 or later, GNU as, ld, objcopy and objdump, and llvm-objdump.

### Measured

AMD EPYC 9R14 (microcode 0xa10115b), Linux 6.18, GNU as 2.41, natively, for the binary with the SHA-256
`18f8a0cae7351e74e5b6744ef0838cc3a66738dc7f16bde618618b8f7e639059`; 100 cases for each form:

| Test | Seed 1 | Seed 2 |
|---|---|---|
| the semantics against the processor: 151 forms, 15,100 cases | 15,100 agree, 0 differ | 15,100 agree, 0 differ |
| its control: 100 planted differences | 100 reported | 100 reported |
| the decoder against GNU as: 16,000 instructions of 141 forms (all but the ten with a label, and `syscall`) | 15,892 read as the text says, 0 otherwise, 108 refused | 15,908 as the text says, 0 otherwise, 92 refused |

The refused ones are encodings that the binary does not have: `push` of a 32-bit constant, `xchg` with `rax`, `test` of `al`
with a constant.

## What the test does not do

- It samples the inputs, on one processor.
- It compares memory only through loads back into registers.
- It does not run an operand relative to the instruction pointer (FORMS.tsv counts them: the binary addresses its tables that
  way), `bsr` with a source of zero (the result is undefined there) or a division that faults.
- The branches are tested by which instructions ran: a register is set on the path that a taken branch skips.
