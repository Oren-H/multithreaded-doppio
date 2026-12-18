# Leap: con-leche in neurocompiled x86-64 assembly

by Daejun Park, Soonho Kong, Leo de Moura, and Marc Brooker

Leap is [con-leche](https://github.com/leanprover/con-leche) in neurocompiled x86-64 assembly: AI agents wrote the
machine code directly, as assembly, with no compiler in between. Lean then checked theorems about that assembly.

con-leche is a checker for proofs of the Lean theorem prover, written in Lean: it reads an export (a file of a
library's definitions and theorems with their proofs) and answers whether every proof in it is correct. Leap is such
a checker as a new program with an algorithm of its own: 380 assembly files, assembled and linked with a harness
written in C (about 140 lines, under no theorem) that maps the input and a work region, calls the checker and prints
its answer. The checker keeps every term once, as a node named by a 32-bit handle. It can be called in two ways: by
one entry, `cl_check`, or by two entries in turn, `cl_parse` and then `cl_fold`, between which the harness gives the
input's memory back.

[con-agua](https://github.com/leanprover/con-agua) is con-leche in x86-64 assembly too; there the assembly is the
output of a verified compiler. Here no compiler made the code. AI agents designed the algorithm and wrote the assembly,
the tests and the proofs; a human started and steered the work; the Lean kernel checked the proofs.

The theorems are about the assembly, over [Kraken](https://github.com/AeneasVerif/kraken) (a public Lean model of
x86-64) as its authors publish it. The statements are Lean source in this repository. The proofs are distributed as an
export of the terms that the Lean kernel checks, not as Lean source: `VERIFY.md` says how to check them and what the
check establishes.

## What is proved

No theorem says that the checker is correct, complete or fast (a program that never answered ACCEPT would meet each),
and all are about the assembly as the instruction semantics reads it, not about the binary.

**One call.** Wherever the 380 files of `checker/asm/` are placed, take any call of `cl_check` by the System V calling
convention with the input and the pin data readable, a work region that the call owns, all zero and apart from the
assembly's instruction bytes, and no buffer that runs past the top of memory. On every path the run writes only the work
region and the 8 bytes of the return address, reads only these, the input, the pin data and the assembly's own tables, and
returns after finitely many steps with the callee-saved registers, the stack pointer and the direction flag kept and
a code in `rax` (0 ACCEPT, 1 REJECT, 2 DECLINE, 3 NO_CLAIM); 0 means that con-leche's pure checker, a Lean function,
accepts the input at some list of pinned arithmetic definitions and some prelude.

**Two calls.** The same of a call of `cl_parse`, which returns 1 to 4 (4 is PARSED), and of a call of `cl_fold` handed
the same arguments, the pin data and the work region with the bytes a call of `cl_parse` left at an answer PARSED, and
no input: it reads no byte of the input and returns 0 to 3; 0 means that the pure checker accepts the first call's
input.

| Theorem : statement | What it says | Statement in |
|---|---|---|
| `ConLecheX86.Check.Final.f2_accept` : `ConLecheX86.Check.V2.AcceptF2` | the paragraph "One call" above, under the premise that Lean is a 64-bit build; "every path": every value that the semantics leaves undefined; the assembly is closed and uses no instruction form that needs a processor feature beyond x86-64 | `Leap/Statement/AtAsm.lean`, `Leap/Statement/OneCall.lean` |
| `ConLecheX86.Check.Final.f2_two_step` : `ConLecheX86.Check.V2.TwoStepF2` | the paragraph "Two calls" above, under the same premise and with the same clause on the assembly; the two calls are joined by a property of the work region that the statement only says exists | `Leap/Statement/TwoCalls.lean` |
| `ConLecheX86.Check.acceptPremises_witness_v2`, `ConLecheX86.Check.acceptStatement_fires_v2` | a call of `cl_check` can meet the conditions at every closed assembly program, and the statement applies there: the statement is not vacuous. No theorem does the same for the second of the two calls | `Challenge.lean` |

`Challenge.lean` states the four theorems with a hole in place of each proof. "Proved" here means: `lake comparator`
finds, for each of the four, a theorem of the same name and the same type in the export of the proofs, the export uses
no axiom but `propext`, `Quot.sound` and `Classical.choice`, and the Lean kernel accepts every declaration of the
export (`VERIFY.md`).

In the names, `ConLecheX86` and `F2` stand for this checker and its assembly, `Text` for an assembly program, and
`V2` and `_v2` for a form of the statement.

## Limits

- **One way only, at some pin list and some prelude.** A theorem says what an ACCEPT means, never that the checker
  accepts, and nothing about the other answers; none shows a call that answers ACCEPT or PARSED.
- **Two calls, a statement of their own.** That the caller calls `cl_fold` only after PARSED, with the same arguments
  and an untouched work region, is under no theorem; the harness that does so is under no theorem. Run with
  `--one-call`, the binary calls `cl_check` once instead, the entry of `f2_accept`.
- **The assembly, not the binary.** That the binary is the assembly files assembled, and that Lean's reading of them is
  what they hold (the reader makes `.byte` data lines itself), are not theorems. The remake (`checker/remake.sh`)
  assembles the binary again from the assembly files and compares its sha256; the harness is under no theorem.
- **The conditions of the call.** One thread; a zero work region, used once, that overlaps nothing; no buffer that
  wraps. The premise that Lean is a 64-bit build is assumed.
- **What the proof rests on.** Kraken's meaning of the instruction forms used, as published, nothing added; the
  statements; the reader of the assembly (`Leap/AsmReader/`); the Lean kernel and its three axioms.
- **No bound on time, none on memory beyond the work region.** NO_CLAIM stands for an out-of-memory end.

## Layout

| Path | What |
|---|---|
| `Challenge.lean` | the four theorems, each with a hole in place of its proof |
| `VERIFY.md`, `check.sh`, `proof/` | how to check the proofs: the description, the script that runs the check, and under `proof/` the `SHA256SUMS` of the export of the proofs (the file itself is too large for a git repository) and the configuration of `lake comparator` |
| `checker/` | the program: `asm/` (the 380 assembly files and their `MANIFEST`), `harness/` (the C harness, the pin data, the link script), `maker/` (the tool that assembles and links, with the layout table), `bin/` (the binary of record `leap`, an ELF file for Linux x86-64, with its sha256 and its make record), `build.sh` and `remake.sh` |
| `Makefile` | `make` builds `./leap` from `checker/asm/` and `checker/harness/` |
| `Leap/` | the Lean files of the statements: `Statement/` (`OneCall.lean`, the statement of a call; `TwoCalls.lean`, the two calls; `AtAsm.lean`, the statement at this checker's assembly; `PureChecker.lean`, con-leche's pure checker as the statements name it; `Memory.lean`, the memory predicates; `CodeApart.lean`, lemmas on one premise of a call), `Asm.lean` (the assembly as Lean reads it) and `AsmReader/` (the reader, with the list of allowed instructions) |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | the Lake project of the statements: Lean 4.36.0; Kraken at `5d7685b8` and con-leche at `0cc8c865`, fetched by Lake |
| `THIRD-PARTY-NOTICES.md`, `LICENSES/` | the public projects whose declarations the export holds, and their licences |

## Licences

Kraken (MIT) and con-leche (Apache License 2.0) are fetched by Lake; their sources are not in this repository. The export
of the proofs holds declarations of Lean's library, of con-leche and of Kraken as kernel terms:
`THIRD-PARTY-NOTICES.md` lists them, `LICENSES/` holds the three licences, and the same notices travel with the export
as `THIRD-PARTY-NOTICES.txt`. con-leche's four pin files are copied unchanged under `checker/harness/pins/`, with
their licence and a note of origin; the binary embeds them. The exporter that wrote the export is derived from Lean's
own (Apache License 2.0).

<<LICENCE OF THIS WORK: to be stated here and in a LICENSE file before publication>>
