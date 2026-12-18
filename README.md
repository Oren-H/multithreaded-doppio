# Leap: con-leche in neurocompiled x86-64 assembly

by Daejun Park, Soonho Kong, Leo de Moura, and Marc Brooker

Leap is [con-leche](https://github.com/leanprover/con-leche) in neurocompiled x86-64 assembly: AI agents wrote the
machine code directly, as assembly text, with no compiler in between. Lean then checked theorems about that text.

con-leche is a checker for proofs of the Lean theorem prover, written in Lean: it reads an export (a file of a
library's definitions and theorems with their proofs) and answers whether every proof in it is correct. Leap is such
a checker as a new program with an algorithm of its own: 380 assembly files, assembled and linked with a start code
written in C (the harness: about 1,200 lines, under no theorem). It keeps every term once, as a node named by a
32-bit handle. It can be called in two ways: by one entry, `cl_check`, or by two entries in turn, `cl_parse` and then
`cl_fold`, between which the harness gives the input's memory back.

[con-agua](https://github.com/leanprover/con-agua) is con-leche in x86-64 assembly too; there the assembly is the
output of a verified compiler. Here no compiler made the code. AI agents designed the algorithm and wrote the assembly,
the tests and the proofs; a human started and steered the work; the Lean kernel checked the proofs.

The theorems are about the assembly text, over [Kraken](https://github.com/AeneasVerif/kraken) (a public Lean model of
x86-64) as its authors publish it. The statements are Lean source in this repository. The proofs are distributed as an
export of the terms that the Lean kernel checks, not as Lean source: `VERIFY.md` says how to check them and what the
check establishes.

## What is proved

No theorem says that the checker is correct, complete or fast (a text that never answered ACCEPT would meet each),
and all are about the assembly text as the instruction semantics reads it, not about a file.

**One call.** Wherever the 380 files of `text/e358ed43/` are placed, take any call of `cl_check` by the System V calling
convention with the input and the pin data readable, a work region that the call owns, all zero and apart from the
text's instruction bytes, and no buffer that runs past the top of memory. On every path the run writes only the work
region and the 8 bytes of the return address, reads only these, the input, the pin data and the text's own data, and
returns after finitely many steps with the callee-saved registers, the stack pointer and the direction flag kept and
a code in `rax` (0 ACCEPT, 1 REJECT, 2 DECLINE, 3 NO_CLAIM); 0 means that con-leche's pure checker, a Lean function,
accepts the input at some list of pinned arithmetic definitions and some prelude.

**Two calls.** The same of a call of `cl_parse`, which returns 1 to 4 (4 is PARSED), and of a call of `cl_fold` handed
the same arguments, the pin data and the work region with the bytes a call of `cl_parse` left at an answer PARSED, and
no input: it reads no byte of the input and returns 0 to 3; 0 means that the pure checker accepts the first call's
input.

| Theorem : statement | What it says | Statement in |
|---|---|---|
| `ConLecheX86.Check.Final.f2_accept` : `ConLecheX86.Check.V2.AcceptF2` | the paragraph "One call" above, under the premise that Lean is a 64-bit build; "every path": every value that the semantics leaves undefined; the text is closed and uses no instruction form that needs a processor feature beyond x86-64 | `ConLecheX86/Check/AcceptTextF2.lean`, `ConLecheX86/Check/Statement2.lean` |
| `ConLecheX86.Check.Final.f2_two_step` : `ConLecheX86.Check.V2.TwoStepF2` | the paragraph "Two calls" above, under the same premise and with the same closed-text clause; the two calls are joined by a property of the work region that the statement only says exists | `ConLecheX86/Check/StatementTwoStep.lean` |
| `ConLecheX86.Check.acceptPremises_witness_v2`, `ConLecheX86.Check.acceptStatement_fires_v2` | a call of `cl_check` can meet the conditions at every closed text, and the statement applies there: the statement is not vacuous. No theorem does the same for the second of the two calls | `Challenge.lean` |

`Challenge.lean` states the four theorems with a hole in place of each proof. "Proved" here means: `lake comparator`
finds, for each of the four, a theorem of the same name and the same type in the export of the proofs, the export uses
no axiom but `propext`, `Quot.sound` and `Classical.choice`, and the Lean kernel accepts every declaration of the
export (`VERIFY.md`).

In the names, `F2` and `F2U` stand for this checker's text, and `V2` and `_v2` for a form of the statement.

## Limits

- **One way only, at some pin list and some prelude.** A theorem says what an ACCEPT means, never that the checker
  accepts, and nothing about the other answers; none shows a call that answers ACCEPT or PARSED.
- **Two calls, a statement of their own.** That the caller calls `cl_fold` only after PARSED, with the same arguments
  and an untouched work region, is under no theorem; the harness that does so is under no theorem. Run without
  `--steps two`, the binary calls `cl_check`, by default while a timer's handler gives memory back, which is outside
  `f2_accept`'s conditions (not so with `--idmaps off --release off`).
- **The text, not the file.** That the binary is the text assembled, and that Lean's reading of the text is what the
  files hold (the reader makes `.byte` data lines itself), are not theorems. The remake (`assembly/remake.sh`)
  assembles the binary again from the text and compares its sha256; the harness is under no theorem.
- **The conditions of the call.** One thread; a zero work region, used once, that overlaps nothing; no buffer that
  wraps. The premise that Lean is a 64-bit build is assumed.
- **What the proof rests on.** Kraken's meaning of the instruction forms used, as published, nothing added; the
  statements; the reader of the assembly text (`tools/asmread/`); the Lean kernel and its three axioms.
- **No bound on time, none on memory beyond the work region.** NO_CLAIM stands for an out-of-memory end.

## Layout

| Path | What |
|---|---|
| `Challenge.lean`, `comparator.json`, `check.sh`, `VERIFY.md` | the four theorems with holes, the configuration of `lake comparator`, the script that runs the check, and its description |
| `ConLecheX86/Check/` | the statements: `Statement2.lean` (the statement of a call), `StatementTwoStep.lean` (the two calls), `Pure.lean` (con-leche's pure checker as the statements name it), `AcceptTextF2.lean` (the statement at the text) |
| `statement/ConLecheStatement/` | the memory predicates the statements name |
| `ConLecheX86Text/`, `text/e358ed43/`, `tools/asmread/` | the assembly text, the Lean module that reads it, and the reader |
| `Makefile`, `assembly/`, `programs/` | `make` builds `./checker` from the text and the harness (`assembly/build.sh`); the maker, the harness, the layout table, the make record, `assembly/remake.sh`; the binary of record (ELF, Linux x86-64) with `programs/SHA256SUMS` |
| `proof/` | `SHA256SUMS` of the export of the proofs and where to get it (the file itself is too large for a git repository) |
| `THIRD-PARTY-NOTICES.md`, `LICENSES/` | the public projects whose declarations the export holds, and their licences |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | the Lake project of the statements: Lean 4.36.0; Kraken at `5d7685b8` and con-leche at `0cc8c865`, fetched by Lake |

## Licences

Kraken (MIT) and con-leche (Apache License 2.0) are fetched by Lake; their sources are not in this repository. The export
of the proofs holds declarations of Lean's library, of con-leche and of Kraken as kernel terms:
`THIRD-PARTY-NOTICES.md` lists them, `LICENSES/` holds the three licences, and the same notices travel with the export
as `THIRD-PARTY-NOTICES.txt`. con-leche's four pin files are copied unchanged under `assembly/harness/pins/`, with
their licence and a note of origin; the binary embeds them. The exporter that wrote the export is derived from Lean's
own (Apache License 2.0).

<<LICENCE OF THIS WORK: to be stated here and in a LICENSE file before publication>>
