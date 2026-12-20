# Leap: con-leche in neurocompiled x86-64 assembly

by Daejun Park, Soonho Kong, Leo de Moura, and Marc Brooker

Leap is [con-leche](https://github.com/leanprover/con-leche) in neurocompiled x86-64 assembly: AI agents wrote the
machine code directly, as assembly, with no compiler in between. Lean then checked theorems about that assembly.

con-leche is a checker for proofs of the Lean theorem prover, written in Lean: it reads an export (a file of a
library's definitions and theorems with their proofs) and answers whether every proof in it is correct. Leap is such
a checker as a new program with an algorithm of its own: 383 assembly files, assembled and linked with a harness
written in C (about 140 lines, under no theorem) that maps the input and a work region, calls the checker and prints
its answer. The assembly holds con-leche's prelude and pin data as tables; the caller hands over the input and the
work region only. It can be called in two ways: by one entry, `cl_check`, or by two entries in turn, `cl_parse`
and then `cl_fold`, between which the harness gives the input's memory back.

[con-agua](https://github.com/leanprover/con-agua) is con-leche in x86-64 assembly too; there the assembly is the
output of a verified compiler. Here no compiler made the code. AI agents designed the algorithm and wrote the assembly,
the tests and the proofs; a human started and steered the work; the Lean kernel checked the proofs.

The theorems are about the assembly, over [Kraken](https://github.com/AeneasVerif/kraken) (a public Lean model of
x86-64) as its authors publish it. The statements are Lean source in this repository. The proofs are distributed as an
export of the terms that the Lean kernel checks, not as Lean source: `VERIFY.md` says how to check them and what the
check establishes. That export is also accepted by con-leche and by Leap itself.

## What is proved

No theorem says that the checker is correct, complete or fast (a program that never answered ACCEPT would meet each),
and all are about the assembly as the instruction semantics reads it, not about the binary.

**One call.** Wherever the 383 files of `checker/asm/` are placed, take any call of `cl_check` by the System V
calling convention with the input readable, a work region that the call owns, all zero and apart from the assembly's
instruction bytes, and no buffer that runs past the top of memory. On every path the run writes only the work region
and the 8 bytes of the return address, reads only these, the input and the assembly's own tables, and returns after
finitely many steps with the callee-saved registers, the stack pointer and the direction flag kept and a code in
`rax` (0 ACCEPT, 1 REJECT, 2 DECLINE, 3 NO_CLAIM). 0 means that con-leche accepts the input: its pure checker, a Lean
function, with its test of the `And` declarations, at con-leche's own built-in prelude and its own list of pinned
arithmetic definitions.

**Two calls.** The same of a call of `cl_parse`, which returns 1 to 4 (4 is PARSED), and of a call of `cl_fold` handed
the same arguments and the work region with the bytes a call of `cl_parse` left at an answer PARSED, and no input: it
reads no byte of the input and returns 0 to 3; 0 means that con-leche, in the same sense, accepts the first call's
input.

| Theorem : statement | What it says | Statement in |
|---|---|---|
| `ConLecheX86.Check.Final.version5_accept` : `ConLecheX86.Check.Strong.AcceptVersion5` | the paragraph "One call" above, under the premise that Lean is a 64-bit build; "every path": every value that the semantics leaves undefined; the assembly is closed and uses no instruction form that needs a processor feature beyond x86-64 | `Leap/Statement/AtAsm.lean`, `Leap/Statement/Strong.lean` |
| `ConLecheX86.Check.Final.version5_two_step` : `ConLecheX86.Check.Strong.TwoStepVersion5` | the paragraph "Two calls" above, under the same premise and with the same clause on the assembly; the two calls are joined by a property of the work region that the statement only says exists | `Leap/Statement/AtAsm.lean`, `Leap/Statement/Strong.lean` |
| `ConLecheX86.Check.Strong.Meaning.premises_witness_strong`, `...acceptStatement_fires_strong` | a call of `cl_check` can meet the conditions at every closed assembly program, for every input and every length of the work region (together up to 2^44 bytes), and the statement applies there: the one-call statement is not vacuous | `Challenge.lean` |
| `ConLecheX86.Check.Strong.Meaning.pairPremises_witness_strong`, `...twoStep_fires_strong` | the same for the two calls: the conditions of both can be met, and the statement applies there, with the first call's conclusion and, whenever the joining property holds of the work region's bytes, the second call's | `Challenge.lean` |

`Challenge.lean` states the six theorems with a hole in place of each proof. "Proved" here means: `lake comparator`
finds, for each of the six, a theorem of the same name and the same type in the export of the proofs, the export uses
no axiom but `propext`, `Quot.sound` and `Classical.choice`, and the Lean kernel accepts every declaration of the
export (`VERIFY.md`).

### What an ACCEPT is worth

The six theorems end in con-leche's words: an ACCEPT means that con-leche accepts. `Leap/Sound.lean` takes the last
step, in Lean source with its proof: under the statements of `version5_accept` and `version5_two_step`, an ACCEPT
means that the file holds no proof of `False`. In full: con-leche's parser reads the input's bytes as records, and no
record that declares a constant (a definition, a theorem, an opaque, an axiom) declares one of the type `False` or
of the type `Empty`.

| Theorem | What it says |
|---|---|
| `ConLecheX86.Check.Strong.version5_accept_sound` | from `AcceptVersion5`: the one-call statement of the checker's assembly, with this meaning of an ACCEPT |
| `ConLecheX86.Check.Strong.version5_two_step_sound` | from `TwoStepVersion5`: the same for the two calls |
| `...acceptStatement_sound`, `...twoStepStatement_sound` | the same step for every assembly program that meets the statements |

The one premise is con-leche's: a model of its set theory (`ConLeche.SetTheory`: extensionality, pairing, union, power
set, regularity, replacement and an ω-chain of Grothendieck universes). The proof rests on con-leche's theorem
`ConLeche.Model.no_proof_of_False_pure`. These theorems are not part of the export: Lean checks them when it builds
the module (`lake build Leap.Sound`), from `propext`, `Quot.sound` and `Classical.choice`.

What this changes for a reader: for the meaning "con-leche accepts", the statements reach 3,190 declarations of
con-leche, its prelude, its pin list and its checker among them. For the meaning "no proof of `False`" they reach
877, its parser and its records; the rest are steps of a proof. It is con-leche's own capstone, stated about the
file: it says nothing of a theorem whose statement is false and is not `False` itself. That an ACCEPT means that
con-leche accepts stays the stronger statement, and the six theorems are unchanged.

In the names, `ConLecheX86` stands for this checker, `Version5` for this version of its assembly and `Text` for an
assembly program. `Strong` and `V2` are names kept from earlier forms of the statement, because the export of the
proofs carries them: `Strong` holds the statements the theorems use, `V2` some of the definitions they are built from.

## Limits

- **One way only.** A theorem says what an ACCEPT means, never that the checker accepts, and nothing about the other
  answers; none shows a call that answers ACCEPT or PARSED.
- **Two calls, a statement of their own.** That the caller calls `cl_fold` only after PARSED, with the same arguments
  and an untouched work region, is under no theorem; the harness that does so is under no theorem. Run with
  `--one-call`, the binary calls `cl_check` once instead, the entry of `version5_accept`.
- **The assembly, not the binary.** That the binary is the assembly files assembled, and that Lean's reading of them is
  what they hold (the reader makes `.byte` data lines itself), are not theorems. The remake (`checker/remake.sh`)
  assembles the binary again from the assembly files and compares its sha256; the harness is under no theorem.
- **The conditions of the call.** One thread; a zero work region, used once, that overlaps nothing; no buffer that
  wraps. The premise that Lean is a 64-bit build is assumed.
- **What the proof rests on.** Kraken's meaning of the instruction forms used, as published, nothing added; the
  statements; the reader of the assembly (`Leap/AsmReader/`); the Lean kernel and its three axioms. The forms in
  use are 151, on 32 of Kraken's operations (`checker/forms/FORMS.tsv`), and `checker/forms/README.md` records a
  test of each against a processor. `./check.sh --more-checkers` has two more checkers go through the export, so
  that the Lean kernel and the comparator are not trusted alone (`VERIFY.md`).
- **No bound on time, none on memory beyond the work region.** NO_CLAIM stands for an out-of-memory end.

## Layout

| Path | What |
|---|---|
| `Challenge.lean` | the six theorems, each with a hole in place of its proof |
| `VERIFY.md`, `check.sh`, `proof/` | how to check the proofs: the description, the script that runs the check, and under `proof/` the `SHA256SUMS` of the export of the proofs (the file itself is too large for a git repository), the configuration of `lake comparator` and `more-checkers.sh` (Leap and con-leche on the export) |
| `checker/` | the program: `asm/` (the 383 assembly files and their `MANIFEST`), `harness/` (the C harness and the link script), `maker/` (the tool that assembles and links, with the layout table), `bin/` (the binary of record `leap`, an ELF file for Linux x86-64, with its sha256 and its make record), `build.sh` and `remake.sh` |
| `checker/forms/` | the instruction forms the assembly uses (`FORMS.tsv`, and `forms.sh` that makes the list again) and their test against a processor (`processor_test.py`, `README.md`) |
| `Makefile` | `make` builds `./leap` from `checker/asm/` and `checker/harness/` |
| `Leap/` | the Lean files of the statements: `Statement/` (`Strong.lean`, the statements of a call and of the two calls; `OneCall.lean`, the definitions they are built from: the text, its closure, its image in memory, the checked step, the processor; `OwnAnd.lean`, what an ACCEPT means; `AtAsm.lean`, the statements at this checker's assembly; `Memory.lean`, the memory predicates; together 1,161 lines, and no definition that the six theorems do not reach), `Sound.lean` (an ACCEPT means no proof of `False`: theorems with their proofs), `Asm.lean` and `AsmPinData.lean` (the assembly as Lean reads it) and `AsmReader/` (the reader, with the list of allowed instructions) |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | the Lake project of the statements: Lean 4.36.0; Kraken at `5d7685b8` and con-leche at `0cc8c865`, fetched by Lake |
| `THIRD-PARTY-NOTICES.md`, `LICENSES/` | the public projects whose declarations the export holds, and their licences |
| `checker/start/`, `checker/bin/leap-asm`, `Leap/Start/` | the start of the process written in assembly in the place of the C harness, the binary linked with it (made without gcc; the written code and tables are those of `leap`), and the theorem about it, proved here as Lean source: from the point where the command line is read, every run ends at the exit, and the exit status 0 means that con-leche's pure checker accepts the file's bytes. It assumes the two theorems of the checker and a stated contract of the operating system (`checker/start/README.md`) |

## Licences

Kraken (MIT) and con-leche (Apache License 2.0) are fetched by Lake; their sources are not in this repository. The export
of the proofs holds declarations of Lean's library, of con-leche and of Kraken as kernel terms:
`THIRD-PARTY-NOTICES.md` lists them, `LICENSES/` holds the three licences, and the same notices travel with the export
as `THIRD-PARTY-NOTICES.txt`. con-leche's pin data (its four pin files) are tables of the assembly,
`checker/asm/pn_data.s`; the maker compares their bytes with a recorded sha256 (`checker/maker/PIN-DATA.tsv`). The exporter that wrote the export is derived from Lean's
own (Apache License 2.0).

<<LICENCE OF THIS WORK: to be stated here and in a LICENSE file before publication>>
