# Leap: con-leche in neurocompiled x86-64 assembly

by Daejun Park, Soonho Kong, Leo de Moura, and Marc Brooker

Leap is a program that checks Lean proofs, and its own machine code comes with a Lean proof: **when Leap says yes to a
file, the theorems and definitions in it have a model in every set theory, and none of them proves `False`.**

Why that matters: a checked proof is as good as the program that checked it.
[con-leche](https://github.com/leanprover/con-leche) is a proof checker written in Lean, with a Lean proof that what
it accepts has such a model, and so no contradiction. But a Lean program has to be compiled before it runs, and the
compiler and the runtime are not part of that proof. Leap carries the guarantee to the end: its theorem is about the
bytes of the finished program file.

An example. Lean can write a theorem, with everything it rests on, into a file for proof checkers, an *export*. Take
these two lines as `Example.lean` in a Lean 4.37.0 project; `leap` below is `checker/bin/leap` of this repository.

```
theorem two : 1 + 1 = 2 := rfl
theorem hole : 1 + 1 = 3 := sorry
```

```
lake build Example && lake env leanexport Example -- two > two.ndjson && leap two.ndjson
lake build Example && lake env leanexport Example -- hole > hole.ndjson && leap hole.ndjson
```

The first line prints `verdict 0` and ends with the exit status 0: Leap's yes. The second prints `verdict 2`: not
accepted. (The answer is about the export: `hole` is not in `two.ndjson`. So spell the name right: for one that does
not exist, `leanexport` prints an error and still exits with 0, and Leap says yes to the nearly empty file.)

Leap checks by con-leche's rules, with an algorithm of its own. It is assembly and nothing else. "Neurocompiled" means
that AI agents wrote it directly, with no compiler in between, down to the first instructions of the process. They
also designed the algorithm and wrote the tests and the proofs, these in part after the proofs of con-leche and
con-ron ("Licences"); a human started and steered the work. ([con-agua](https://github.com/leanprover/con-agua) is
con-leche in x86-64 assembly too; there the assembly is the output of a verified compiler.)

## What is guaranteed

There is one theorem to read, `Leap.sound` in `Leap/Headline.lean`. It is about one file, `checker/bin/leap`, with the
SHA-256 `d59751742680a103be11f3cf18caf96f8db45ac655ac9820aaff255b9615757d`. In words:

> **Every run ends,** as long as Linux answers its system calls and nothing, a signal for example, stops the process.
> **And if it ends with the exit status 0,** then Leap has read the file on its command line to the end, and:
>
> 1. con-leche accepts it: its parser reads those bytes as a list of declarations, and its checking function accepts
>    the list, together with con-leche's own built-in definitions;
>
> and, in every set theory (see "What you trust"):
>
> 2. the declarations have a model: there is a set for each of their constants (an unused `sorryAx` apart, see below),
>    such that each constant is a member of what its type denotes, each definition is what its value denotes, and each
>    recursor computes by its rules;
> 3. none of these constants has the type `False` or the type `Empty`.

A model is the usual way to show that there is no contradiction: in a model `False` is the empty set, so nothing can
prove it. If you do not know con-leche you can skip line 1: lines 2 and 3 need its parser and its definition of a
model, not its checker. But line 1 says more: it also rules out `sorry` (next paragraph) and names that are not
declared. Its checking function is con-leche's plain one; con-leche's program runs a faster form, with theorems of its
own.

**What about `sorry` and axioms?** A file that uses `sorry` anywhere is never accepted, nor is one with an axiom that
is not Lean's own. (Lean's own are accepted: `propext`, `Classical.choice`, `Quot.sound` and three about compiled
code. `native_decide` adds others.) This follows from line 1; that the status is then 2 is what our tests show. Lean's
library declares the axiom behind `sorry`, `sorryAx`, so the export of a whole module contains it even when nothing
uses it. That unused declaration alone does not make Leap refuse the file, whatever type the file writes for it; any
declaration that mentions it does. Lines 2 and 3 are about every other constant (`constantsOf` in the Lean text
below).

In Lean, the theorem and the definition `Leap.Soundness` (`Leap/Headline/Statement.lean`):

```lean
theorem sound (h64 : System.Platform.numBits = 64) : Soundness binary 0xd59751742680a103be11f3cf18caf96f8db45ac655ac9820aaff255b9615757d

def Soundness (f : File) (digest : Nat) : Prop :=
  f.sha256 = digest ∧
  (∀ args : List (List UInt8),
    (∀ a ∈ args, 0 ∉ a) → args.length < 2 ^ 32 → (args.map List.length).sum < 2 ^ 32 →
    ∃ p, Entry f args p) ∧
  (∀ (args : List (List UInt8)) (p : Proc), Entry f args p →
    Eventually (step f)
      (fun q => ∃ status, Exits f q status ∧
        (status = 0 → ∃ name fd b,
          fileArg (args.drop 1) = some name ∧ q.input = some ⟨name, fd, b, true⟩ ∧
          ∃ r, parseChunks [b] = .ok r ∧
            (∃ pre env, Frontend.builtinPreludeE = .ok pre ∧
              checkDeclsPure .verified (pureOps .verified) natOpPinSets
                (Frontend.preparePrelude pre r.decls).toList = .ok env) ∧
            ∀ (V : Type w) [SetTheory V],
              (∃ model, IsModel V model (· ∈ constantsOf r.decls.toList)) ∧
              ∀ c ∈ constantsOf r.decls.toList, c.type ≠ .const falseName [] ∧ c.type ≠ .const emptyName []))
      p)
```

The part with `∃ p, Entry` says that for every command line (no zero byte inside an argument, fewer than 2^32
arguments and bytes) there is a state that fits our description of how Linux starts the program; so the rest is not
about nothing. "Every run" (`Eventually`) means every answer that Linux may give, a short read or an error at any
point, and every value that the processor leaves undefined.

All of the proof is Lean source: this repository, with a copy of Kraken (below) in `kraken/`, and con-leche, which
Lake fetches at a fixed commit. Both are as their authors publish them. It uses the axioms `propext`, `Quot.sound` and
`Classical.choice` and no other.

## What you trust

Not the proof: Lean checked it. What is left is whether the statement says what you think, and whether your computer
behaves as it assumes.

| You trust that | Read it in | What speaks for it |
|---|---|---|
| the processor does with an instruction what our description says | [Kraken](https://github.com/AeneasVerif/kraken), a public Lean model of x86-64; our decoder, `Leap/Bytes/Decode.lean`, about 210 lines without comments; one line of ours for the conditional jump, in `Leap/Headline/Process.lean` | every instruction form of the binary but `syscall` was tested on a processor, the decoder against an assembler (`checker/forms/README.md`) |
| the processor runs the bytes of the file | `fetch` in `Leap/Headline/Process.lean` | Linux maps the code without permission to write. Our description leaves that out, and Leap never tries: it writes only to memory of its own (the additional theorem, below) |
| Linux does what we say at six system calls: `openat`, `read`, `mmap`, `madvise`, `write`, `exit_group` | `Leap/Start/Os.lean`, `Leap/Start/CommandLine.lean` | tests of the binary on Linux (`checker/start-tests/README.md`) |
| `read` hands over the bytes of your file | no Lean statement says it | Linux does, unless a tracer or a filter answers in its place: with 0 for the first `read`, Leap accepts an empty input; one that lies about new memory, or writes into the process, breaks what we assume; one that only refuses calls does no harm |
| nobody else changes the memory of the process | `step` in `Leap/Headline/Process.lean` | the memory is private, and Leap starts no thread. Not in our description are page permissions, signal handlers and the alignment-check flag: a forbidden access ends the process, which is not a yes, and Linux starts every program without handlers and with the flag off |
| Linux starts the process in the state we describe | `Entry` in the same file, `ArgsAt` in `Leap/Start/CommandLine.lean` | in 2,927 starts on Linux every condition held. If the arguments nearly fill the stack that Linux allows (11,000 of them, with `ulimit -s` at 108 KB), Linux can end the process when Leap stores its first 8 bytes there; that is not a yes |
| the file you run is the file of the theorem | `Leap/Headline/File.lean`, `Leap/Bytes/Sha256.lean`, about 160 lines without comments | `check.sh` puts the SHA-256 of the file on your disk into the statement; that names one file as long as nobody can make two with one SHA-256 |
| the conclusion means what you think | con-leche: `ConLeche/Frontend/ExportC.lean` (the parser), `ConLeche/IsModel.lean`, `ConLeche/SetTheory/` | line 2 is the conclusion of con-leche's own main theorem, word for word; line 3 is ours, in con-leche's terms |
| a set theory exists: Zermelo-Fraenkel with an endless chain of universes | the same | it is believed, and no proof in Lean can show it; con-leche's theorem needs it too |
| Lean's kernel is right about the proof | the kernel, and the three axioms | `check.sh` gives the proof to con-leche too, and to Leap: one voice more, not needed |

You need not trust, or read, the assembly, the assembler, the linker, the algorithm, the tool that reads the assembly
into Lean, or any lemma.

## Limits

**None of these makes a yes wrong.**

*For you to look at:*

- **Which theorems are in the file.** Accepted means that they are right, not that they are the ones you want. Look up
  the theorem you care about and the definitions it uses; no checker can do that for you. con-leche can compare it
  with a statement of yours (`VERIFY.md`, "By hand"). Make sure, too, that the export went well (see the example
  above): a yes to a file that declares less than you wanted is true, but about less.
- **Which bytes Leap got.** If another program changes the file while Leap reads it, the yes is about the bytes that
  Leap read.
- **Lean has to be a 64-bit program.** This is about the Lean that reads the theorem; Leap itself runs no Lean. It is
  the theorem's one premise, `h64`, and true of Lean on 64-bit systems (`#eval System.Platform.numBits`). con-leche's
  parser counts bytes with a machine word; a 32-bit Lean would refuse a file of 4 GiB.

*What can cost an answer:*

- **A correct file can be refused.** Nearly every correct file that we tried gets a yes: Leap's own proof (an export
  of 9.0 GB), Mathlib, 263 of the 264 valid tests of the [Lean Kernel Arena](https://arena.lean-lang.org), a public
  collection of tests for proof checkers (the last one, `cedar`, it declines, as con-leche does: the file has an axiom
  added by `native_decide`), and 404 of the 407 valid test files of con-leche. Of these it declines the other three, for
  example an accepted file whose entries are numbered anew in steps of 10^15: Leap has no room for such numbers. That
  correct files are accepted is what we saw, not what is proved: of the answers, the theorem speaks of the status 0
  only.
- **A run can take long.** On Mathlib, the largest test of the arena, Leap says yes after about 85 seconds on one
  thread, and uses 10.9 GiB of memory at its peak (AMD EPYC 9R14; 22 December 2026, the arena at its commit
  `0fdb04b7`). That every run ends is proved; how long it takes, and with how much memory, is not. Some small files
  are slow: each further level of sharing or nesting can multiply the time, eleven to twelve times in the worst case
  we know. On a valid file of 2,411 bytes (con-leche accepts it) Leap had no answer in 45 minutes.
- **One declaration can be too large.** Leap holds the terms of one declaration in tables of a fixed size, and
  between the place where a variable is bound and a place where it is used at most 65,535 others can be bound. Mathlib
  stays below that, and so does every proof that we wrote in plain Lean with its default settings. A proof built by a
  program can go beyond: a chain of `have` steps, all used at the end, is accepted with 65,534 steps (two more
  variables stand in front of them) and not with 65,535, though Lean's kernel accepts it. (Written in plain Lean, such
  a chain ends at about 11,600 steps: there Lean itself stops.) Leap then ends with the status 3, "no claim".
- **A process can be stopped, or wait.** "Every run ends" holds as long as Linux answers and nothing stops the
  process. It can wait for ever, on a pipe nobody writes to or on a terminal. A signal can end it: from outside, for
  lack of memory, or from its own `write` when nobody reads its output.

## Use it

```
checker/bin/leap FILE [--work-gib N]
```

FILE is an export in the format of `lean4export`, version 3.1.0 or 3.2.0; `leanexport` of Lean 4.37.0 writes 3.1.0,
and Leap does not look at the number. FILE may be a pipe. Leap runs on x86-64 Linux, on one thread.

| Exit status | What the program means by it |
|---:|---|
| 0 | accepted: the theorem applies |
| 1 | rejected: a declaration is wrong, or the file is not an export |
| 2 | declined: the file uses something Leap does not support, such as `sorry`, or has more expressions than Leap can number with this N |
| 3 | no claim: a table or a buffer ran full, or a term is beyond what Leap's layout can hold |
| 125 | no verdict: the command line, the file, its size or the memory was not in order |

`--work-gib N` says how many GiB of address space Leap reserves, once for the file and once for its tables; it uses
only what it touches. Without the option N is 21, which is right for a file below 21 GiB with at most 134 million
expressions. For more expressions take 26 or more: below that Leap declines the file. Take 26, too, if a file with
several GB of text in its strings ends with the status 3. N goes from 14, below which the tables do not fit and Leap
ends with the status 3, to 263: from 264 on Leap never empties its tables, and a very large file may get no
answer. A file of N GiB or more ends with the status 125, never with a part of it checked.

## Check it yourself

```
./check.sh
```

builds every proof from nothing, shows you the statement, with the SHA-256 of the file on your disk in it, and its
axioms, and has con-leche and Leap check the proof. It took 84 minutes on a machine with 192 hardware threads, beside
other work. `VERIFY.md` says what each step shows and what it needs.

## How the proof goes

Four parts, each a Lean theorem of its own.

1. **The checker,** nearly all of the proof. Two routines, `cl_parse`, which reads the input, and `cl_fold`, which
   checks one declaration after the other, return on every path, touch only the memory they are given, and accept only
   if con-leche's checking function accepts the same input.
2. **The start of the process.** From the state that Linux leaves, the start code reads the command line, reads the
   file to its end, calls the two routines, and exits with their answer.
3. **The bytes.** Parts 1 and 2 are about assembly programs; the bytes of the binary, decoded, are those programs.
4. **The model.** con-leche proves that what its checking function accepts has a model; this is carried over to the
   declarations of the file.

## An additional theorem: what the process touches

Beside the main theorem there is one more, smaller theorem, `Leap.safe` in `Leap/Headline/Safe.lean`. It is about the
same file and the same runs, and says what the process touches on its way to the exit. Every byte it writes is memory
that it asked the operating system for itself, or one of the 8 bytes below the stack pointer it started with. Every
byte it reads is one of those, a byte of the program file itself, or a byte of its command line. What it prints are
bytes of the program file, to the standard output or the standard error, and the name of the file it opens is taken
from its command line. So no input can make Leap read or change memory that is not its own. The statement is
`Leap.Safety` in `Leap/Headline/Safety.lean`. Like the main theorem it speaks of our description of the processor and
of Linux, has the same premise (a 64-bit Lean), and it gives no bound on time or memory. `check.sh` checks it together
with the main theorem.

## Layout

| Path | What |
|---|---|
| `Leap/Headline.lean`, `Leap/Headline/` | the theorem, the definitions it names, and the proof that joins the parts |
| `Leap/Start/` | the description of the system calls, and the proof of the start of the process |
| `Leap/Safe/` | the proof of the additional theorem |
| `Leap/Bytes/` | the decoder, SHA-256, the bytes of the binary as Lean data, and the proof that they are the program |
| `ConLecheX86/`, `X86WP/`, `PROOFS.md` | the proof of the checker, its rules for reasoning about x86-64 code, and a guide to it |
| `ConLecheStatement/`, `ConLecheX86Text/`, `AsmRead/` | what the proof of the checker states, the assembly as a Lean object, and the reader that makes it |
| `text/` | the checker's built-in tables; assembly of earlier stages, whose lemmas the proof carries over where a function stayed the same |
| `checker/asm/`, `checker/start/` | the assembly: the checker, one file per function, and the start of the process |
| `checker/bin/` | the binary |
| `kraken/` | the instruction semantics: a copy of Kraken's public commit `f354d1e3`, unchanged |
| `checker/build-start.sh`, `checker/maker/` | the script that assembles and links the binary again |
| `check.sh`, `check.conf`, `VERIFY.md`, `tools/check-planted/` | the check, and the test of the script that makes it |
| `THIRD-PARTY-NOTICES.md`, `LICENSES/` | what comes from other projects, and their licences |

## Licences

`<<LICENCE OF THIS WORK: to be stated here and in a LICENSE file before publication>>`

Leap stands on the work of others. The proof of the checker is in part derived from the proofs of con-leche and of
[con-ron](https://github.com/leanprover/con-ron), con-leche in Rust with its own proofs (both Apache License 2.0): in
many places it restates their definitions and proofs, changed, for terms that lie in the program's memory. con-leche's
tables of built-in definitions are part of the assembly. con-leche itself, which Lake fetches, and the copy of Kraken
(MIT) in `kraken/` are as their authors publish them; a few of our files hold parts of Kraken's text, some of it
changed. `THIRD-PARTY-NOTICES.md` names every project and the files, as far as we found them.
