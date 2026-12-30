# Multithreaded Doppio

**This is a fork of [Doppio](https://github.com/leanprover/doppio), the Lean proof checker whose own machine code comes
with a Lean proof. It adds a parallel version of the checker, `doppio-par`, that is still verified against
[con-leche](https://github.com/leanprover/con-leche), down to the bytes of the program.** Like Doppio, it is an
experimental research preview.

Doppio checks a file of Lean proofs one declaration after another, on one thread. Here several workers, each a
single-threaded Doppio, go through the same file. Each checks its own part of the declarations in full, and writes down
most of what comes before that part unchecked. If every worker says yes and the parts leave nothing out, the whole file
is right.

| Program | What it is | Status |
|---|---|---|
| `checker/bin/doppio` | the original checker, unchanged | **verified in Lean** by Doppio's own proof; everything below the line is about it |
| `checker/par/bin/doppio-par` | the parallel checker: one assembly program that parses the file and forks its workers | **verified in Lean**, given a description of Linux whose review is still open (see below) |
| `arm/bin/doppio-arm` | the original checker, translated to ARM (AArch64); one thread | **verified in Lean**; so far run only under an emulator |

## Try the parallel checker

You need x86-64 Linux, `python3`, `llvm-objdump`, and `as`, `ld` and `objcopy` from the GNU binutils.

```
bash checker/par/build.sh                      # a few seconds
sha256sum checker/par/bin/doppio-par           # compare it with the SHA-256 below
checker/par/bin/doppio-par FILE [--jobs N]     # N workers at most, from 1 to 16; 4 if not given
```

FILE is an export as `leanexport` writes it. The answers and exit statuses are those of Doppio ("Use it", below): 0 means
accepted. It needs about twice the memory of Doppio.

How many times as fast `doppio-par` is with 4 workers, in wall time, on three libraries that come with Lean:

| Compared with | `Init` | `Std` | `Lean` |
|---|---|---|---|
| Doppio | 1.7x | 1.7x | 1.6x |
| Lean's official kernel (`leanchecker --from-export`, Lean 4.37.0) | 38x | 43x | 40x |

Medians on one 4-processor cloud machine, 2026-12-30. The second row depends much on the version of Lean and on the
machine: against Lean 4.38.0-rc1 it was about 25x on `Init` (one run of the kernel). Mathlib is not measured.
[`checker/par/README.md`](checker/par/README.md) has more on speed and memory.

## What is proved

**`doppio-par`.** Every run comes to its exit, and exits with 0 only for a file that con-leche accepts:
`doppio_par_sound` in [`par/DoppioParTheorem/Headline.lean`](par/DoppioParTheorem/Headline.lean). The theorem is about the
file with this SHA-256 and no other:

```
3af8d781225aa0dab7e2d8a29b490901afe7207aa6539c16a052421c7e8e7b12
```

`build.sh` makes this very file with binutils 2.42. Another version may give other bytes; the theorem then says nothing
about your file.

**`doppio-arm`.** The same, for a translation of the checker's assembly by a program written in Lean:
`doppio_arm_sound` in [`arm/release/X86ArmTheorem/Final.lean`](arm/release/X86ArmTheorem/Final.lean), about the file with
the SHA-256 `105c20dc77386869042ccac8e9c55ed018a51e3e53a44c1ffd850c4ea1b1eea8`.

Both proofs contain Doppio's own proof, use the axioms `propext`, `Classical.choice` and `Quot.sound` and no other, and
have no `sorry`.

**What is taken for granted, and what is not done:**

- Both take for granted what Doppio's theorem does ("What you trust", below); for ARM, a description of that processor
  and of Linux on it in the place of the x86-64 one.
- `doppio-par` also takes for granted a description of three more Linux calls: starting a process, waiting for it, and
  ending it with its parent. That description, [`par/DoppioParOs/Contract.lean`](par/DoppioParOs/Contract.lean), **is a
  draft whose review is still open**. If it is wrong about Linux, the theorem may not hold of a real run.
- Only Lean's own kernel has checked these two proofs. The original's `check.sh` also gives its proof to con-leche and to
  Doppio; nothing does that yet for these two.
- `doppio-arm` has not been run on a real ARM machine.

To have Lean check the proofs on your machine, after building the programs (`arm/build.sh` for ARM):
`bash checker/par/layer.sh --theorem` and `bash arm/kernel.sh --release`. Each took 6 to 7 hours from nothing on 4
processors, with 16 GB of memory and a large swap file.

## Where to read more

| Path | What |
|---|---|
| [`checker/par/`](checker/par/README.md) | the parallel checker: how it works, its assembly, speed and tests |
| `par/` | its proof in Lean |
| [`PLAN-parallel.md`](PLAN-parallel.md) | how it was designed and proved, step by step |
| [`arm/`](arm/README.md) | the version for ARM: the translator, its proof and tests |
| `README.md` below the line, `VERIFY.md`, `REPRODUCE.md`, `PROOFS.md`, `check.sh` | from the original Doppio, unchanged, and about `checker/bin/doppio` only |

What this fork adds has the licence of Doppio, the Apache License, Version 2.0.

---

*From here on, this is the README of the original Doppio.*

# Doppio: con-leche in neurocompiled x86-64 assembly

Doppio is an experimental, unsupported research preview.

Doppio is a program that checks Lean proofs, and its own machine code comes with a Lean proof: **when Doppio says yes
to a file, the theorems and definitions in it have a model in every set theory, and none of them proves `False`.**

Why that matters: a checked proof is as good as the program that checked it.
[con-leche](https://github.com/leanprover/con-leche) is a proof checker written in Lean, with a Lean proof that what
it accepts has such a model, and so no contradiction. But a Lean program has to be compiled before it runs, and the
compiler and the runtime are not part of that proof. Doppio carries the guarantee to the end: its theorem is about the
bytes of the finished program file.

An example. Lean can write a theorem, with everything it rests on, into a file for proof checkers, an *export*. Take
these two lines as `Example.lean` in a Lean project with the Lean version of this repository's `lean-toolchain`;
`doppio` below is `checker/bin/doppio`.

```
theorem two : 1 + 1 = 2 := rfl
theorem hole : 1 + 1 = 3 := sorry
```

```
lake build Example && lake env leanexport Example -- two > two.ndjson && doppio two.ndjson
lake build Example && lake env leanexport Example -- hole > hole.ndjson && doppio hole.ndjson
```

The first line prints `verdict 0` and ends with the exit status 0: Doppio's yes. The second prints `verdict 2`: not
accepted. (The answer is about the export: `hole` is not in `two.ndjson`. So spell the name right: for one that does
not exist, `leanexport` prints an error and still exits with 0, and Doppio says yes to the nearly empty file.)

Doppio checks by con-leche's rules, with an algorithm of its own. It is assembly and nothing else. "Neurocompiled" means
that AI agents wrote it directly, with no compiler in between, down to the first instructions of the process. They
also designed the algorithm and wrote the tests and the proofs, these in part after the proofs of con-leche and
con-ron ("Licences"); a human started and steered the work.

## Mathlib benchmark

This release accepted the [Lean Kernel Arena’s Mathlib export](https://arena.lean-lang.org/test/mathlib/) for Lean 4.38.0-rc1. It executed
99,098,273,699 user-space instructions, took 55.76 seconds, and reached 10.65 GiB of peak resident memory.
The run started at 12:56:59 UTC on December 24, 2026, on an EC2 `r7a.2xlarge` instance running Amazon Linux 2023.
We kept one AMD EPYC 9R14 vCPU online and warmed the input file cache before timing the checker.

## What is guaranteed

There is one theorem to read, `Doppio.sound` in `Doppio/Headline.lean`. It is about one file, `checker/bin/doppio`,
named by its SHA-256, which stands in the Lean text of the theorem below (`sha256sum checker/bin/doppio` prints it).
In words:

> **Every run ends,** as long as Linux answers its system calls and nothing, a signal for example, stops the process.
> **And if it ends with the exit status 0,** then Doppio has read the file on its command line to the end, and:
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
is not Lean's own. (Lean's own are accepted: `propext`, `Classical.choice`, `Quot.sound` and three about compiled code
that earlier versions of Lean had. `native_decide` adds others, and a file with one of those is not accepted.) This
follows from line 1; that the status is then 2 is what our tests show. Lean's library declares the axiom behind
`sorry`, `sorryAx`, so the export of a whole module contains it even when nothing uses it. Doppio allows it, with
whatever type the file writes for it, as long as nothing in the file uses it. Lines 2 and 3 are about every other
constant (`constantsOf` in the Lean text below).

In Lean, the theorem and the definition `Doppio.Soundness` (`Doppio/Headline/Statement.lean`):

```lean
theorem sound (h64 : System.Platform.numBits = 64) : Soundness binary 0xad803a392c206e5ace44983dac0fac5e2b6b59371b280e47b41e69c58fa17bfa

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
arguments and bytes) there is a state that fits our description of how Linux starts the program; so the rest is not an
empty statement. "Every run" (`Eventually`) means every answer that Linux may give, a short read or an error at any
point, and every value that the processor leaves undefined.

The proof is written in Lean. Lake fetches Kraken and con-leche at the upstream commits pinned in
`lake-manifest.json`. The proof uses the axioms
`propext`, `Quot.sound` and `Classical.choice` and no other.

## What you trust

Not the proof: Lean checked it. What is left is whether the statement says what you think, and whether your computer
behaves as it assumes.

| You trust that | Read it in | What speaks for it |
|---|---|---|
| the processor does with an instruction what our description says | [Kraken](https://github.com/AeneasVerif/kraken), a public Lean model of x86-64; our decoder, `Doppio/Bytes/Decode.lean`, a short file; a line of ours for the conditional jump, in `Doppio/Headline/Process.lean` | every instruction form of the binary but `syscall` was tested on a processor, the decoder against an assembler (`checker/forms/README.md`) |
| the processor runs the bytes of the file | `fetch` in `Doppio/Headline/Process.lean` | the program file asks Linux to map its code without permission to write: a write there would end the process, which is not a yes. Our description leaves that permission out; it takes every instruction from the file |
| Linux does what we say at the system calls that Doppio makes: `openat`, `read`, `mmap`, `madvise`, `write`, `exit_group` | `Doppio/Start/Os.lean`, `Doppio/Start/CommandLine.lean`; their numbers and registers: `syscall` in `Doppio/Headline/Process.lean` | tests of the binary on Linux (`checker/start-tests/README.md`) |
| `read` hands over the bytes of your file | no Lean statement says it | Linux does. A tracer or a filter in between can break this: it can answer the first `read` with 0, and Doppio accepts an empty input; it can lie about new memory, or write into the process. One that only refuses calls does no harm |
| nobody else changes the memory of the process | `step` in `Doppio/Headline/Process.lean` | the memory is private, and Doppio starts no thread. Not in our description are page permissions, signal handlers and the alignment-check flag: a forbidden access ends the process, which is not a yes, and Linux starts every program without handlers and with the flag off |
| Linux starts the process in the state we describe | `Entry` in the same file, `ArgsAt` in `Doppio/Start/CommandLine.lean` | in every start on Linux that we traced each condition held. If the arguments nearly fill the stack that Linux allows, Linux can end the process when Doppio stores its first bytes there; that is not a yes |
| the file you run is the file of the theorem | `Doppio/Headline/File.lean`, `Doppio/Bytes/Sha256.lean`, two short files | `check.sh` puts the SHA-256 of the file on your disk into the statement, and fails if the theorem is about another one; that names one file as long as nobody can make two with one SHA-256 |
| the conclusion means what you think | con-leche: `ConLeche/Frontend/ExportC.lean` (the parser), `ConLeche/IsModel.lean`, `ConLeche/SetTheory/` | line 2 is the conclusion of con-leche's own main theorem, word for word; line 3 is ours, in con-leche's terms |
| a set theory exists: Zermelo-Fraenkel with an endless chain of universes | con-leche: `ConLeche/SetTheory/` | it is believed, and no proof in Lean can show it; con-leche's theorem needs it too |
| Lean's kernel is right about the proof | the kernel, and the three axioms `propext`, `Quot.sound` and `Classical.choice` | `check.sh` gives the proof to con-leche too, and to Doppio: two voices more, neither of them needed |

You need not trust, or read, the assembly, the assembler, the linker, the algorithm, the tool that reads the assembly
into Lean, or any lemma.

## Limits

**None of these makes a yes wrong.**

*For you to look at:*

- **Which theorems are in the file.** Accepted means that they are right, not that they are the ones you want. Look up
  the theorem you care about and the definitions it uses; no checker can do that for you. con-leche can compare it
  with a statement of yours (`VERIFY.md`, "By hand"). Make sure, too, that the export went well (see the example
  above): a yes to a file that declares less than you wanted is true, but about less.
- **Which bytes Doppio got.** If another program changes the file while Doppio reads it, the yes is about the bytes that
  Doppio read.
- **Lean has to be a 64-bit program.** This is about the Lean that reads the theorem; Doppio itself runs no Lean. It is
  the theorem's one premise, `h64`, and true of Lean on 64-bit systems (`#eval System.Platform.numBits`). con-leche's
  parser counts bytes with a machine word.

*What can cost an answer.* What can go into a run is bounded: the tables that Doppio works in get their sizes when it
starts. These are the kinds of limits that we know, and what happens at each. A large library such as Mathlib stays
within all of them.

- **What Doppio does not support** (status 2, declined). A file that uses `sorry` or an axiom that is not Lean's own;
  an operation on natural numbers such as a left shift or a bitwise `and`, when the file does not also hold the other
  operations that con-leche checks it against (con-leche declines it, too); and a computation with very long numbers:
  many operations have a largest size, and Mathlib stays below these sizes. (A power with a very large exponent, and a
  left shift, a sum, a product or a successor whose result would be longer than con-leche allows, can be rejected,
  status 1; con-leche then rejects them too.)
- **An export that another program wrote.** `leanexport` numbers the names, universe levels and expressions of an
  export one after the other, and defines `Char.ofNat` before the first use of a string. Doppio reads other orders,
  spellings and blanks as well, but not every one. A string before `Char.ofNat`, or a very long number where the
  format has a short one, is declined (status 2); an empty line is rejected (status 1), as con-leche rejects it.
- **Too many terms or declarations** (status 3, "no claim", or status 2). The different terms, names and texts of a
  file, its declarations, and the terms of a single declaration have to fit into tables, and a single string has a
  largest size, too. When one of these tables is full, Doppio ends with the status 3; when the file has more
  expressions than Doppio can number, it declines the file, status 2. The same holds for the memory that one
  declaration needs while it is checked: when it runs out, the status is 3, and a larger `N` can help ("Use it"). In a
  proof that a program built, a variable can also be used too many binders away from the place where it is bound; the
  status is then 3, too.
- **A computation can be too deep** (status 3). Steps that wait for one another, each inside the one before, are kept
  on a stack of a fixed size. When it is full, Doppio ends with the status 3.
- **A run can take longer than anyone can wait** (no answer and no status). That every run ends is proved; how long it
  takes, and with how much memory, is not. Doppio keeps the results that it has found, as long as there is room. A
  result for which there is none has to be found again each time it is needed, and that can double the work at every
  further step. A small file is normally answered at once; but we know small, correct files, made for the purpose, on
  which Doppio had no answer when we stopped it. A yes on such a file is as good as any other; it can be late, or never
  come. Stopping such a run loses nothing but the answer.
- **A process can be stopped, or wait.** "Every run ends" holds as long as Linux answers and nothing stops the
  process. It can wait for ever, on a pipe nobody writes to or on a terminal. A signal can end it: from outside, for
  lack of memory, or from its own `write` when nobody reads its output.

Nearly every correct file that we tried gets a yes, Mathlib and Doppio's own proof among them. On the [Lean Kernel
Arena](https://arena.lean-lang.org), a public collection of tests for proof checkers, Doppio gives no wrong answer. We
know no file that con-leche accepts and Doppio rejects (status 1): where Doppio gives up, it says so with the status 2
or 3, or it runs on without an answer. This paragraph says what we saw when we tried. What is proved is the meaning of
the status 0 ("What is guaranteed").

## Use it

```
checker/bin/doppio FILE [--work-gib N]
```

FILE is an export as `leanexport` writes it, a program that comes with Lean; the format is that of the project
`lean4export`, and Doppio does not look at its version number. FILE may be a pipe. Doppio runs on x86-64 Linux, on one
thread.

| Exit status | What the program means by it |
|---:|---|
| 0 | accepted: the theorem applies |
| 1 | rejected: a declaration is wrong, or the file is not an export (one exception, very large numbers: "Limits") |
| 2 | declined: the file uses something Doppio does not support, such as `sorry` or a very long number, or has more expressions than Doppio can number |
| 3 | no claim: a table or a buffer ran full, or a term is beyond what Doppio's layout can hold |
| 125 | no verdict: the command line, the file, its size or the memory was not in order |

`--work-gib N` says how many GiB of address space Doppio reserves, once for the file and once for its tables. It uses
only what it touches. Leave the option out at first: the value that Doppio then takes is right for nearly every file,
Mathlib among them. No value of N makes a yes wrong; another one can only give an answer where there was none, or cost
one.

| What happened | What another N does |
|---|---|
| status 125, and FILE is a large file | N has to be larger than the size of FILE in GiB. A file of N GiB or more is never checked in part |
| status 125, "cannot map memory" | the system did not grant the address space, a little more than 2 N GiB: take a smaller N, or lift the limit (`ulimit -v`) |
| status 3 | a larger N can help, up to the largest that `checker/start/README.md` advises. For some files no N gives an answer |

Two kinds of values are to be avoided: with a very small N the tables do not fit, and no file gets a yes; with a very
large one Doppio never empties its tables, needs much more memory, and a file that fills a table may get no claim.
`checker/start/README.md` names the values, the usual one among them.

## Check it yourself

```
./check.sh
```

builds every proof from nothing, shows you the statement, with the SHA-256 of the file on your disk in it, and its
axioms, and has con-leche and Doppio check the proof. It is a long build and wants a large machine: `VERIFY.md` says
what each step shows and what it needs.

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

## Layout

| Path | What |
|---|---|
| `Doppio/Headline.lean`, `Doppio/Headline/` | the theorem, the definitions it names, and the proof that joins the parts |
| `Doppio/Start/` | the description of the system calls, and the proof of the start of the process |
| `Doppio/Safe/`, `Doppio/Headline/Safe.lean`, `Doppio/Headline/Safety.lean` | one more theorem, `Doppio.safe`, with its statement and its proof; `check.sh` checks it too (`VERIFY.md`, "One more theorem") |
| `Doppio/Bytes/` | the decoder, SHA-256, the bytes of the binary as Lean data, and the proof that they are the program |
| `ConLecheX86/`, `X86WP/`, `PROOFS.md` | the proof of the checker, its rules for reasoning about x86-64 code, and a guide to it |
| `ConLecheStatement/`, `ConLecheX86Text/`, `AsmRead/` | what the proof of the checker states, the assembly as a Lean object, and the reader that makes it |
| `text/` | the checker's built-in tables; assembly of earlier stages, whose lemmas the proof carries over where a function stayed the same |
| `checker/asm/`, `checker/start/` | the assembly: the checker, most of its files with one function each, and the start of the process |
| `checker/bin/` | the binary |
| `lakefile.toml`, `lake-manifest.json` | the pinned versions of Kraken (instruction semantics) and con-leche (reference checker) |
| `checker/build-start.sh`, `checker/maker/` | the script that assembles and links the binary again |
| `check.sh`, `check.conf`, `VERIFY.md`, `tools/check-planted/` | the check, and the test of `check.sh` itself |
| `LICENSE` | the licence of this work: the Apache License, Version 2.0 |
| `THIRD-PARTY-NOTICES.md`, `LICENSES/` | what comes from other projects, and their licences |

## Licences

Doppio is licensed under the Apache License, Version 2.0; the file `LICENSE` holds its text.

Doppio stands on the work of others. The proof of the checker is in part derived from the proofs of con-leche and of
[con-ron](https://github.com/leanprover/con-ron), con-leche in Rust with its own proofs (both Apache License 2.0): in
many places it restates their definitions and proofs, changed, for terms that lie in the program's memory. A few files
hold text of [con-agua](https://github.com/leanprover/con-agua) (Apache License 2.0). con-leche's tables of built-in
definitions are part of the assembly. Lake fetches the original con-leche and Kraken libraries. Eight Doppio files
incorporate parts of Kraken’s MIT-licensed source.
`THIRD-PARTY-NOTICES.md` names every project and the files, as far as we found them.
