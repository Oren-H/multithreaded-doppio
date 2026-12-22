# Leap: con-leche in neurocompiled x86-64 assembly

by Daejun Park, Soonho Kong, Leo de Moura, and Marc Brooker

Leap checks proofs of the Lean theorem prover. It reads an export (a file with a library's definitions and theorems
and their proofs, as the terms a kernel checks) and answers whether every declaration in it is correct. It does what
[con-leche](https://github.com/leanprover/con-leche), a checker written in Lean, does, as a new program with an
algorithm of its own.

The program is assembly and nothing else. "Neurocompiled" means that AI agents wrote the machine code directly, with
no compiler in between, the start of the process included. Lean then checked one theorem about the bytes of the
finished binary: **if a run of this file exits with the status 0, the declarations it read have a model in every set
theory, and no theorem among them has the type `False`.**

[con-agua](https://github.com/leanprover/con-agua) is con-leche in x86-64 assembly too; there the assembly is the
output of a verified compiler. Here AI agents designed the algorithm and wrote the assembly, the tests and the proofs;
a human started and steered the work; the Lean kernel checked the proofs.

## The theorem

There is one theorem to read, `Leap.sound` in `Leap/Headline.lean`. Its statement is one definition, `Leap.Soundness`
in `Leap/Headline/Statement.lean`. In words:

> The file `checker/bin/leap` is named by its bytes: their SHA-256 is
> `18f8a0cae7351e74e5b6744ef0838cc3a66738dc7f16bde618618b8f7e639059`.
>
> 1. For every command line (no zero byte inside an argument, fewer than 2^32 arguments and bytes) there is a state
>    that meets our description of how Linux starts a process of this file with that command line.
> 2. From every such state, every run of the file's bytes comes to the exit, provided that Linux answers each system
>    call and nothing ends the process from outside or by a signal. If the exit status is 0, then the process has
>    opened the FILE of its command line and has read it to its end; con-leche's parser reads the bytes it was given
>    as a list of declarations; con-leche's plain checking function accepts these declarations, at con-leche's own
>    built-in definitions; and in every set theory
>    - these declarations have a model: a set for each constant, such that every constant is a member of what its type
>      denotes, every definition is what its value denotes, and every recursor computes by its rules;
>    - none of the constants they declare has the type `False` or the type `Empty`.

A reader who does not want to read con-leche's checking function can skip that line and loses nothing of the rest: the
model and "no `False`" stand beside it. A reader who knows con-leche learns from it that the status 0 here means
acceptance by that function. The function also refuses files that a model alone does not exclude: those that use a
name they do not declare, that hide an unfinished proof in a definition, or (tried on an example) that declare a type
without the rule that says how to use it.

One name is not counted among the constants: `sorryAx`, Lean's axiom for unfinished proofs. A file that only declares
it is accepted; con-leche's checking function refuses every use of it.

```lean
theorem sound (h64 : System.Platform.numBits = 64) : Soundness binary 0x18f8a0cae7351e74e5b6744ef0838cc3a66738dc7f16bde618618b8f7e639059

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

Part 1 shows that starting states exist, so that part 2 does not speak of none; a small theorem beside it
(`Leap/Headline/Progress.lean`) shows that every step has an outcome. That some run ends with the status 0 is tested,
not proved. "Every run" means every value the processor's semantics leaves undefined and every answer the operating
system may give to a system call: a short read, an error, an end of the file at any point.

The proof is Lean source, all of it: this repository, with a copy of Kraken in `kraken/`, and con-leche, which Lake
fetches at a pinned
commit. It uses the axioms `propext`, `Quot.sound` and `Classical.choice` and no other. `check.sh` gives the whole
proof to two more checkers: con-leche, and Leap itself, the program it is about (`VERIFY.md`).

## What you trust

| You trust | Where to read it | What stands beside it |
|---|---|---|
| that the processor runs the bytes as the decoder and the instruction semantics say | the decoder, `Leap/Bytes/Decode.lean`, about 200 lines without comments; one line of our own for the conditional jump, in `Leap/Headline/Process.lean` (Kraken names jump targets by labels); [Kraken](https://github.com/AeneasVerif/kraken), a public Lean model of x86-64 | a test of every instruction form of the binary against a processor, and of the decoder against an assembler (`checker/forms/README.md`) |
| what Linux does at six system calls (`openat`, `read`, `mmap`, `madvise`, `write`, `exit_group`) | `Leap/Start/Os.lean`, `Leap/Start/CommandLine.lean` | tests of the binary on Linux (`checker/start-tests/README.md`) |
| that the bytes `read` hands over are those of FILE | Linux; no Lean statement says it | |
| that the processor takes its instructions from the file's bytes: Linux maps the code without permission to write | `fetch` in `Leap/Headline/Process.lean` | |
| the state in which it starts a process | `Entry` in `Leap/Headline/Process.lean`, `ArgsAt` in `Leap/Start/CommandLine.lean` | part 1 of the theorem: such a state exists. In 2,931 starts on Linux every condition held |
| that the file you run is the file of the theorem | `Leap/Headline/File.lean` and `Leap/Bytes/Sha256.lean`: the file's bytes, its headers, SHA-256, about 150 lines | `check.sh` puts the SHA-256 of the file on your disk into the statement; that this names one file rests on nobody being able to make two files with one SHA-256 |
| what the conclusion says: con-leche's parser, its definition of a model, its set theory | con-leche: `ConLeche/Frontend/ExportC.lean`, `ConLeche/IsModel.lean`, `ConLeche/SetTheory/` | the first half, the model, is the conclusion of con-leche's own main theorem, word for word; the second, no `False` and no `Empty`, is ours in con-leche's terms |
| the check of the proof | the Lean kernel and the three axioms | `check.sh` gives the same proof to con-leche and to Leap itself |

You do not have to trust, or read: the assembly, the assembler and the linker, the algorithm, the tool that reads the
assembly into Lean, or any lemma. They are steps of the proof, or do not enter it.

## Limits

- **One direction.** The theorem says what the status 0 means. It does not say that Leap accepts every correct file,
  and it says nothing about the other answers or about what is printed.
- **con-leche's checking function, not its program.** The line on con-leche speaks of its plain checking function,
  which is its specification. con-leche's program runs a faster form of it, and con-leche has theorems of its own
  about that program.
- **What the file holds is for you to look up.** A model of the declarations says nothing of which declarations they
  are. An empty file is accepted too. That the file holds the theorem you care about, over the definitions you expect,
  no checker of a single file can say.
- **The bytes the process read.** If another program changes the file while Leap reads it, the theorem speaks of the
  bytes Leap got.
- **The bytes are FILE's only if Linux itself answers.** A tracer or a filter can answer a system call without
  carrying it out. If it answers `read` with 0 at once, Leap takes the input for empty and exits with 0 on a bad file.
  The theorem holds then too, of the bytes Leap was handed; that they are the bytes of FILE is lost. A tracer that
  lies about new memory, or writes the memory of the process, breaks the contract itself. A filter that only refuses
  calls does no harm.
- **Other ends.** A real process can wait for ever, on a pipe nobody writes to or on a terminal. It can be ended by a
  signal: from outside, for lack of memory, or by its own `write` when nobody reads its output any more. None of these
  is an exit with the status 0.
- **What the semantics does not know.** It does not check an access against the permissions of its page, and it does
  not know the alignment-check flag, signal handlers or other threads. Linux starts every program with that flag off
  and without handlers, and nothing in the binary changes that. A forbidden access ends the process, which is not a
  status 0. The checker's routines also need that nobody else changes the input or the work region while they run:
  both lie in private memory that the program asked for itself, and it starts no thread and shares no memory.
- **Lean as a 64-bit program.** The theorem has one premise, `System.Platform.numBits = 64`, true of every Lean in use
  (`#eval System.Platform.numBits`). Con-leche's parser counts bytes with a machine word; a 32-bit Lean would refuse a
  file of 4 GiB.
- **A set theory.** The conclusion speaks of every set theory. That there is one (Zermelo-Fraenkel with an endless
  chain of universes) is believed, and no proof in Lean can show it. Con-leche's own theorem has the same premise.
- **No bound on time or memory.** That a run ends is proved; when, and with how much memory, is not. There are small
  files, valid ones among them, on which the time grows by a factor with every level of sharing or nesting in the
  file; on one of 2,411 bytes, which con-leche accepts in 0.05 seconds, Leap has had no answer in 40 minutes.
- **One very large declaration.** Leap keeps the parts of a declaration in tables with a fixed number of places; the
  one for lets, constants, projections and the like has 6,291,456 for a file below about 262 MB, 50.3 million from
  about 1 GB on. When one declaration fills it, Leap ends with the status 3. An ordinary proof can come to that: a
  theorem whose proof is a chain of `have` steps that are all used at the end is accepted with 3,542 steps and gets no
  claim from 3,543 on; con-leche accepts it in 1.3 seconds.

## Use it

```
checker/bin/leap FILE [--work-gib N]
```

FILE is an export in the format of `lean4export`, version 3.1.0 or 3.2.0 (`leanexport` in Lean's toolchain writes it;
the one of Lean 4.37.0 writes 3.1.0). Leap does not look at the version number that the file states. FILE may be a
pipe.

The theorem gives a meaning to the status 0 and to no other.

| Exit status | What the program means by it |
|---:|---|
| 0 | accepted: the theorem applies |
| 1 | rejected: a declaration is wrong, or the file is not an export |
| 2 | declined: the file uses something Leap does not support, or holds more expressions than Leap can number with this work region |
| 3 | no claim: a table or a buffer of Leap ran full while it worked, or a term is beyond what its layout can hold |
| 125 | the start of the process failed (the command line, the file, memory) |

`--work-gib N` (21 without the option) sets two sizes, each N GiB of address space of which a run uses what it
touches: the place for the input, so FILE must be smaller than N GiB (a larger one ends with 125, never with a part of
it checked), and the work region. N has to be 14 or more: with less, Leap reads the file and then ends with the status
3, whatever is in it. A file with more than 134 million expressions needs N from 26 on: below that Leap declines it. N
has to be 263 at most: from 264 on Leap never empties its tables, so that they have to hold the whole file and not one
declaration; a large file then ends with the status 3. Leap runs on one thread, on x86-64 Linux.

## Check it yourself

```
./check.sh
```

builds every proof from nothing, has Lean read the statement with the SHA-256 of the file on your disk in it, prints
the axioms, exports the theorem with everything it rests on, and has con-leche and Leap check that export; con-leche
also compares the theorem of the export with the statement. `VERIFY.md` says what each step establishes and what it
needs.

## How the proof goes

Four parts, each a Lean theorem of its own.

1. **The checker.** The two calls of the assembly (`cl_parse` reads the input, `cl_fold` checks it) return on every
   path, touch only the memory they are given, and answer ACCEPT only if con-leche's checking function accepts the
   same input, at con-leche's own built-in definitions. This is nearly all of the proof.
2. **The start of the process.** From the state the operating system leaves, the start code reads the command line,
   reads FILE to its end, makes the two calls with their conditions met, and exits with their answer.
3. **The bytes.** The loaded parts of the binary, decoded, are the programs of parts 1 and 2 at their addresses.
4. **The model.** con-leche proves that a list of declarations its checking function accepts has a model; this is
   carried over to the declarations of the file.

## Layout

| Path | What |
|---|---|
| `Leap/Headline.lean`, `Leap/Headline/` | the theorem, the definitions it names, and the proof that joins the parts |
| `Leap/Start/` | the contract of the system calls, and the proof of the start of the process |
| `Leap/Bytes/` | the decoder, SHA-256, the bytes of the binary as Lean data, and the proof that they are the program |
| `ConLecheX86/`, `X86WP/`, `PROOFS.md` | the proof of the checker, the rules it uses, and a guide to it |
| `ConLecheStatement/`, `ConLecheX86Text/`, `AsmRead/` | what the proof of the checker states, the assembly as a Lean object, and the reader that makes it |
| `text/` | single functions of older versions of the checker, about which lemmas of the proof are stated |
| `checker/asm/`, `checker/start/` | the assembly: the checker, one file per function, and the start of the process |
| `checker/bin/` | the binary |
| `kraken/`, `footing/` | the instruction semantics: a copy of Kraken's public commit; the change to one proof in it |
| `checker/build-start.sh`, `checker/maker/` | the script that assembles and links the binary again |
| `check.sh`, `check.conf`, `VERIFY.md`, `tools/check-planted/` | the check, and the test of the script that makes it |
| `THIRD-PARTY-NOTICES.md`, `LICENSES/` | what comes from other projects, and their licences |

## Licences

`<<LICENCE OF THIS WORK: to be stated here and in a LICENSE file before publication>>`
Kraken (MIT) and con-leche (Apache License 2.0) are used as their
authors publish them, Kraken with two lines of one proof replaced by three so that it builds under this Lean
(`kraken/5d7685b8-lean-4.37.0/ORIGIN`). con-leche's tables of pinned definitions are part
of the assembly. `THIRD-PARTY-NOTICES.md` has the details.
