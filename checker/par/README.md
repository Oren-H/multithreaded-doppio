# checker/par: check one file with several processes

**`doppio-par` is verified in Lean**, as the file with the SHA-256
`3af8d781225aa0dab7e2d8a29b490901afe7207aa6539c16a052421c7e8e7b12`: every run comes to its exit, and exits with 0 only for
a file that con-leche accepts. "What is proved, and what is taken for granted" below says it more exactly. `build.sh` makes
this very file with binutils 2.42; with another version the bytes can differ, so compare the SHA-256. The theorem says
nothing about a file with another one, `doppio-par-test` among them. `checker/bin/doppio` and its proof are unchanged;
everything new is in this folder and in `par/`.

    bash checker/par/build.sh                           once, a few seconds; makes checker/par/bin/doppio-par
    checker/par/bin/doppio-par FILE                     like doppio FILE, with up to 4 children
    checker/par/bin/doppio-par FILE --jobs 2            with at most 2; from 1 to 16
    checker/par/bin/doppio-par FILE --work-gib 16       see checker/start/README.md

It prints one line, `verdict <n>`, and exits with `<n>`, with the same meanings as `doppio`: 0 accepted, 1 rejected,
2 declined, 3 no claim, 125 no answer (the reason is on the standard error).

`--jobs` is 4 when it is not given, whatever the machine has: asking Linux for the number of processors would be one
more system call to trust. More than 4 gains little (see "Speed"). Every child needs memory of its own.

## The idea

A file of proofs is a list of declarations: definitions, theorems, inductive types. `doppio` goes through the list. It
checks each one, then writes down its name, statement and (for a definition) body, because later ones may use it.
Nearly all the time goes into the checking, hardly any into the writing down.

So several **workers** go through the same list. Each does the checking in its own part of the list only. Before its
part, it just writes theorems and ordinary definitions down, unchecked; after its part, it stops.

Why that is enough: a worker that says yes says "*if* everything before my part is right, my part is right". The first
worker has nothing before its part. So its part is right; so the second worker's "if" holds; and so on to the end. If
something is wrong, the worker whose part it is in says no. What a later worker says then means nothing. This argument
is proved in Lean: `recombine` in `par/DoppioPar/Recombine.lean`. That a worker's yes means this is proved for a model of
the worker (`par/DoppioParModel/`) and for its instructions (`par/DoppioParAsm/`).

Some declarations are checked by every worker that comes past them, because the checker itself builds on them:
inductive types, axioms, quotients, and definitions with a name that the checker knows (`Nat.add`, `Char.ofNat`,
`Lean.reduceBool` and the like). There are few of them.

## One program, no script

`doppio-par` is one program in assembly. The **parent** reads and parses the file once. It then forks one **child** for
each part of the list: a copy of itself that checks its part and leaves with the answer as its exit status. The parent
waits for the children in the order of the parts.

The program replaces a Python script that started several workers. The reason is trust, not speed or memory: the script
and Python itself would have stayed trusted even with every worker proved, and a mistake in the script did cause a
wrong yes once. An assembly program can be proved down to its bytes, as `doppio` was.

A 0 of a run with children rests on three things, all in `start/_start.s`:

1. **No declaration is left out.** The parts are made from the last to the first. The last ends at 2^64-1. Each part
   ends where the part made before it starts (`_start__fork`: `movq %r14, %r8`), and the first starts at 0
   (`_start__first`). The code that chooses where a part starts does not matter for this: it affects the speed only.
2. **Every part got a yes** (`_start__wait`). For every part, `clone` gave a pid, `wait4` returned that same pid, and
   the whole 32-bit status is 0. The first part that is not 0 decides: the exit statuses 1, 2 and 3 are passed on;
   anything else gives 125: a child that a signal ended, a failed `clone`, a failed `wait4`.
3. **All children check the same declarations.** The file is read once, before the first fork. Nobody can change it in
   between, and it may be a pipe.

A file with few expressions gets fewer children, or none: one for at least 2^17 words of expressions each, about 2 MB
of the file. Without children the program calls the checker for the whole list, as `doppio` does.

## The files

| File | What |
|---|---|
| `start/_start.s` | the start code: `checker/start/_start.s` with `--jobs`, the choice of the parts, the forks and the waiting |
| `start/MANIFEST` | the checksum of `_start.s`; the proof reads the file by it |
| `start/os.s` | the six system calls of `checker/start/os.s` and three new ones |
| `asm/rg_cl_fold.s` | what a child calls: the release's `cl_fold` with five instructions more. They keep the first number LO of the part at the unused place 2560 of the checker's state, and lower the number of declarations to HI if it is larger |
| `asm/rg_drv_fold.s`, `asm/rg_decl_step.s`, `asm/rg_decl_gate.s` | the release's `drv_fold`, `decl_step` and `decl_gate`, which lead from there to the next one; only the names differ |
| `asm/rg_decl_kind.s` | the release's `decl_kind`, but while the number at 2560 is not 0: count it down, and send a theorem, an ordinary definition or an ordinary opaque whose name is not declared yet straight to the routine that writes it down |
| `asm/MANIFEST` | the five files and their checksums, in link order; the proof reads the files by it |
| `build.sh` | copies the release's assembly to a temporary folder, puts these five files behind it and the start code in the place of the release's, and builds with the release's own build script |
| `test.py` | the tests |

**No routine of the release is changed.** Its text comes first in the program, byte for byte, and the five new routines
(`rg_` for range) come behind it. So what is proved of a routine of the release holds in this program too
(`par/DoppioParAsm/MoreCode.lean`), and a run without children calls the release's own `cl_fold`. When a child runs out of
a table and starts again, the release's `drv_fold` takes over, which ignores LO: it checks everything before HI, more than
the child has to.

The new system calls:

| Call | Arguments | Who | If it fails |
|---|---|---|---|
| `clone` (56) | `clone(0, 0)`: a plain copy of the process, nothing shared, no signal to the parent at the end | parent | 125 |
| `wait4` (61) | `wait4(pid, status, 0x40000000, 0)`: for that one child; the option is `__WALL` | parent | 125 |
| `prctl` (157) | `prctl(1, 9)`: Linux kills the child when the parent ends | child | nothing changes |

Why `clone(0, 0)` and not `fork()`: when a program is started with the signal SIGCHLD ignored, Linux throws the exit
status of a `fork()` child away, and the answer would always be 125. A child without a signal keeps its status. Such a
child is only seen by `wait4` with `__WALL`.

**What is left when the parent ends early** (an early no, or a signal): nothing, as a rule; Linux kills the children. There
is one gap: a child that has not yet come to its `prctl` when the parent ends is not killed. It then goes through its
part and ends; its answer goes nowhere, so this costs time and memory, never a wrong answer. On an
overloaded machine it does happen: with 12 busy loops on 4 processors, a child was left in 10 to 11 of 60 runs whose
children were stopped 5 ms after the start and whose parent was then killed, and in none of 60 when they had 150 ms. Then
two signal tests of `test.py`, which wait 5 ms, can fail with "it did not end". In the test with an early no, 4 of 100
runs left a child for a moment. The parts are forked from the last to the first partly for this
reason: the child that can give the earliest no starts last. To close the gap takes two more system calls (`getpid` and
`getppid`).

## What is proved, and what is taken for granted

`doppio_par_sound` (`par/DoppioParTheorem/Headline.lean`) is the statement `SoundnessPar` about the bytes of `doppio-par`. Lean has checked it, with
the axioms `propext`, `Classical.choice` and `Quot.sound`. It is made of:

- A yes of `rg_cl_fold` means what the recombination needs (`RangeClaim`), from the label to the return and with the case that the worker
  starts again: `cl_fold_claim_closed` in `par/DoppioParAsm/Closed/Whole.lean`, if it is called as its hypotheses say.
- The start code (`start_ends` in `par/DoppioParStart/Whole.lean`): from the kernel's entry every run of the parent comes to its exit, with 0
  only for an accepted file, if the three routines that it calls do what the proof takes them to do.
- They do (`routines_do` in `par/DoppioParTheorem/Routines.lean`), by step 5's theorem and the release's.
- All of it holds of the bytes of every program file that contains these texts (`LayerPar.soundness_of` in `par/DoppioParLink/Headline.lean`), and
  `doppio-par` is such a file (`Doppio.Par.binaryLayer`): `layer.sh` writes its bytes as Lean files, and Lean's kernel checks them.

Taken for granted, and not proved:

- What the release takes for granted: Kraken's semantics of x86-64, the decoder, the contract of its six system calls, a 64-bit Lean.
- What the three new system calls do and what a process with children is (`par/DoppioParOs/Contract.lean`). **This is a draft whose
  review is still open.** If Linux does something that it leaves out, the theorem does not speak of that run.

Not done: the check by further checkers that `check.sh` makes of the release's proof.

    bash checker/par/layer.sh             Lean's kernel checks the bytes of doppio-par
    bash checker/par/layer.sh --theorem   and doppio_par_sound: about 6 hours from nothing, 15 GB of memory, 24 GB of swap

## Speed and memory

Median of 7 runs, turn by turn, on a 4-processor cloud machine, on 2026-12-30, with the `doppio-par` whose SHA-256 stands at
the top; exports of libraries that come with Lean 4.37.0. Single runs differ by up to a quarter.

| | `Init` (369 MB) | `Lean` (811 MB) | Memory of all processes for `Lean`, at most |
|---|---|---|---|
| `doppio` | 2.4 s | 5.0 s | 2.7 GiB |
| `doppio-par --jobs 2` | 1.8 s | 4.0 s | 4.4 GiB |
| `doppio-par --jobs 4` | 1.5 s | 3.1 s | 6.0 GiB |

`PLAN-parallel.md` (decision 1) has an earlier measurement, beside the Python script that this program replaced.

The file is read and parsed by one process, which is about a fifth of the work and does not get faster. The children
share the memory of the parse until they write to it. Use a smaller `--jobs` when memory is short; when Linux kills a
child for lack of memory, the answer is 125.

## Tests

    bash checker/par/build.sh && bash checker/par/build.sh --test
    python3 checker/par/test.py FOLDER

FOLDER: the Arena's tests that `.github/workflows/checker-ci.yml` downloads, unpacked. About three minutes; run it as
root and with `strace` installed, or it leaves two groups out and says so. Most of these files are too small for
children. So most runs are of `doppio-par-test`, which `build.sh --test` makes: the same program but for one number, with
which it starts children for a file of any size. `test.py` says what it tests.
