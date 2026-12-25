# checker/par: check one file with several processors

**This is a prototype. The theorem about `doppio` does not cover it yet.** `checker/bin/doppio` and its proof are
unchanged; everything new is in this folder. [`PLAN-parallel.md`](../../PLAN-parallel.md) says what is to be proved.

    bash checker/par/build.sh                         once, a few seconds; makes checker/par/bin/doppio-worker
    checker/par/doppio-par FILE                       like doppio FILE, with one worker for each processor
    checker/par/doppio-par FILE --jobs 2              with at most 2 workers
    checker/par/doppio-par FILE --work-gib 16         passed on to every worker; see checker/start/README.md

It prints one line, `verdict <n>`, and exits with `<n>`, with the same meanings as `doppio`: 0 accepted, 1 rejected,
2 declined, 3 no claim, 125 no answer (the reason is on the standard error).

## The idea

A file of proofs is a list of declarations: definitions, theorems, inductive types. `doppio` goes through the list. It
checks each one, then writes down its name, statement and (for a definition) body, because later ones may use it.
Nearly all the time goes into the checking, hardly any into the writing down.

So several **workers** go through the same list. Each does the checking in its own part of the list only. Before its
part, it just writes theorems and ordinary definitions down, unchecked; after its part, it stops.

Why that is enough: a worker that says yes says "*if* everything before my part is right, my part is right". The first
worker has nothing before its part. So its part is right; so the second worker's "if" holds; and so on to the end. If
something is wrong, the worker whose part it is in says no. What a later worker says then means nothing, and it is
stopped.

Some declarations are checked by every worker that comes past them, because the checker itself builds on them:
inductive types, axioms, quotients, and definitions with a name that the checker knows (`Nat.add`, `Char.ofNat`,
`Lean.reduceBool` and the like). There are few of them.

## The parts

| File | What | Does a mistake in it matter? |
|---|---|---|
| `asm/`, `start/` | the three assembly files that differ from the release (below) | **yes** |
| `doppio-par` | starts the workers and combines their answers | **yes** |
| `split.py` | chooses where to cut the list, so that the workers finish at about the same time | no, it only costs time |
| `build.sh` | copies the release's assembly to a temporary folder, puts the three files in, and builds with the release's own build script | the binary is what counts |

`doppio-par` says 0 only when these three hold, and each is a few lines in it:

1. **No declaration is left out** (`check_coverage`): the first part starts at 0, each part starts where the one before
   it ends, the last one ends at 2^64-1.
2. **Every worker said 0** (`combine`). Otherwise the answer is that of the first worker, in the order of the list,
   that did not say 0. A worker that crashed counts as 125.
3. **All workers read the same bytes** (`open_input`, `same_file`): all open the same file on disk, and its size and
   times are the same before the first worker starts and after the last one ends; otherwise 125. Only ordinary files
   are taken, no pipes. Each worker's process compares the file it is about to read with that one, too
   (`worker_start`). A program that writes to the file through a memory mapping can escape this check: Linux may note
   the time of such a change late.

## The worker

    checker/par/bin/doppio-worker FILE [--work-gib N] [--range LO HI]

It checks the declarations number LO, LO+1, ... up to HI-1 (LO and HI from 0 to 2^64-1). The numbers count in the
order in which `doppio` checks: the five types `Eq`, `Nat`, `Empty`, `False` and `Bool` are 0 to 4, wherever they are in
FILE and also when they are not there; then the others in the order of FILE, except that a few definitions about `Nat`
move forward.

| Command | Line that it prints |
|---|---|
| no `--range`, or `--range 0 18446744073709551615` | `verdict <n>`: about the whole file, as from `doppio` |
| any other range | `partial <n>`: about that part only. **`partial 0` is not a yes to the file** |

The exit status is `<n>` in both cases, so do not look at the exit status of a worker with a range alone. An empty range
gets 0, too. If something before LO is wrong, a worker may say anything, or run for a very long time and use much memory;
`doppio-par` stops it as soon as the worker responsible has said no.

What differs from the release's assembly:

| File | Change |
|---|---|
| `asm/cl_entry.s` (`cl_fold`) | five instructions: keep LO at the unused place 2560 of the checker's state, and lower the number of declarations to HI if it is larger |
| `asm/decl_kind.s` | while the number at 2560 is not 0: count it down, and send a theorem, an ordinary definition or an ordinary opaque straight to the routine that writes it down |
| `start/_start.s` | read `--range`, pass LO and HI on, print `partial` for a part |

## Speed and memory

Median of 5 runs on a busy 4-processor cloud machine, exports of three libraries that come with Lean 4.37.0:

| | `Init` (369 MB) | `Std` (606 MB) | `Lean` (811 MB) |
|---|---|---|---|
| `doppio` | 2.6 s | 4.4 s | 5.8 s |
| `doppio-par --jobs 2` | 1.8 s | 3.1 s | 4.7 s |
| `doppio-par --jobs 4` | 1.4 s | 2.4 s | 3.4 s |

Every worker reads the whole file, which is about a fifth of the work and does not get faster. Every worker also needs
its own memory: for `Lean`, `doppio` takes 2.8 GB, four workers about 7.4 GB together. Use a smaller `--jobs` when memory
is short; a worker that Linux stops for lack of memory makes the answer 125. A small file gets fewer workers: at
least 2 MB for each.

## For tests

`test.py FOLDER` compares `doppio-par` with `doppio` on every `.ndjson` file under FOLDER, for example the Arena's
tests that `.github/workflows/checker-ci.yml` downloads (about a minute and a half).

`split.py FILE JOBS` prints the cut points. `doppio-par FILE --cuts 10,20,30` uses the given ones instead (and as many
workers as they make), also on a tiny file.
