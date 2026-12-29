# Multithreaded Doppio

A fork of leanprover/doppio, a Lean proof checker written in x86-64 assembly with a Lean proof about the bytes of its
binary: exit status 0 implies that con-leche's checking function accepts the file.

## Goal

A parallel version of the checker that **stays verified against con-leche, down to the binary**. The declarations of a
file are divided among workers, each a single-threaded Doppio, and the division and recombination are proved correct.
Reuse the existing Doppio code and proofs as far as possible.

## Status and next step

- Done, tested, **not proved**: `checker/par/bin/doppio-par`, one assembly program that parses the file once and forks its
  workers (`PLAN-parallel.md`, decision 1, option B). It replaced a Python launcher and splitter.
- Done, proved: the recombination theorem (`par/DoppioPar/Recombine.lean`; step 3 and section 4.1).
- Done, proved: step 4, the same for Doppio's Lean model run with a range: a yes means the worker's claim
  (`workerFold_claim`), and the claims together give con-leche's yes (`accOwnB_of_ranges`), in `par/DoppioParModel/`.
  This says nothing yet about the instructions.
- Done, proved: step 5, the assembly of a worker (`par/DoppioParAsm/`): an exit 0 of `rg_cl_fold`, called with a range in the memory
  that `cl_parse` leaves, is the worker's claim, later tries included, beside the release's unchanged text
  (`cl_fold_claim_closed` in `Closed/Whole.lean`). It speaks of one call; nothing is proved about the start code, which
  makes the calls, forks and waits.
- Draft, compiled, proves nothing about the program: the contract of `clone`, `wait4` and `prctl` and the statement
  `SoundnessPar` (`par/DoppioParOs/Contract.lean`).
- Next: the start code and the bytes (step 6). For the call of `rg_cl_fold` it has to supply the hypotheses of `cl_fold_claim_closed`
  (`PLAN-parallel.md`, step 5); `parse_leaves` (`Release/ParseLeaves.lean`) gives the memory.

Keep this section, the progress note in `PLAN-parallel.md` and the table at the top of `README.md` up to date.

## Read first

| File | For |
|---|---|
| `PLAN-parallel.md` | design, decisions, Lean statements, steps, risks |
| `checker/par/README.md` | how `doppio-par` works, and what is missing for a proof |
| `README.md` (below the line), `VERIFY.md` | what Doppio guarantees, and how its proof is checked |
| `PROOFS.md` | the map of the proof folders and their naming |

## Rules

- **Do not change the verified release while the proofs of the new code are missing:** `checker/asm/`, `checker/start/`,
  `checker/bin/`, `check.conf`, and the existing Lean files. New assembly goes in `checker/par/`, new Lean files in
  `par/`. Any change to `checker/bin/doppio` changes its SHA-256 and voids the theorem.
- A wrong yes is the one unacceptable failure. Declining or giving up is always allowed. Nothing but a full run may
  print `verdict 0`; a child that checked a range prints no verdict.
- Never say that the parallel checker is verified unless the theorem is there and Lean has checked it. No `sorry`, and no
  axioms beyond `propext`, `Quot.sound` and `Classical.choice`.
- The worker's routines are copies with their own names (`rg_...`) behind the release's text. Do not replace a routine of the
  release instead: Kraken wants every label once, and the release's theorems speak of its text as it is.
- After a change in `checker/par/asm/`, renew `MANIFEST` there and its sha256 in `par/DoppioParAsm/Text.lean`.
- Use only the instruction forms in `tools/asmread/allowed-instructions.tsv`, and keep assembly changes small: each one
  has to be proved.

## Commands

```bash
bash checker/par/build.sh                    # build checker/par/bin/doppio-par (not tracked by git), seconds
bash checker/par/build.sh --test             # build bin/doppio-par-test: forks for small files too, needed by test.py
checker/par/bin/doppio-par FILE [--jobs N]   # run it
python3 checker/par/test.py FOLDER           # compare with checker/bin/doppio; faults, signals, failing calls
(cd par && lake build)                       # recombination theorem and draft contract; prints the axioms, 2 minutes
(cd par && lake build DoppioParModel)        # the proof about the model; prints the axioms, 11 minutes from nothing
(cd par && lake build DoppioParAsm)          # the proof about the assembly so far; prints the axioms, much longer from nothing
(cd par && lake build DoppioParAsmRelease)   # the same at the release's own parts; hours from nothing, about 21 GB of memory and swap together
(cd par && lake build DoppioParAsmClosed)    # the theorem about rg_cl_fold with nothing of the release assumed; 3 hours more
```

Test files: the Lean Kernel Arena archive that `.github/workflows/checker-ci.yml` downloads (238 files, about 3
minutes). Large exports: `leanexport Lean > Lean.ndjson` with the toolchain's `bin` on `PATH` (`Init`, `Std` and `Lean`
are 370 to 810 MB).

Lean is not preinstalled in cloud sessions; elan can install the version of `lean-toolchain`. The full build
(`./check.sh`) needs tens of gigabytes of memory and a long time: do not start it on a small machine. con-leche and
Kraken are pinned in `lake-manifest.json`; read con-leche at that commit, not at its latest.
