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
- Begun: step 5, the assembly (`par/DoppioParAsm/`). Proved: the loop over the declarations (`rg_drv_fold` down to
  `rg_decl_kind`) runs the model's worker fold (`drvFold_beside`), beside the release's unchanged text, **under
  hypotheses**: the contracts of the release's routines and a few facts of its composition. Also proved under hypotheses:
  `rg_cl_fold` from its label to the end of its first try (`first_try`). Its later tries are only stated (`SecondTry`), and
  `fold_rangeClaim` (an exit 0 is `RangeClaim`) takes that statement as a hypothesis.
- Begun: step 6, the start code (`par/DoppioParStart/`). Proved **under hypotheses**: from behind `cl_parse` on the workers are
  started (`workers_started`), up to the waiting loop. For every range there is a child whose every run ends, with 0 only
  if the claim holds of the range, or its fork failed; the ranges follow each other from 0 to 2^64-1. Hypotheses: what
  step 5 is to give about `rg_cl_fold` (`WorkerStepAt`), the state behind `cl_parse` (`Shared`), and the contract of the
  calls.
- Draft, compiled, proves nothing about the program: the contract of `clone`, `wait4` and `prctl` and the statement
  `SoundnessPar` (`par/DoppioParOs/Contract.lean`).
- Next: the rest of step 5 (`PLAN-parallel.md`, step 5, "Missing"): discharge those hypotheses from the release's
  composition at `Version37` and prove `SecondTry` with the release's files on its own later tries (both need a large
  machine). The rest of step 6: the waiting loop, the start code before the forks (`--jobs`, and that it leaves `Shared`),
  the call without children, and the bytes.
- Apart from that, `arm/`: a translator of the checker from x86-64 to AArch64. Proved: the translator keeps the meaning
  of a program (`translate_sound`); the release's statement about its two calls, if it holds of a text, holds of the
  translation (`arm_of`); and then the whole AArch64 process, start code and system calls included, exits with 0 only
  if con-leche accepts the file (`process_of`, in Kraken's semantics); and the same for the bytes of a program file, if
  the function `check` finds the translated program in them (`soundness_of`, `arm/release/X86ArmRelease/Headline.lean`;
  the decoder and the process of a file are in `arm/X86Arm/Bytes/`). Lean's kernel has checked that `doppio-arm` holds
  the translation of the checker's text, and its SHA-256 (`arm/kernel.sh`, `arm/X86Arm/Kernel/`), which gives
  `doppio_arm_of` (`arm/release/X86ArmTheorem/Binary.lean`): the theorem about this binary, with the release's
  statement about the two calls as its one premise. `doppio_arm_sound` (`X86ArmTheorem/Final.lean`) puts in the release's
  proof: compiled on 2026-12-29 together with the whole proof of the release, the usual three axioms, no `sorry`. So
  `doppio-arm` is **verified**, as the file with the SHA-256 `105c20dc…`, given Kraken's AArch64 semantics, the decoder
  and the contract of Linux (`arm/README.md`, "What is taken for granted"). Not done: a check by further checkers
  (steps 4 to 7 of `check.sh`), a run on real ARM hardware.

Keep this section, the progress note in `PLAN-parallel.md` and the table at the top of `README.md` up to date.

## Read first

| File | For |
|---|---|
| `PLAN-parallel.md` | design, decisions, Lean statements, steps, risks |
| `checker/par/README.md` | how `doppio-par` works, and what is missing for a proof |
| `README.md` (below the line), `VERIFY.md` | what Doppio guarantees, and how its proof is checked |
| `PROOFS.md` | the map of the proof folders and their naming |
| `arm/README.md` | the translator to AArch64: what is proved, what is missing |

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
  After a change of `checker/par/start/_start.s`, the same with the `MANIFEST` there and `par/DoppioParStart/Text.lean`.
- Use only the instruction forms in `tools/asmread/allowed-instructions.tsv`, and keep assembly changes small: each one
  has to be proved.

## Commands

```bash
bash checker/par/build.sh                    # build checker/par/bin/doppio-par (not tracked by git), seconds
bash checker/par/build.sh --test             # build bin/doppio-par-test: forks for small files too, needed by test.py
checker/par/bin/doppio-par FILE [--jobs N]   # run it
python3 checker/par/test.py FOLDER           # compare with checker/bin/doppio; faults, signals, failing calls
(cd par && lake build)                       # recombination theorem and draft contract; prints the axioms, 2 minutes
bash arm/build.sh                            # build arm/bin/doppio-arm (not tracked by git), 45 seconds
python3 arm/decode_test.py                   # compare the decoder with the GNU assembler, 15 seconds
python3 arm/test.py FOLDER                   # compare it with checker/bin/doppio under qemu-aarch64, 20 seconds
(cd arm && lake build X86Arm)                # the proof of the translator and of the whole process
(cd arm/release && lake build X86ArmRelease.Witness X86ArmRelease.File)  # the same with con-leche's definitions, 2 minutes
(cd arm/release && lake build X86ArmRelease.Headline)  # and with its models, 5 minutes
bash arm/kernel.sh                           # Lean's kernel checks the bytes of doppio-arm, 10 minutes from nothing, 16 GB
bash arm/kernel.sh --theorem                 # and doppio_arm_of, 15 minutes; --release: doppio_arm_sound, 7 hours from nothing
python3 arm/kernel/test.py                   # after kernel.sh: the kernel refuses changed binaries, 20 seconds
bash arm/check_text.sh                       # is the translated text the one of the release's theorem? 4 minutes
(cd par && lake build DoppioParModel)        # the proof about the model; prints the axioms, 11 minutes from nothing
(cd par && lake build DoppioParStart)        # the proof about the start code so far; prints the axioms
(cd par && lake build DoppioParAsm)          # the proof about the assembly so far; prints the axioms, much longer from nothing
```

Test files: the Lean Kernel Arena archive that `.github/workflows/checker-ci.yml` downloads (238 files, about 3
minutes). Large exports: `leanexport Lean > Lean.ndjson` with the toolchain's `bin` on `PATH` (`Init`, `Std` and `Lean`
are 370 to 810 MB).

Lean is not preinstalled in cloud sessions; elan can install the version of `lean-toolchain`. The full build
(`./check.sh`) needs tens of gigabytes of memory and a long time: do not start it on a small machine. con-leche and
Kraken are pinned in `lake-manifest.json`; read con-leche at that commit, not at its latest.
