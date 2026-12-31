# Multithreaded Doppio

A fork of leanprover/doppio, a Lean proof checker written in x86-64 assembly with a Lean proof about the bytes of its
binary: exit status 0 implies that con-leche's checking function accepts the file.

## Goal

A parallel version of the checker that **stays verified against con-leche, down to the binary**. The declarations of a
file are divided among workers, each a single-threaded Doppio, and the division and recombination are proved correct.
Reuse the existing Doppio code and proofs as far as possible.

## Status

- **Verified in Lean:** `doppio-par` (`doppio_par_sound`), as the file with the SHA-256 `3af8d781…`, and `doppio-arm`
  (`doppio_arm_sound`), as the file with the SHA-256 `105c20dc…`. A change that changes a binary voids its theorem until
  Lean has checked it again.
- **Open:** a person's review of the contract of `clone`, `wait4` and `prctl` (`par/DoppioParOs/Contract.lean`, a draft that
  the theorem about `doppio-par` takes for granted); the check of both proofs by further checkers, as steps 4 to 7 of
  `check.sh` do it for the release; CI for `doppio-par` (step 8 of the plan); a run of `doppio-arm` on real ARM hardware.
- **Experiment, not verified:** `checker/mem/`, both programs with about half of the memory at the same speed (Mathlib: 7.5 instead of 10.3 GiB, one process); no proof work yet.
- The details are in `PLAN-parallel.md` (the progress table and section 5) and `arm/README.md`, not here.

When the status changes, update this section, the progress table in `PLAN-parallel.md` and the top part of `README.md`.

## Read first

| File | For |
|---|---|
| `PLAN-parallel.md` | design, decisions, Lean statements, steps, risks |
| `checker/par/README.md` | how `doppio-par` works, what is proved, and what is taken for granted |
| `README.md` (below the line), `VERIFY.md` | what Doppio guarantees, and how its proof is checked |
| `PROOFS.md` | the map of the proof folders and their naming |
| `arm/README.md` | the translator to AArch64: what is proved, what is missing |

## Rules

- **Do not change the verified release:** `checker/asm/`, `checker/start/`,
  `checker/bin/`, `check.conf`, and the existing Lean files. New assembly goes in `checker/par/`, new Lean files in
  `par/`. Any change to `checker/bin/doppio` changes its SHA-256 and voids the theorem.
- A wrong yes is the one unacceptable failure. Declining or giving up is always allowed. Nothing but a full run may
  print `verdict 0`; a child that checked a range prints no verdict.
- Never say that a parallel checker with another SHA-256 than the theorem's is verified unless Lean has checked the theorem for it. No `sorry`, and no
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
bash checker/mem/build.sh                    # build checker/mem/bin/doppio-mem and doppio-par-mem (experiment, not verified), seconds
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
(cd par && lake build DoppioParStart)        # the proof about the start code; prints the axioms
(cd par && lake build DoppioParLink)         # from the start code to the bytes of a file, under hypotheses; prints the axioms, about 4500 modules from nothing
(cd par && lake build DoppioParAsm)          # the proof about the assembly so far; prints the axioms, much longer from nothing
(cd par && lake build DoppioParAsmRelease)   # the same at the release's own parts; hours from nothing, about 21 GB of memory and swap together
bash checker/par/layer.sh                    # after build.sh: Lean's kernel checks the bytes of doppio-par; needs DoppioParAsm and DoppioParLink, then 10 minutes
bash checker/par/layer.sh --theorem          # and doppio_par_sound; 6 hours from nothing, 15 GB of memory, 24 GB of swap, 25 GB of disk
(cd par && lake build DoppioParAsmClosed)    # the theorem about rg_cl_fold with nothing of the release assumed; 3 hours more
```

Test files: the Lean Kernel Arena archive that `.github/workflows/checker-ci.yml` downloads (238 files, about 3
minutes). Large exports: `leanexport Lean > Lean.ndjson` with the toolchain's `bin` on `PATH` (`Init`, `Std` and `Lean`
are 370 to 810 MB).

Lean is not preinstalled in cloud sessions; elan can install the version of `lean-toolchain`. The full build
(`./check.sh`) needs tens of gigabytes of memory and a long time: do not start it on a small machine. con-leche and
Kraken are pinned in `lake-manifest.json`; read con-leche at that commit, not at its latest.
