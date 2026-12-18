# Checking the proofs

The theorems of this repository are stated in Lean source and proved in an export: one file that holds, for every
definition and theorem the proofs use, the term that the Lean kernel checks. This page says how to check that the
export proves the statements, what that check establishes, and what the export does and does not show.

## In short

```
# 1. get proof.ndjson.zst (see "The export" below) into proof/
# 2. from the top of the repository:
./check.sh
```

A passing run ends with `PROVED 4 of 4`. It needs Linux (measured on x86-64), [elan](https://github.com/leanprover/elan)
(Lake then fetches Lean 4.36.0, named in `lean-toolchain`), `git`, `bubblewrap` (`bwrap`), `zstd`, `python3`, a
network connection for the first run (Lake fetches Kraken and con-leche), about 10 GB of disk and about 47 GB of memory. On
the machine of the measurement below it took about 1 hour 40 minutes.

## What the check does

`check.sh` runs three steps.

1. **The export is the file this repository names.** Its sha256 is compared with `proof/SHA256SUMS`.
2. **Every hole is a named theorem.** `Challenge.lean` states four theorems, each with `sorry` in place of its proof.
   The script counts these holes, compares the count and the names with the `theorem_names` of `proof/comparator.json`, and
   finds no other `sorry` in the Lean files. After the build of step 3 it counts again, this time the declarations
   that Lean itself reports as using `sorry`: they must be the holes of `Challenge.lean` and nothing else. So no
   statement is left out of the comparison, and no definition is left open.
3. **`lake comparator --config=proof/comparator.json --solution-from-export=proof/proof.ndjson`**, a command of the Lean toolchain. In a sandbox it
   builds `Challenge.lean` and what it imports from the sources of this repository, Kraken and con-leche, and exports
   it. Then it establishes, for each of the four names:
   - the export of the proofs holds a theorem of that name whose type is the type stated in `Challenge.lean`;
   - every definition that type mentions, directly or through other definitions, is the same in the export of the
     proofs as in the build from source (so the export cannot prove the statement about other definitions under the
     same names);
   - the proof rests on no axiom other than `propext`, `Quot.sound` and `Classical.choice`;
   - the Lean kernel accepts every declaration of the export (`leanchecker --from-export`).

   It prints `Your solution is okay!` and exits 0 when all of this holds.

`check.sh` takes the export as its argument (the `.ndjson` file or the `.zst` file; without an argument, the one
under `proof/`) and one option, `--paranoid`, which it passes on: the comparator then also runs the other checkers
that the toolchain bundles. On this export that run is not expected to pass: on the proofs of this checker the bundled con-leche and con-ron stop when their fuel runs out, lean4lean stops at a timeout and nanoda overflows the stack of a worker thread, each on one large declaration. None of them rejects a proof; the verdict of record is that of the Lean kernel.

## What the check establishes, and what it does not

It establishes that the four statements of `Challenge.lean`, as Lean elaborates them from the sources of this
repository, have proofs that the Lean kernel accepts, from the three standard axioms.

It does not establish what the statements mean: that is read in `Leap/Statement/`, Kraken and
con-leche. It trusts the Lean kernel, the comparator, and the reader of the assembly (`Leap/AsmReader/`), whose
output the statements name. `README.md`, "Limits", says what the theorems leave open.

## The export

| File | Size | sha256 |
|---|---:|---|
| `proof.ndjson.zst` | 617,173,808 bytes | `9cfec0230200bec5450a5c4bb74a94e3484f0da6e927cf11138b0deacf47051f` |
| `proof.ndjson` (unpacked: `zstd -d --long=27`) | 6,495,515,711 bytes | `21ee0e61a8c93e8e86691d55414eca2fc946ae347b1de09ae4087e9850b2301a` |

<<WHERE THE EXPORT IS PUBLISHED: a release asset of the Leap repository, or another address>>

The export is in the format of `lean4export` 3.1.0 (NDJSON), the format `leanexport` of Lean 4.36.0 writes. It holds
193,663 declarations: those of Lean's library, Kraken and con-leche that the proofs use (`THIRD-PARTY-NOTICES.md`),
the statements' own definitions, and the proofs with the library of rules they were written with.

**What is in it and what is not.** The proofs were written with a library of rules and tactics that is not
published as source. The export holds no source text, no tactic, no comment and no file structure of it. It does
hold every term the kernel needs: each lemma's statement and proof term, each definition's value. In the export the
167,730 declarations of that library and of the proofs carry numbered names (`Pf.c1024`, `Pf.T17`, ...) and their
bound variables carry no names; declarations of the statements, of Lean, of Kraken and of con-leche keep their names.
The names play no part in the check: a wrong or missing declaration is a rejection by the kernel, and a changed
statement is a rejection by the comparison of step 3.

**How it was made.** From a build of the proofs with Lean 4.36.0, by an exporter derived from the toolchain's
`leanexport`: the same traversal and the same records, with the renaming above. With the renaming switched off it
writes the same bytes as `leanexport`. The toolchain's own export of the same proofs was checked in the same way.

## Measured

On one machine (Intel Xeon Platinum 8488C, 192 hardware threads, Linux 6.12; other work ran on it at the same time),
Lean 4.36.0, 2026-12-17, `./check.sh` on the compressed export, from nothing:

| Step | Time | Note |
|---|---:|---|
| check the sha256 of the compressed file, unpack it, check the sha256 of the export | under 1 min | |
| `lake comparator`: fetch Kraken and con-leche, build the statements in the sandbox, export them, compare the four theorems and their definitions, check the axioms | about 14 min | 256 build jobs |
| `lake comparator`: the Lean kernel over the 193,663 declarations of the export | about 82 min | one thread |

`lake comparator` as a whole: 5,774 s (1 h 36 min), ending with `Your solution is okay!`; then `PROVED 4 of 4`.

## The binaries

`(cd checker/bin && sha256sum -c SHA256SUMS)` checks the binary of record, `checker/bin/leap`, against its recorded sha256.
`bash checker/remake.sh . <a new folder>` assembles the binary again from the assembly files (GNU as 2.41, GNU ld 2.41,
gcc 11.5.0 for the harness, llvm-objdump) and compares the sha256 of what it made with `checker/bin/MADE-FROM.tsv`, with
`checker/bin/SHA256SUMS` and with `checker/bin/leap`; a passing run ends with `PASS 1 of 1`. The bytes depend on the versions of those tools. That a
binary is the assembly files assembled is tested by this, not proved.
