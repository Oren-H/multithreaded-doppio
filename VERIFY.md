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

A passing run ends with `PROVED 6 of 6`. It needs Linux (measured on x86-64), [elan](https://github.com/leanprover/elan)
(Lake then fetches Lean 4.36.0, named in `lean-toolchain`), `git`, `bubblewrap` (`bwrap`), `zstd`, `python3`, a
network connection for the first run (Lake fetches Kraken and con-leche), about 11 GB of disk and <<MEMORY: being measured>> of memory. On
the machine of the measurement below it took <<TIME: being measured>>.

## What the check does

`check.sh` runs three steps, and a fourth when it is asked to.

1. **The export is the file this repository names.** Its sha256 is compared with `proof/SHA256SUMS`.
2. **Every hole is a named theorem.** `Challenge.lean` states six theorems, each with `sorry` in place of its proof.
   The script counts these holes, compares the count and the names with the `theorem_names` of `proof/comparator.json`, and
   finds no other `sorry` in the Lean files. After the build of step 3 it counts again, this time the declarations
   that Lean itself reports as using `sorry`: they must be the holes of `Challenge.lean` and nothing else. So no
   statement is left out of the comparison, and no definition is left open.
3. **`lake comparator --config=proof/comparator.json --solution-from-export=proof/proof.ndjson`**, a command of the Lean toolchain. In a sandbox it
   builds `Challenge.lean` and what it imports from the sources of this repository, Kraken and con-leche, and exports
   it. Then it establishes, for each of the six names:
   - the export of the proofs holds a theorem of that name whose type is the type stated in `Challenge.lean`;
   - every definition that type mentions, directly or through other definitions, is the same in the export of the
     proofs as in the build from source (so the export cannot prove the statement about other definitions under the
     same names);
   - the proof rests on no axiom other than `propext`, `Quot.sound` and `Classical.choice`;
   - the Lean kernel accepts every declaration of the export (`leanchecker --from-export`).

   It prints `Your solution is okay!` and exits 0 when all of this holds.

4. **With `--more-checkers`: two more checkers, and a second comparison** (`proof/more-checkers.sh`). Leap, the
   binary of this repository, checks every declaration of the export. con-leche, built here from the commit this
   repository pins, checks every declaration of the export as well and then compares each of the six theorems of
   the challenge with the export (`con-leche --verified --compare`): the export holds a theorem of that name, with
   that statement, over the same definitions. The three checkers share no code: the Lean kernel is C++, con-leche
   is Lean compiled by Lean, Leap is assembly. A rejection by Leap or by con-leche fails the check. A checker that
   gives up, declines or cannot run does not: the script says so and the verdict of record stays the Lean
   kernel's. For this step the challenge is built and exported outside the comparator's sandbox.

`check.sh` takes the export as its argument (the `.ndjson` file or the `.zst` file; without an argument, the one
under `proof/`) and two options. `--more-checkers` adds step 4. `--paranoid` is passed on: the comparator then also
runs the other checkers that the toolchain bundles. On this export that run is not expected to pass: the con-leche and the con-ron that Lean
4.36.0 bundles stop when their fuel runs out, lean4lean stops at its recursion limit and nanoda overflows the stack
of a worker thread, each on one large declaration. None of them rejects a proof; the verdict of record is that of
the Lean kernel. Two other checkers accept the export: "Other checkers on the export" below.

## What the check establishes, and what it does not

It establishes that the six statements of `Challenge.lean`, as Lean elaborates them from the sources of this
repository, have proofs that the Lean kernel accepts, from the three standard axioms.

It does not establish what the statements mean: that is read in `Leap/Statement/`, Kraken and
con-leche. It trusts the Lean kernel, the comparator, and the reader of the assembly (`Leap/AsmReader/`), whose
output the statements name. The theorems of `Leap/Binary/` ("The theorems proved in source" below) take two of the
six statements as premises and conclude about the bytes of the binaries: for them the statements are not read and
the reader of the assembly is not trusted. With `--more-checkers` the first two are no longer trusted alone: a wrong acceptance
then needs the same wrong answer from the Lean kernel, from con-leche and from Leap, and a wrong comparison the
same from `lake comparator` and from con-leche. `README.md`, "Limits", says what the theorems leave open.

## The export

| File | Size | sha256 |
|---|---:|---|
| `proof.ndjson.zst` | 661,245,852 bytes | `5c1fa4dd4495f3cd4ee27beccbc0e4f20ea7a68edab4aaa3876dac4254b921f9` |
| `proof.ndjson` (unpacked: `zstd -d --long=27`) | 7,065,428,921 bytes | `648014df5acb3f6746e12a88248a441dbc2811128ac8fa37e99589ff48089d07` |

<<WHERE THE EXPORT IS PUBLISHED: a release asset of the Leap repository, or another address>>

The export is in the format of `lean4export` 3.1.0 (NDJSON), the format `leanexport` of Lean 4.36.0 writes. It holds
207,716 declarations: those of Lean's library, Kraken and con-leche that the proofs use (`THIRD-PARTY-NOTICES.md`),
the statements' own definitions, and the proofs with the library of rules they were written with.

**What is in it and what is not.** The proofs were written with a library of rules and tactics that is not
published as source. The export holds every term the kernel needs, and no source text. Declarations of that
library and of the proofs carry numbered names (`Pf.c1024`, ...); declarations of the statements, of Lean, of
Kraken and of con-leche keep their names. The names play no part in the check.

## Other checkers on the export

Besides the Lean kernel, two checkers accept `proof.ndjson`. Both runs are tests of this one file, on the machine of
"Measured" below, started at the same time.

| Checker | Call | Threads | Result | Wall time | CPU time | Peak memory |
|---|---|---:|---|---:|---:|---:|
| con-leche, built from the commit this repository pins (`0cc8c865`) | `con-leche --verified -- proof.ndjson` | 192 | `accepted 200553 declarations`, exit 0 | 9 min | 6 h 1 min | 237 GB |
| Leap, the binary of this repository | `checker/bin/leap proof.ndjson` | 1 | `verdict 0` (ACCEPT), exit 0 | 29 min | 29 min | 18.5 GB |

The wall times are not like with like: con-leche starts one worker thread per hardware thread (192 on that machine)
and checks declarations in parallel, and Leap runs on one thread. The CPU time is the time summed over all threads.

So the checker accepts the export of the proofs about itself. What an ACCEPT of Leap means is the subject of those
proofs (`README.md`, "What is proved"); the runs add nothing to them.

`./check.sh --more-checkers` makes these two runs after the comparator's, con-leche in its compare mode. That
step was tested on small files: a challenge and a solution of one theorem (both accept, the theorem is justified);
the same with another definition under a name the theorem's statement reaches (con-leche rejects); a solution with
a hole (neither accepts, neither rejects); and this project's challenge against a file that proves none of its
theorems (con-leche rejects). It has not been run on the export of the proofs: the two runs of the table were made
by hand, con-leche without `--compare`, and the memory and time of the step on the export are not measured.

## Measured

On one machine (Intel Xeon Platinum 8488C, 192 hardware threads, Linux 6.12; other work ran on it at the same time),
Lean 4.36.0, 2026-12-18, `./check.sh` on the compressed export, from nothing:

| Step | Time | Note |
|---|---:|---|
| check the sha256 of the compressed file, unpack it, check the sha256 of the export | under 1 min | |
| `lake comparator`: fetch Kraken and con-leche, build the statements in the sandbox, export them, compare the six theorems and their definitions, check the axioms | <<being measured>> | 228 build jobs |
| `lake comparator`: the Lean kernel over the 207,716 declarations of the export | <<being measured>> | one thread |

`lake comparator` as a whole: <<being measured>>, ending with `Your solution is okay!`; then `PROVED 6 of 6`.

## The theorems proved in source

The results that carry the six theorems to the bytes of the binaries are not in the export: they are proved in
this repository as Lean source, and Lean checks them when it builds them.

```
lake build Proved              # Leap/Sound.lean, Leap/Bytes/, Leap/Start/, Leap/Binary/
bash checker/binary.sh         # Leap/Binary, Leap/Start, Leap/Sound: no hole, the build, the axioms
bash checker/bytes.sh          # Leap/Bytes: the data files against the binaries, the build, the axioms
bash checker/file.sh           # Leap/Bytes: the data files are the files (SHA-256, program headers)
bash checker/forms/forms.sh
bash proof/source-checkers.sh  # a second checker on these theorems: con-leche (with --leap, Leap too)
```

| Result | Module | What it adds |
|---|---|---|
| an ACCEPT means that the file holds no proof of `False`, and that its text declares no theorem of the type `False` | `Leap.Sound` | joins the six theorems with con-leche's own theorems; needs con-leche's model |
| the loaded sections of the two binaries are the programs of the theorems, and the data files are the files | `Leap.Bytes` | checked by evaluation in Lean's kernel, SHA-256 included; no axiom but `propext` and `Quot.sound` |
| the start code in assembly ends every run at the exit, with the status 0 only on an input con-leche accepts, and opens no file but the FILE of the command line | `Leap.Start.Whole` | for the start code of `checker/bin/leap-asm`, from the kernel's entry state, over a contract of six system calls |
| the two statements of the six theorems, about the bytes of the binary of record | `Leap.Binary.Leap` | the binary's placement is a placement of the theorems; a call is a run of the bytes |
| the whole process of `leap-asm`, about its bytes | `Leap.Binary.LeapAsmProof` | one theorem from the kernel's entry state to the exit status; what a reader reads is in `Leap/Binary/README.md` |

On the machine of "Measured", in a fresh clone, `lake build Proved` after `lake build` takes 8 min 31 s (1,468
build jobs, 65 minutes of processor time), most of it the proofs by evaluation of `Leap.Bytes` and
`Leap.Binary`. Each depends on `propext`, `Quot.sound` and `Classical.choice` at
most. They take two of the six theorems as premises where they need them, so they add no hole to the project. To
have the theorems of `Leap/Binary/` without a premise, apply them to the two theorems of the export; no single
build does that today, because the proofs are not Lean source.

**A second checker.** `proof/source-checkers.sh` exports these theorems with everything their proofs use
(`leanexport`: one file in the format of `proof.ndjson`) and has con-leche, built from the commit this repository
pins, check every declaration of it. The proofs by evaluation (the walks over the sections, SHA-256 over the two
files) are evaluated again by con-leche's kernel. On the machine of "Measured", from a fresh clone: the export
holds the 25 theorems the script names and what their proofs use, 43,317 declarations in 646,078,221 bytes, with
the three axioms and no other; con-leche accepts it (`accepted 43317 declarations`, exit 0) in 2 min 48 s on 192
threads, with about 56 GB of memory. With `--leap`, Leap checks the same export on one thread.
<<LEAP ON THIS EXPORT: being measured>>

## The binaries

`(cd checker/bin && sha256sum -c SHA256SUMS)` checks the binary of record, `checker/bin/leap`, against its recorded sha256.
`bash checker/remake.sh . <a new folder>` assembles the binary again from the assembly files (GNU as 2.41, GNU ld 2.41,
gcc 11.5.0 for the harness, llvm-objdump) and compares the sha256 of what it made with `checker/bin/MADE-FROM.tsv`, with
`checker/bin/SHA256SUMS` and with `checker/bin/leap`; a passing run ends with `PASS 1 of 1`. The bytes depend on the versions of those tools. That a
binary is the assembly files assembled is tested by this, not proved.
