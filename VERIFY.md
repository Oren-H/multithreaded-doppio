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
the machine of the measurement below it took 2 h 31 min (with `--more-checkers`, 3 h 6 min, and con-leche then needs
about 200 GB of memory).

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
theorems (con-leche rejects). On the export of the proofs it passes: "Measured" below has the run.

## Measured

On one machine (Intel Xeon Platinum 8488C, 192 hardware threads, Linux 6.12; other work ran on it at the same time),
Lean 4.36.0, 2026-12-20, `./check.sh --more-checkers` on the compressed export, with Kraken and con-leche fetched
before:

| Step | Time | Note |
|---|---:|---|
| check the sha256 of the compressed file, unpack it, check the sha256 of the export | under 1 min | |
| `lake comparator`: build the statements in the sandbox, export them, compare the six theorems and their definitions, check the axioms | about 4 min | 228 build jobs |
| `lake comparator`: the Lean kernel over the 207,716 declarations of the export | about 2 h 26 min | one thread |
| `--more-checkers`: Leap on the export | 26 min 34 s | one thread; `verdict 0` |
| `--more-checkers`: con-leche on the export, and the six theorems compared with it | 9 min 5 s | 192 threads; 200,553 declarations accepted, six theorems justified |

`lake comparator` as a whole: 2 h 30 min, ending with `Your solution is okay!`. The whole run: 3 h 6 min, peak memory
200.6 GB (con-leche's), ending with `PROVED 6 of 6`.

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
bash proof/closed.sh proof/proof.ndjson   # the same theorems with the two premises filled from the export
                                          # (with --leap, Leap on three of them)
```

| Result | Module | What it adds |
|---|---|---|
| an ACCEPT means that the file holds no proof of `False`, and that its text declares no theorem of the type `False` | `Leap.Sound` | joins the six theorems with con-leche's own theorems; needs con-leche's model |
| the loaded sections of the two binaries are the programs of the theorems, and the data files are the files | `Leap.Bytes` | checked by evaluation in Lean's kernel, SHA-256 included; no axiom but `propext` and `Quot.sound` |
| the start code in assembly ends every run at the exit, with the status 0 only on an input con-leche accepts, and opens no file but the FILE of the command line | `Leap.Start.Whole` | for the start code of `checker/bin/leap-asm`, from the kernel's entry state, over a contract of six system calls |
| the two statements of the six theorems, about the bytes of the binary of record | `Leap.Binary.Leap` | the binary's placement is a placement of the theorems; a call is a run of the bytes |
| the whole process of `leap-asm`, about its bytes | `Leap.Binary.LeapAsmProof` | one theorem from the kernel's entry state to the exit status; what a reader reads is in `Leap/Binary/README.md` |

On the machine of "Measured", in a fresh clone, `lake build Proved` after `lake build` takes 4 min 49 s (1,468
build jobs, 59 minutes of processor time), most of it the proofs by evaluation of `Leap.Bytes` and
`Leap.Binary`. Each depends on `propext`, `Quot.sound` and `Classical.choice` at
most. They take two of the six theorems as premises where they need them, so they add no hole to the project.
"One export for the theorems at the bytes" below applies them to the two theorems of the export.

**A second checker.** `proof/source-checkers.sh` exports these theorems with everything their proofs use
(`leanexport`, the format of `proof.ndjson`), in three exports, and has con-leche, built from the commit this
repository pins, check every declaration of each. The proofs by evaluation (the walks over the sections, SHA-256
over the two files) are evaluated again by con-leche's kernel. With `--leap`, Leap checks the three exports too,
on one thread, with its smallest work region. On the machine of "Measured", 2026-12-20, from a fresh clone:

| Export | Theorems | Size | con-leche (192 threads) | Leap, `--work-gib 14` | Lean kernel alone |
|---|---:|---:|---|---|---|
| a run of the process and a call of the checker | 12 | 644,085,786 bytes | accepted 42,095 declarations, 1 min 29 s | `verdict 0`, 9 min 14 s | accepts, 23 min 12 s |
| the file `checker/bin/leap-asm` | 8 | 12,519,576 bytes | accepted 2,025 declarations, 13 s | `verdict 0`, 2 min 34 s | accepts, 7 min 46 s |
| the file `checker/bin/leap` | 5 | 12,509,120 bytes | accepted 2,013 declarations, 12 s | `verdict 0`, 2 min 34 s | accepts, 7 min 53 s |

The first export holds the three axioms and no other, the two about the files `propext` and `Quot.sound` only.
The last column is `leanchecker --from-export` on one thread. The script as a whole, with `--leap`: 17 min 47 s,
ending with `con-leche and Leap accept the three exports (25 theorems)`; con-leche's memory peaks at about 66 GB.
The script runs the binary of record, `checker/bin/leap`. Run by hand with the same option, `checker/bin/leap-asm`
gives `verdict 0` on the three exports as well (9 min 38 s, 2 min 29 s, 2 min 43 s).

**Why three exports, and Leap's smallest region.** Leap does not get through one export of all 25 theorems (645 MB)
with its default work region: two runs, one of each binary, were stopped after ten hours without a verdict. Leap
rejects nothing there. The cause is how it keeps its working memory, read from `checker/asm/` and from the
counters of the running process:

- Leap empties its tables only between two declarations, and only when its working memory is three quarters full
  or one of its tables of terms is over 56% full (`drv_fold`, `cap_flush`). The tables of terms are sized from the
  length of the input (`entry_layout`).
- The results of its reductions go to a table of 8,388,608 entries (16,777,216 for an input over 4 GiB) that is
  emptied at those moments and at no other. A result that finds the table full is dropped (`kr_x_put`).
- A proof by evaluation needs those results: without them the same terms are reduced again and again. One SHA-256
  theorem (16 chunks of a file) leaves 847,000 results and 7 million application terms. In that export, with
  the default region, ten of them fill the table of results before any other table is half full. The run of
  `checker/bin/leap` stood at the third such theorem with the table of results full, and its counts of terms did
  not move in more than ten minutes; the run of `leap-asm` stood at the same theorem with the same counts.

In an export of 12.5 MB the table that holds the number terms is small and fills every six SHA-256 theorems, so the
tables are emptied in time. With `--work-gib 14` the working memory is 4.4 GiB and fills first: Leap goes through
the 644 MB export with 8 flushes and the table of results never full (at most 97%, after the one long evaluation
left in it, `table_dirs`). With the default region Leap accepts that export too, half again as slowly (16 min 42 s
against 10 min 54 s, the two measured side by side), and 775 of its declarations are checked with the table of
results full. An evaluation that needs the results does not end in that state (a segment theorem that takes 0.3 s
was stopped after 100 s), so the smallest region is what the script uses.

## One export for the theorems at the bytes

`Capstone.lean` applies the theorems of `Leap/Binary/` to the two theorems they take as premises. That gives nine
theorems with no premise about the checker left (`Leap.Closed.leap_asm_runs`, `leap_asm_sound`, `leap_asm_text`
for the whole run of `leap-asm`; `leap_accept`, `leap_two_step` and their four other forms for a call in the
binary of record). In the source of this repository the two theorems are holes of `Challenge.lean`.
`proof/closed.sh` makes the export in which they are not, and checks it:

```
bash proof/closed.sh proof/proof.ndjson [--more-checkers]
```

1. It exports the nine theorems of `Capstone.lean` with everything their proofs use (`leanexport`). In that
   export the two theorems are holes.
2. `proof/link.py` joins it with `proof.ndjson`: `proof.ndjson` byte for byte, then what the nine theorems add
   to it, with indices after the first's. A declaration that `proof.ndjson` has under the same name is left out,
   so the two theorems are those of `proof.ndjson`, proofs and all; the axiom of a hole is left out too; and of
   the names, levels and expressions of the second export only those that an added declaration reaches are
   written.
3. `lake comparator --config=proof/closed.json` checks the joined export against `Capstone.lean` as `check.sh`
   checks `proof.ndjson` against `Challenge.lean`: each of the nine names has there a theorem of the type stated
   in `Capstone.lean`, over the same definitions, from the three axioms alone, and the Lean kernel accepts every
   declaration of the joined export.
4. With `--more-checkers`, con-leche at the pinned commit checks the export of step 1 with its two holes
   justified by `proof.ndjson` (`--verified --compare`): a second kernel on the nine theorems, which uses neither
   the joined file nor `proof/link.py`.
5. With `--leap`, Leap checks a joined export of three of the nine theorems ("Leap on a joined export" below).

A passing run ends with `CLOSED 9 of 9`. The script that joins is not trusted: the joined file is checked as any
export is, and a declaration of the second export that does not fit what the first declares under the same name
is an error of the kernel.

On the machine of "Measured", 2026-12-20 and 21, with `--more-checkers --leap`: the export of step 1 is 643,230,707
bytes; the joined export is 7,444,241,731 bytes (sha256
`2c3167c0571b9b876b007e86d1a0282d0eec97df35c7266bd0dad134aabb9334`), with the three axioms and no other:
`proof.ndjson` byte for byte, then 19,916 declarations added to its 207,716 (22,075 declarations of the second
export are in `proof.ndjson` already) with the 5,795,301 expressions they reach. `lake comparator` ends with `Your
solution is okay!` after 2 h 54 min, nearly all of it the Lean kernel on one thread. con-leche accepts the 41,992
declarations of the export of step 1 with its two holes justified by `proof.ndjson` (`version5_accept`,
`version5_two_step`), in 10 min 11 s on 192 threads. The whole run, with the steps for Leap below: 4 h 2 min, peak
memory 205 GB (con-leche's), ending with `CLOSED 9 of 9`. Run by hand on the joined export itself, con-leche accepts
its 220,469 declarations in 8 min 58 s (`con-leche --verified`, 201 GB).

**Leap on a joined export.** With its default layout Leap takes at most 134,217,728 (2^27) expressions in one file
(`entry_layout`), and `proof.ndjson` has 129,604,626. The joined export of the nine has 135,399,927, so Leap
declines it in under a minute (`verdict 2`, which is not a rejection), with any work region up to 256 GiB. The six
`_sound` and `_text` theorems account for 5.2 million of the 5.8 million expressions the nine add: they use
con-leche's proof that what it accepts holds no proof of `False`, which the six theorems of `proof.ndjson` do not.
The three theorems that say that con-leche accepts (`leap_asm_runs`, `leap_accept`, `leap_two_step`) add 633,409
expressions. With `--leap`, `proof/closed.sh` joins those three with `proof.ndjson` (`closed-accept.ndjson`:
7,111,149,021 bytes, sha256 `160e6bdce7e305cfc11b02a47870959db5d1b6181d226e088a21c5c1d033e7db`, 209,053
declarations, 130,238,035 expressions, the three axioms) and runs Leap on the file with `--work-gib 18`: `verdict 0`
after 35 min 52 s on one thread. So Leap, the program these theorems are about, accepts a proof with no hole that
every run of `leap-asm` at its bytes ends, with the status 0 only if con-leche accepts the FILE. The script runs the
binary of record, `checker/bin/leap`. Run by hand on the same file with the same option, `checker/bin/leap-asm`, the
binary of `leap_asm_runs`, gives `verdict 0` as well (35 min 37 s): an exit with the status 0 of a run that the
theorem it has just checked is about. With `--more-checkers`, con-leche checks that the file proves the three
theorems as `Capstone.lean` states them (`--compare`: 24,266 declarations accepted, the two holes justified by the
209,053 declarations of the file, 10 min 8 s). The Lean kernel has not replayed this second file; it replays the
first, which holds the same three theorems among its nine. For the other six theorems Leap checks the two halves in
two files: `proof.ndjson` proves their two premises, and the first export of "The theorems proved in source" proves
the six from those premises.

Why 18: it is the smallest region with which Leap gets through `proof.ndjson` (with 14, 16 and 17 GiB it ends with
`verdict 3` after two to four minutes, at one declaration that needs more working memory), and Leap empties a
smaller region more often, which keeps its table of results from filling during the proofs by evaluation that the
three theorems add ("The theorems proved in source" above). In this run that table was at most 84% full, and at most
68% during the added declarations. With 19 GiB Leap accepts the file as well, and on an earlier version of it Leap
accepted with 18, 19, 20 and the default 21 GiB (37 to 42 min). From 264 GiB on Leap uses another layout
(`entry_layout`), which never empties its tables: with 512, 1,024 and 2,048 GiB it ends with `verdict 3` after about
7 min, on `proof.ndjson` alone as well (6 min 18 s with 512 GiB). The machine has 743 GB of memory, so these limits
are Leap's own.

## The binaries

`(cd checker/bin && sha256sum -c SHA256SUMS)` checks the binary of record, `checker/bin/leap`, against its recorded sha256.
`bash checker/remake.sh . <a new folder>` assembles the binary again from the assembly files (GNU as 2.41, GNU ld 2.41,
gcc 11.5.0 for the harness, llvm-objdump) and compares the sha256 of what it made with `checker/bin/MADE-FROM.tsv`, with
`checker/bin/SHA256SUMS` and with `checker/bin/leap`; a passing run ends with `PASS 1 of 1`. The bytes depend on the versions of those tools. That a
binary is the assembly files assembled is tested by this, not proved.
