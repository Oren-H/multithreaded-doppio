# Checking the proof

The whole proof is Lean source: this repository, with a copy of Kraken in `kraken/`, and con-leche, which Lake
fetches at a pinned
commit. This page says how to check it, what a passing check establishes, and what is left for you to read.

## In short

```
git clone https://github.com/leanprover/leap && cd leap
./check.sh
```

A passing run ends with a line that begins with `CHECKED:` and exits with 0. It needs Linux on x86-64,
[elan](https://github.com/leanprover/elan) (Lake then fetches Lean 4.37.0, named in `lean-toolchain`), `git`,
`python3`, a network connection for the first run (Lake fetches con-leche), about 45 GB of disk (Lean
and the export with it), and memory for the build: Lake starts one Lean per hardware thread, and with 192 of them the
build has had a peak of 267 GiB. On the machine of "Measured" below the whole check takes about an hour and a half.

## What the check does

| Step | What runs | What it establishes |
|---|---|---|
| 1 binary | `sha256sum` | `checker/bin/leap` is the file that `check.conf` names. A copy is made first: what is hashed is what runs in step 7 |
| 2 build | `lake build`, from nothing | Lean accepts every proof, and warns of no `sorry`. con-leche and Kraken, the two projects the statement is written with, are those of `check.conf`: an address and a commit, or a folder and the SHA-256 of all its files |
| 3 statement | `lean`, on two short files that the script writes | the statement of `check.conf`, with the SHA-256 of the file on your disk in it, is read by Lean in a file that sees no other file of this repository than those of the list below, which the script prints: Lake names the files, and they have to be those of `check.conf`. The screen shows the statement as Lean reads it, with every name in full: look at it. The theorem rests on `propext`, `Quot.sound`, `Classical.choice` and no other axiom |
| 4 export | `leanexport` | one file with the theorem and everything it rests on, down to Lean's own library, as the terms a kernel checks; again those three axioms and no other |
| 5 con-leche | con-leche, built from the address and commit in `check.conf` | a second checker accepts every declaration of the export; its checking code is separate from Lean's kernel (both use Lean's runtime). The script compares the number it accepted with the number the export holds |
| 6 comparison | con-leche, `--compare` | the theorem of the export has the statement of step 3, over the same definitions: nothing that a file outside the list declares (a notation, a coercion) can have changed how it is read |
| 7 leap | the copy of `checker/bin/leap` | the program the theorem is about accepts the export of its own proof |

Step 7 runs beside 5 and 6. `--lean-kernel` adds a step 8: Lean's kernel once more, on the export, apart from the
build (`leanchecker --from-export`, one thread).

The export is made on the spot from the build and is only the input of the checkers. It is not distributed and nothing
depends on a copy of it.

Options: `--jobs=N` gives con-leche N worker threads (by default one per hardware thread; fewer threads need less
memory), `--incremental` goes on from an earlier build instead of refusing it, `--out=<folder>` says where the logs
and the export go. The script removes nothing: the folder it names at the end is yours to keep or delete. A build from
nothing means a clone without a `.lake` folder and without compiled files; that is why a second run needs
`--incremental`. That second run trusts what lies in `.lake`: only a run without `--incremental` is a check of the
source.

con-leche starts one worker per hardware thread. It can end without an answer: where the address space is limited,
many threads abort it (192 threads under a limit of 24 GiB do, 8 do not), and with more than one worker it can go on
without an answer on a file that one worker rejects at once. The script sets it no time limit of its own: it says `NOT
CONFIRMED` after an abort and waits as long as con-leche runs, and says `CHECKED` in neither case. Then run
`./check.sh --incremental --jobs=1`: the same check, slower, with less memory. On an export of this size con-leche
took 108 minutes and 12 GB of memory with one worker, and 14 minutes and 18 GB with 8.

| Exit status | Last line | Meaning |
|---:|---|---|
| 0 | `CHECKED: ...` | every step passed |
| 1 | `FAILED` | a step refuses: another statement, an axiom, a checker that rejects; or the build could not be done (the network, the disk and the memory are causes too): read the log |
| 2 | | a tool is missing or could not run; no verdict |
| 3 | `NOT CONFIRMED: ...` | Lean accepts the theorem, and con-leche or Leap gave no verdict on the export (it declined, or ran out of memory) |

## What it leaves to you

The check establishes that the theorem holds. It pins the words of the statement, in `check.conf`; what the
definitions under these words say is yours to read. In this order:

| Read | Lines | What it is |
|---|---:|---|
| `Leap/Headline/File.lean` | 95 | a file as Lean data: its bytes, and what its own headers say (the first instruction, the parts that are loaded) |
| `Leap/Start/Os.lean` | 137 | the contract of the six system calls |
| `Leap/Start/CommandLine.lean` | 55 | how a command line lies in memory; which argument is FILE |
| `Leap/Headline/Process.lean` | 116 | one step of the process (fetch, decode, run; or a system call), its start and its exit |
| `Leap/Headline/Statement.lean` | 68 | `Soundness`: what the theorem says of a file |
| `Leap/Bytes/Decode.lean` | 360 | the decoder of the instruction bytes |
| `Leap/Bytes/Sha256.lean` | 253 | SHA-256 |
| `Leap/Bytes/Section.lean` | 165 | names for parts of a file; the statement does not use them, but the file with the bytes imports it |
| `Leap/Bytes/Binary/Data.lean`, `Rows0.lean` to `Rows5.lean` | - | the bytes of the binary, too long to read. You do not have to: no file above imports them, and the script asks Lean what their compiled form hands on: constants, and nothing that could change how the statement is read (no notation, instance, attribute or option) |

(Lines with their comments.) The theorem itself, `Leap.sound` in `Leap/Headline.lean`, is one line: `Soundness` of the
binary and its SHA-256. These files name definitions of two other projects:

| Project | Definitions reached | What they are |
|---|---:|---|
| Kraken: `X64/Syntax`, `X64/Semantics`, `X64/SIMD`, `X64/Sha256`, `X64/BitVec`, `OmniSemantics`, `Effects`, `Mem`, `Layout`, `ToBytes` | 556 | what an instruction does; what "every run comes to" means (`Eventually`) |
| con-leche, the conclusion: `IsModel`, `Kernel/` (expressions, levels, names, the built-in constants), `SetTheory/`, `SetModel/Ops` | 507 | what a declaration is; what a set theory is; what a model is |
| con-leche, the parser: `Frontend/ExportC`, `Frontend/Scan/`, `Frontend/Export` and three more | 749 | how the bytes of an export are read as declarations |
| con-leche, the checking function: `Kernel/CheckDecl` and what it uses, the prelude and the pinned definitions | 2,236 | what "con-leche's plain checking function accepts" means |

(Counted by a walk from `Soundness` through types and definitions; what Lean makes by itself for a type or a
definition, such as a type's recursor, is counted too.) The parser is long; con-leche's own theorem about a file takes
it as given too. The checking function is longer still; it stands below one line of the statement, which a reader can
skip (`README.md`).

Nothing else enters the meaning of the theorem. The script shows it: in step 3 Lean reads the statement in a file that
sees these files of the repository, con-leche and Kraken, and no other, and in step 6 con-leche compares it with the
theorem of the export.

You do not read the bytes: the theorem states their SHA-256, Lean's kernel computes it, and step 3 puts the number of
the file on your disk in its place.

Look at two things on the screen: the statement under "as Lean reads it" has to be the one you expect, with the full
names `System.Platform.numBits`, `Leap.Soundness` and `Leap.binary` and no other; and the list of files under it has
to be the list above.

What the check trusts: that Lean's kernel and con-leche do not make the same mistake (Leap's own answer adds a third
voice, and this theorem is about it); that Lean's front end reads the statement as you do; and Lean's exporter, which
writes what the two checkers read. The build runs the code of this repository on your machine, outside any sandbox.
Such code could also change the answer: the check finds mistakes, not a repository made to deceive it.

## By hand

Each step without the script:

```
sha256sum checker/bin/leap
lake build
echo 'import Leap.Headline
universe w
example : System.Platform.numBits = 64 → Leap.Soundness.{w} Leap.binary 0x18f8a0cae7351e74e5b6744ef0838cc3a66738dc7f16bde618618b8f7e639059 := @Leap.sound
#print axioms Leap.sound' > /tmp/statement.lean && lake env lean /tmp/statement.lean
lake env leanexport Leap.Headline -- Leap.sound > headline.ndjson
lake build @con-leche/con-leche
.lake/packages/con-leche/.lake/build/bin/con-leche --verified -- headline.ndjson
checker/bin/leap headline.ndjson --work-gib 26
```

con-leche ends with `con-leche: accepted <n> declarations (--verified)`. Compare n with the number of declarations in
the file, `grep -c -E '^\{"(thm|def|opaque|axiom|inductive|quot)"' headline.ndjson`; it must not be 0: `leanexport`
ends with the status 0 for a name that does not exist, and a checker accepts an empty file. Leap exits with the status
0 (`echo $?`).

The `example` above is a first comparison only: Lean reads it with everything that the files of the proof declare. The
comparison of step 6:

```
mkdir /tmp/statement
echo 'import Leap.Headline.Statement
import Leap.Bytes.Binary.Data
universe w
theorem _root_.Leap.sound : System.Platform.numBits = 64 → Leap.Soundness.{w} Leap.binary 0x18f8a0cae7351e74e5b6744ef0838cc3a66738dc7f16bde618618b8f7e639059 := sorry' > /tmp/statement/LeapStatement.lean
lake env lean -R /tmp/statement -o /tmp/statement/LeapStatement.olean /tmp/statement/LeapStatement.lean
LEAN_PATH=/tmp/statement lake env leanexport LeapStatement -- Leap.sound > statement.ndjson
.lake/packages/con-leche/.lake/build/bin/con-leche --verified --compare -- statement.ndjson headline.ndjson
```

It must end with the line `con-leche: theorem Leap.sound justified by the solution`. (Without `_root_` Lean reads the
statement inside the namespace `Leap`, where a constant of the proof's files could take the place of one that is
meant.)

Lean's toolchain has a `con-leche` of its own; call the one of the build by its path, as above.

## The work region of Leap

`check.conf` gives Leap's arguments in the line `leap-arguments`. The export of this proof holds more than 134 million
expressions, so Leap needs a work region of 26 GiB or more for it, and less than 264: below 26 it declines the file
(exit status 2), from 264 on it never empties its tables, which then have to hold the whole file, and it gives up
(exit status 3). Neither is a rejection. `check.conf` says 26; with it a run on an export of this size touched 15 GB
of memory.

## The binary

```
bash checker/build-start.sh checker/asm <a new file> --layout none
```

assembles and links the binary again from `checker/asm/` and `checker/start/`, twice, and compares the two; the file
has to be equal to `checker/bin/leap` byte for byte (a few seconds). It needs python3, llvm-objdump, objcopy, and GNU
as and ld, 2.41 where we made it: the bytes depend on their versions. (`--layout none` leaves out a comparison with a
table that is not in this repository.) The check of the theorem does not need this: the theorem is about the bytes,
however they were made.

The Lean files about the bytes (`Leap/Bytes/Binary/`) are made from the binary by a program too. In a built tree

```
bash checker/bytes-layer.sh --check
```

makes them again in another folder, compares them, and ends with `bytes-layer: PASS`. The theorem does not rest on
that program: Lean's kernel checks every one of these files.

## The test of the script

`tools/check-planted/planted.py` runs `check.sh` on a small project with right theorems and with theorems, binaries,
tools and settings that are wrong in one way each, and compares its answers with what they must be. After a run of
`./check.sh`, which builds con-leche:

```
python3 -I tools/check-planted/planted.py <a new folder> --check check.sh --leap checker/bin/leap --packages .lake/packages
```

It takes about a minute and ends with `planted: 88 of 88 as required`.

## Measured

An AMD EPYC 9R14 machine with 192 hardware threads and 1.5 TB of memory, Amazon Linux 2023, Lean 4.37.0. The steps
were measured one by one, beside other work, so the times are upper bounds; and on this project's working tree, which
has the same theorem and holds more files than this one:

| Step | Time | Peak memory | Note |
|---|---:|---:|---|
| 2 build | at most 41 min | at most 267 GiB | from nothing; the build measured was one of more files |
| 4 export | 13 min | 21 GB | about 8.3 GB, about 247,000 declarations |
| 5 con-leche | 14 min | 18 GB | 8 workers, on an export of the same size |
| 6 comparison | - | - | con-leche once more on the same file; not measured apart |
| 7 leap | 24 min | 15 GB | one thread, `--work-gib 26`; beside 5 and 6 |
| the whole run | about 90 min | at most 267 GiB | added up |
