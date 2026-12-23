# Checking the proof

Leap is a program that checks files of Lean proofs, and there is a theorem about it. This page is for checking that
theorem on your own machine. `README.md` explains what it says: if the program `checker/bin/leap` ends with the exit
status 0, then con-leche accepts the file it read, too, the theorems and definitions in it have a model in every set
theory, and none of them proves `False`. A smaller, additional theorem is checked with it. The names you will meet:

- **con-leche**, a proof checker written in Lean. It has two parts here: the statement is written with its definitions
  (what a file says, what a model is), and its program is the second checker of our proof.
- **Kraken**, a Lean model of x86-64: what an instruction does. A copy is in `kraken/`.
- **The export**: the theorem with everything it rests on, down to Lean's own library, in one file for proof checkers.
- **`check.conf`**: what the check expects: the statement, the SHA-256 of the program, the versions of con-leche and
  Kraken. The check fails if it finds something else.

## In short

The check builds and runs the code of this repository on your machine, as every Lean build does. Eight is the number of
threads for con-leche.

```
git clone https://github.com/leanprover/leap && cd leap
./check.sh --jobs=8
```

If all is well, the last line is this, and the exit status is 0:

```
CHECKED: Leap.sound, and the additional theorem Leap.safe (built from nothing; axioms Classical.choice Quot.sound propext; its export accepted by con-leche and by Leap)
```

You need:

- Linux on x86-64, `git`, `python3`, a network connection for the first run, and
  [elan](https://github.com/leanprover/elan), which fetches Lean 4.37.0. Lake, Lean's build tool, fetches con-leche.
- About 35 GB of disk: the built tree 21 GB, the export and the logs 9, Lean 4.
- Memory: about 45 GiB for the last steps, where con-leche with 8 workers and Leap run side by side. The build needs
  more the more files Lean compiles at once, one per hardware thread; with 64 at once the peak was 62 GiB.
  `LEAN_NUM_THREADS=16 ./check.sh --jobs=8` holds it to 16 at once. We have not measured a small machine.
- Time: about an hour and a half on a machine with 192 hardware threads ("Measured", below).

While it runs, compare this part of the screen, word for word; it is what the check leaves to your eyes:

```
check: 3 statement: as Lean reads it:
    Leap.sound : System.Platform.numBits = 64 →
      Leap.Soundness Leap.binary 96609992827879962152182510971695593076071138582271590346521265469149207164285
check: 3 statement: the files of this repository that it is read with, for you to read:
    Leap.Headline.File Leap.Headline.Process Leap.Headline.Statement Leap.Start.CommandLine Leap.Start.Os
    Leap.Bytes.Decode Leap.Bytes.Sha256 Leap.Bytes.Section
check: 3 statement: beside them 7 files of data, which hand on constants and nothing else, and files of con-leche and Kraken
check: 3 statement: axioms: Classical.choice Quot.sound propext
check: 3 statement: as Lean reads it:
    Leap.safe : System.Platform.numBits = 64 → Leap.Safety Leap.binary
check: 3 statement: the files that it is read with and the main statement is not, for you to read:
    Leap.Headline.Safety ConLecheStatement.TwoCalls ConLecheStatement.Text ConLecheStatement.Heap
    ConLecheStatement.KrakenWP.Host ConLecheStatement.KrakenWP.Infix
check: 3 statement: axioms: Classical.choice Quot.sound propext
```

First comes the main theorem. The part before the arrow says that Lean is a 64-bit program, as it is on every 64-bit
system. `Leap.binary` is `checker/bin/leap`, and `Leap.Soundness` is what the theorem says of it. The number is its
SHA-256, which is `d59751742680a103be11f3cf18caf96f8db45ac655ac9820aaff255b9615757d` in the usual hexadecimal form.
(`python3 -c "print(0xd597...)"`, with all 64 digits, prints the decimal one.) Then comes the additional theorem. (Above
each statement the script also prints it as `check.conf` has it, with `_root_.` before the names and `.{w}` behind one.)

## What the check does

| Step | What runs | What it shows |
|---|---|---|
| 1 binary | `sha256sum` | the program on your disk is the one that `check.conf` names; step 7 runs the copy that was hashed |
| 2 build | `lake build`, from nothing | Lean accepts every proof and warns of no `sorry`; con-leche is at the commit, and Kraken's folder has the SHA-256, that `check.conf` gives |
| 3 statement | `lean`, on short files that the script writes | the statement is the one of `check.conf`, with the SHA-256 of the program on your disk in it. Lean reads it in a file that can see only the files listed under "What it leaves to you", con-leche and Kraken, so nothing else in this repository can change what it means. The theorem rests on the three standard axioms and no other. The additional theorem is held in the same way, in a file of its own |
| 4 export | `leanexport`, which comes with Lean | the export is made, with both theorems and all that they rest on; the script finds the same three axioms in it and no other |
| 5 con-leche | con-leche, built from its commit | a second checker, with checking code of its own, accepts every declaration of the export; the script compares the two counts. (Like Lean's kernel it runs on Lean's runtime.) |
| 6 comparison | con-leche, `--compare` | each of the two theorems in the export has its statement of step 3, over the same definitions. A notation or a coercion in some other file could make a statement look right and mean something else; this step rules it out |
| 7 leap | `checker/bin/leap` | Leap accepts the export of its own proof. This is one voice more: the theorem does not need it |

Step 7 runs at the same time as 5 and 6. `--lean-kernel` adds a step 8, Lean's kernel once more, on the export
(`leanchecker --from-export`, one thread).

| Exit status | Last line | Meaning |
|---:|---|---|
| 0 | `CHECKED: ...` | every step passed |
| 1 | `FAILED` | a step refuses (another statement, another axiom, a checker that rejects), or the build could not be done: the network, a full disk and too little memory end this way too. The log that the script names says which |
| 2 | | a tool is missing or could not run, or the clone holds compiled files of an earlier run; no verdict |
| 3 | `NOT CONFIRMED: ...` | Lean accepts the theorem; con-leche or Leap gave no answer on the export. If only Leap's is missing, Lean and con-leche have both checked the proof |

**Options.** `--jobs=N`: con-leche's worker threads (without it, one per hardware thread). `--out=<folder>`: where the
logs and the export go; the script removes nothing. `--incremental`: go on from an earlier build. That trusts the
compiled files that lie there, and the last line then says so. Without it the script checks the source from nothing,
and it stops (exit status 2) in a clone that holds compiled files: after a run that broke off, take a fresh clone or
go on with `--incremental`.

**If con-leche gives no answer.** With 8 workers it took 13 minutes on this export. With very many threads it
can be aborted where the address space is limited (192 threads under 24 GiB); the script then says `NOT CONFIRMED`.
With more than one worker it can also run on without an answer when a file is wrong; the script waits, so stop it
yourself when it has taken several times as long as in "Measured". In both cases `./check.sh --incremental --jobs=1`
goes on from your own build and decides, more slowly and with less memory. The script never says `CHECKED` without
con-leche's answer.

## What it leaves to you

The check establishes that the theorem holds. It pins the words of the statement, in `check.conf`; what the
definitions under these words say is yours to read. In this order:

| Read | Lines | What it is |
|---|---:|---|
| `Leap/Headline/File.lean` | 95 | a file as Lean data: its bytes, and what its own headers say (the first instruction, the parts that are loaded) |
| `Leap/Start/Os.lean` | 139 | the contract of the six system calls |
| `Leap/Start/CommandLine.lean` | 55 | how a command line lies in memory; which argument is FILE |
| `Leap/Headline/Process.lean` | 118 | one step of the process (fetch, decode, run; or a system call), its start and its exit |
| `Leap/Headline/Statement.lean` | 68 | `Soundness`: what the theorem says of a file |
| `Leap/Bytes/Decode.lean` | 369 | the decoder of the instruction bytes |
| `Leap/Bytes/Sha256.lean` | 253 | SHA-256 |
| `Leap/Bytes/Section.lean` | 165 | names for parts of a file; you can skip it: the statement does not use them. It is here because the file with the bytes imports it |
| `Leap/Bytes/Binary/Data.lean`, `Rows0.lean` to `Rows5.lean` | - | the bytes of the binary, too long to read. You do not have to: no file above imports them, and the script asks Lean what their compiled form hands on: constants, and nothing that could change how the statement is read (no notation, instance, attribute or option) |

(Lines with their comments; 1,262 together.) The theorem itself, `Leap.sound` in `Leap/Headline.lean`, is the
statement shown under "In short": if Lean is a 64-bit program, then `Soundness` of the binary and its SHA-256. These
files name definitions of two other projects:

| Project | Definitions reached | What they are |
|---|---:|---|
| Kraken: `X64/Syntax`, `X64/Semantics`, `X64/SIMD`, `X64/Sha256`, `BitVec`, `OmniSemantics`, `Effects`, `Mem`, `Layout`, `ToBytes` | 645 | what an instruction does; what "every run comes to" means (`Eventually`) |
| con-leche, the conclusion: `IsModel`, `Kernel/` (expressions, levels, names, the built-in constants), `SetTheory/`, `SetModel/Ops` | 507 | what a declaration is; what a set theory is; what a model is |
| con-leche, the parser: `Frontend/ExportC`, `Frontend/Scan/`, `Frontend/Export`, `Frontend/IdTable`, `Cached/ExprNodes` | 749 | how the bytes of an export are read as declarations |
| con-leche, the checking function: `Kernel/CheckDecl` and what it uses, the prelude and the pinned definitions | 2,236 | what "con-leche's plain checking function accepts" means |

(Counted by a walk from `Soundness` through types and definitions; what Lean makes by itself for a type or a
definition, such as a type's recursor, is counted too.) You need not read all of this. The parser is long, and
con-leche's own theorem about a file takes it as given too. The checking function is longer still; it stands below one
line of the statement, the one with `checkDeclsPure`, which a reader can skip (`README.md`).

Nothing else enters the meaning of the theorem. The script shows it: in step 3 Lean reads the statement in a file that
sees these files of the repository, con-leche and Kraken, and no other, and in step 6 con-leche compares it with the
theorem of the export.

You do not read the bytes: the theorem states their SHA-256, Lean's kernel computes it, and step 3 puts the number of
the file on your disk in its place.

The files that the screen names ("In short") have to be the ones of the first table.

**The additional theorem.** `README.md` names a second, smaller statement about the same binary: on its way to the
exit the process writes only to memory of its own, and reads only that, its own program file and its command line. The
theorem is `Leap.safe` in `Leap/Headline/Safe.lean`, and the script checks it in the same run. Lean reads its
statement with six files more than the main one: `Leap/Headline/Safety.lean`, and five of `ConLecheStatement/`, a
package of definitions for statements about programs in Kraken's model. To know what it says, read `Leap.Safety` in
`Safety.lean` (104 lines) on top of the first table, and two definitions in `ConLecheStatement/TwoCalls.lean`,
`V2.AllP` and `V2.SpanIn`; nothing else in these five enters it. The main theorem does not need the additional one.

What the check trusts: that the processor and Linux do what the statement's definitions say of them (`README.md`,
"What you trust"); that Lean's kernel and con-leche do not make the same mistake (Leap's own answer adds a third
voice, and this theorem is about it); that Lean's front end reads the statement as you do; Lean's exporter, which
writes what the two checkers read; and con-leche's comparison (step 6). The build runs the code of this repository on
your machine, outside any sandbox. Such code could also change the answer: the check finds mistakes, not a repository
made to deceive it.

## By hand

The main steps without the script, for the main theorem:

```
sha256sum checker/bin/leap
lake build
echo 'import Leap.Headline
universe w
example : System.Platform.numBits = 64 → Leap.Soundness.{w} Leap.binary 0xd59751742680a103be11f3cf18caf96f8db45ac655ac9820aaff255b9615757d := @Leap.sound
#print axioms Leap.sound' > /tmp/statement.lean && lake env lean /tmp/statement.lean
lake env leanexport Leap.Headline -- Leap.sound > headline.ndjson
lake build @con-leche/con-leche
.lake/packages/con-leche/.lake/build/bin/con-leche --verified -- headline.ndjson
checker/bin/leap headline.ndjson --work-gib 26
```

con-leche ends with `con-leche: accepted <n> declarations (--verified)`. Compare n (264,356 for this export, which
holds the main theorem alone) with the number of declarations in the file, `grep -c -E
'^\{"(thm|def|opaque|axiom|inductive|quot)"' headline.ndjson`; it must not be 0: `leanexport` ends with the status 0
for a name that does not exist, and a checker accepts an empty file. Leap exits with the status 0 (`echo $?`).
con-leche uses every hardware thread here: with 192 it took 65 GiB. With `--jobs=8` in front of the `--` it takes 31
GiB. For both theorems in one export: `lake env leanexport Leap.Headline Leap.Headline.Safe -- Leap.sound Leap.safe >
both.ndjson`.

The `example` above is a first comparison only: Lean reads it with everything that the files of the proof declare. The
comparison of step 6. The file in it carries only the statement, so its proof is left out with `sorry`, and Lean warns
of that; the proof is in the export:

```
mkdir /tmp/statement
echo 'import Leap.Headline.Statement
import Leap.Bytes.Binary.Data
universe w
theorem _root_.Leap.sound : System.Platform.numBits = 64 → Leap.Soundness.{w} Leap.binary 0xd59751742680a103be11f3cf18caf96f8db45ac655ac9820aaff255b9615757d := sorry' > /tmp/statement/LeapStatement.lean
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
expressions, so Leap needs a work region of 26 GiB or more for it, and less than 264. With less, Leap declines
the file (its exit status 2), and `check.sh` says `NOT CONFIRMED`. With more, Leap never empties its tables, and on an
export of this size it may give no answer. Neither is a rejection. `check.conf` says 26; with it a run on an export of
this size touched 13.5 GiB of memory.

## The binary

```
bash checker/build-start.sh checker/asm <a new file> --layout none
```

assembles and links the binary again from `checker/asm/` and `checker/start/`, twice, and compares the two (a few
seconds). `cmp <a new file> checker/bin/leap` then prints nothing: the bytes are the same. It needs python3,
llvm-objdump, objcopy, and GNU as and ld, 2.41 where we made it: the bytes depend on their versions. (`--layout none`
leaves out a comparison with a table that is not in this repository.) The check of the theorem does not need this: the
theorem is about the bytes, however they were made.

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

It takes about a minute and ends with `planted: 119 of 119 as required`.

## Measured

`LEAN_NUM_THREADS=64 ./check.sh --jobs=8` has run on the files of this repository from nothing to its last line,
`CHECKED`, on a machine with an AMD EPYC 9R14, 192 hardware threads and 1.5 TB of memory, Amazon Linux 2023. Other
work ran beside it, so the times are upper bounds.

| Step | Time | Peak memory | Note |
|---|---:|---:|---|
| 2 build, from nothing | 46 min | 62 GiB | 64 threads |
| 4 export | 11 min | 20 GiB | both theorems: 264,727 declarations, 9.0 GB |
| 5 con-leche | 13 min | 31 GiB | 8 workers |
| 6 comparison | 12 min | 30 GiB | con-leche once more on the same file |
| 7 leap | 5 min | 13.5 GiB | one thread, `--work-gib 26`; beside 5 |
| the whole check | 84 min | | |
