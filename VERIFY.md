# Checking the proof

This page is for checking, on your own machine, the theorem that `README.md` explains: if the program
`checker/bin/leap` ends with the exit status 0, then con-leche accepts the file it read, too, the theorems and
definitions in it have a model in every set theory, and none of them proves `False`. The names you will meet:

- **con-leche**, a proof checker written in Lean. It has two parts here: the statement is written with its definitions
  (what a file says, what a model is), and its program is the second checker of our proof.
- **Kraken**, a Lean model of x86-64: what an instruction does. A copy is in `kraken/`.
- **The export**: the theorem with everything it rests on, down to Lean's own library, in one file for proof checkers.
- **`check.conf`**: what the check expects: the statement, the SHA-256 of the program, the versions of con-leche and
  Kraken. The check fails if it finds something else.

## In short

```
git clone https://github.com/leanprover/leap && cd leap
./check.sh --jobs=8
```

If all is well, the last line is this, and the exit status is 0:

```
CHECKED: Leap.sound (built from nothing; axioms Classical.choice Quot.sound propext; its export accepted by con-leche and by Leap)
```

You need:

- Linux on x86-64, `git`, `python3`, a network connection for the first run, and
  [elan](https://github.com/leanprover/elan), which fetches Lean 4.37.0. Lake, Lean's build tool, fetches con-leche.
- About 45 GB of disk.
- Memory: about 35 GB for the last steps, and for the build more, the more files Lean compiles at once: one per
  hardware thread, and with 192 threads the peak was 267 GiB. `LEAN_NUM_THREADS=16 ./check.sh --jobs=8` holds it to 16
  at once. We have not measured a small machine.
- Time: about an hour and a half on a machine with 192 hardware threads ("Measured", below).

While it runs, look at the statement that it shows. It comes twice: as `check.conf` has it (there with `_root_.`
before the names and `.{w}` behind one), and then "as Lean reads it". The second has to be this:

```
Leap.sound : System.Platform.numBits = 64 →
  Leap.Soundness Leap.binary 11294796187737137142070550204897407253625468509841839509056454515417371873369
```

The part before the arrow says that Lean is a 64-bit program, as it is on every 64-bit system. `Leap.binary` is
`checker/bin/leap`, and `Leap.Soundness` is what the theorem says of it. The number is its SHA-256, which is
`18f8a0cae7351e74e5b6744ef0838cc3a66738dc7f16bde618618b8f7e639059` in the usual hexadecimal form.

## What the check does

| Step | What runs | What it shows |
|---|---|---|
| 1 binary | `sha256sum` | the program on your disk is the one that `check.conf` names; step 7 runs the copy that was hashed |
| 2 build | `lake build`, from nothing | Lean accepts every proof and warns of no `sorry`; con-leche is at the commit, and Kraken's folder has the SHA-256, that `check.conf` gives |
| 3 statement | `lean`, on two short files that the script writes | the statement is the one of `check.conf`, with the SHA-256 of the program on your disk in it. Lean reads it in a file that can see only the files listed under "What it leaves to you", con-leche and Kraken, so nothing else in this repository can change what it means. The theorem rests on the three standard axioms and no other |
| 4 export | `leanexport`, which comes with Lean | the export is made; the script finds the same three axioms in it and no other |
| 5 con-leche | con-leche, built from its commit | a second checker, with checking code of its own, accepts every declaration of the export; the script compares the two counts. (Like Lean's kernel it runs on Lean's runtime.) |
| 6 comparison | con-leche, `--compare` | the theorem in the export has the statement of step 3, over the same definitions. A notation or a coercion in some other file could make a statement look right and mean something else; this step rules it out |
| 7 leap | `checker/bin/leap` | Leap accepts the export of its own proof. This is one voice more: the check does not need it |

Step 7 runs at the same time as 5 and 6. `--lean-kernel` adds a step 8, Lean's kernel once more, on the export
(`leanchecker --from-export`, one thread).

| Exit status | Last line | Meaning |
|---:|---|---|
| 0 | `CHECKED: ...` | every step passed |
| 1 | `FAILED` | a step refuses (another statement, another axiom, a checker that rejects), or the build could not be done: the network, a full disk and too little memory end this way too. The log that the script names says which |
| 2 | | a tool is missing or could not run; no verdict |
| 3 | `NOT CONFIRMED: ...` | Lean accepts the theorem; con-leche or Leap gave no answer on the export |

**Options.** `--jobs=N`: con-leche's worker threads (without it, one per hardware thread). `--out=<folder>`: where the
logs and the export go; the script removes nothing. `--incremental`: go on from an earlier build. That trusts the
compiled files that lie there: only a run without it, in a clone without compiled files, checks the source.

**If con-leche gives no answer.** With 8 workers it took 12 minutes on this export. With very many threads it can be
aborted where the address space is limited (192 threads under 24 GiB); the script then says `NOT CONFIRMED`. With more
than one worker it can also run on without an answer when a file is wrong; the script waits, so stop it yourself. In
both cases `./check.sh --incremental --jobs=1` goes on from your own build and decides: about 100 minutes, 12 GB. The
script never says `CHECKED` without con-leche's answer.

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

(Lines with their comments.) The theorem itself, `Leap.sound` in `Leap/Headline.lean`, is the one line shown above: if
Lean is a 64-bit program, then `Soundness` of the binary and its SHA-256. These files name definitions of two other
projects:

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

Look at two things on the screen: the statement under "as Lean reads it" has to be the one under "In short", with the
full names `System.Platform.numBits`, `Leap.Soundness` and `Leap.binary`; and the list of files under it has to be the
list above.

What the check trusts: that the processor and Linux do what the statement's definitions say of them (`README.md`,
"What you trust"); that Lean's kernel and con-leche do not make the same mistake (Leap's own answer adds a third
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
comparison of step 6. The file in it carries only the statement, so its proof is left out with `sorry`, and Lean warns
of that; the proof is in the export:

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

`check.sh` has run on the files of this repository and ended with `CHECKED`, on an AMD EPYC 9R14 machine with 192
hardware threads and 1.5 TB of memory, Amazon Linux 2023, beside other work, so that the times are upper bounds. That
run went on from compiled files; a build from nothing was run apart and gave the same export, byte for byte.

| Step | Time | Peak memory | Note |
|---|---:|---:|---|
| 2 build, from nothing | 47 min | at most 267 GiB | with `LEAN_NUM_THREADS=70`; the memory is that of a larger tree on all 192 threads |
| 4 export | 10 to 21 min | 21 GB | 246,933 declarations, 8.3 GB |
| 5 con-leche | 12 min | 19 GB | 8 workers |
| 6 comparison | 11 min | 19 GB | con-leche once more on the same file |
| 7 leap | 21 min | 15 GB | one thread, `--work-gib 26`; beside 5 and 6 |
| the whole check | about 90 min | | added up: the build, the export, 5 and 6 |
