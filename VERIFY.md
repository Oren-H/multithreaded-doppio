# Checking the proof

Doppio is a program that checks files of Lean proofs, and there is a theorem about it. This page is for checking that
theorem on your own machine. `README.md` explains what it says: if the program `checker/bin/doppio` ends with the exit
status 0, then con-leche accepts the file it read, too, the theorems and definitions in it have a model in every set
theory, and none of them proves `False`. The names you will meet:

- **con-leche**, a proof checker written in Lean. It has two parts here: the statement is written with its definitions
  (what a file says, what a model is), and its program is the second checker of our proof.
- **Kraken**, a Lean model of x86-64: what an instruction does. A copy is in `kraken/`.
- **The export**: the theorem with everything it rests on, down to Lean's own library, in one file for proof checkers.
- **`check.conf`**: what the check expects: the statement, the SHA-256 of the program, the versions of con-leche and
  Kraken. The check fails if it finds something else.

## GitHub Actions

**Checker CI** checks the release binary against `check.conf` and runs the small inputs from the
[archived December 2026 Lean Kernel Arena round](https://arena.lean-lang.org/round/2026-12/) on
pull requests and pushes to `main`. A wrong verdict, error, timeout, or new decline fails the job.

To run the full check below, open **Actions → Verify release proofs → Run workflow** on
`main`. Enter the label of a large Ubuntu x64 runner available to this repository. To check a
specific release, enter its commit, tag or branch in `revision` (for example, `release-20261224`).
Use a GitHub-hosted larger runner or a fresh, isolated runner with sufficient RAM and free disk
for the build and export. The workflow runs `check.sh` from a clean checkout with eight Lean
threads and four con-leche workers. The run log records the verdict for both theorems.

## In short

The check builds and runs the code of this repository on your machine, as every Lean build does. `--jobs=8` gives
con-leche eight threads; more threads need more memory.

```
git clone https://github.com/leanprover/doppio && cd doppio
./check.sh --jobs=8
```

If all is well, the last line is this, and the exit status is 0:

```
CHECKED: Doppio.sound, and the additional theorem Doppio.safe (built from nothing; axioms Classical.choice Quot.sound propext; its export accepted by con-leche and by Doppio)
```

(`Doppio.safe`: "One more theorem", the last section.)

You need:

- Linux on x86-64, `git`, `python3`, a network connection for the first run, and
  [elan](https://github.com/leanprover/elan), which fetches the Lean of `lean-toolchain`. Lake, Lean's build tool,
  fetches con-leche.
- A large machine: count on tens of gigabytes of memory, tens of gigabytes of disk, and a long build. The build needs
  more memory the more files Lean compiles at once, one per hardware thread (`LEAN_NUM_THREADS=16 ./check.sh --jobs=8`
  holds it to 16 at once), and in the last steps con-leche and Doppio run side by side.

After the build it prints the statement as Lean reads it. The script holds it against `check.conf`; that it is the
statement you want, only you can see. Compare this part of the screen, word for word:

```
check: 3 statement: as Lean reads it:
    Doppio.sound : System.Platform.numBits = 64 →
      Doppio.Soundness Doppio.binary <the SHA-256 of checker/bin/doppio, as a decimal number>
check: 3 statement: the files of this repository that it is read with, for you to read:
    Doppio.Headline.File Doppio.Headline.Process Doppio.Headline.Statement Doppio.Start.CommandLine
    Doppio.Start.Os Doppio.Bytes.Decode Doppio.Bytes.Sha256 Doppio.Bytes.Section
check: 3 statement: beside them <n> files of data, which hand on constants and nothing else, and files of con-leche and Kraken
check: 3 statement: axioms: Classical.choice Quot.sound propext
```

The part before the arrow says that Lean is a 64-bit program, as it is on every 64-bit system. `Doppio.binary` is
`checker/bin/doppio`, and `Doppio.Soundness` is what the theorem says of it. The number is its SHA-256; Lean prints it
in decimal form, and this prints it for the file on your disk:

```
python3 -c "import hashlib; print(int(hashlib.sha256(open('checker/bin/doppio', 'rb').read()).hexdigest(), 16))"
```

(Above the statement the script also prints it as `check.conf` has it, with `_root_.` before the names and `.{w}`
behind one.)

## What the check does

| Step | What runs | What it shows |
|---|---|---|
| 1 binary | `sha256sum` | the program on your disk is the one that `check.conf` names; step 7 runs the copy that was hashed |
| 2 build | `lake build`, from nothing | Lean accepts every proof and warns of no `sorry`; con-leche is at the commit, and Kraken's folder has the SHA-256, that `check.conf` gives |
| 3 statement | `lean`, on short files that the script writes | the statement is the one of `check.conf`, with the SHA-256 of the program on your disk in it. Lean reads it in a file that can see only the files listed under "What it leaves to you", con-leche and Kraken, so nothing else in this repository can change what it means. The theorem rests on the three standard axioms and no other |
| 4 export | `leanexport`, which comes with Lean | the export is made, with the theorem and all that it rests on; the script finds the same three axioms in it and no other |
| 5 con-leche | con-leche, built from its commit | a second checker, with checking code of its own, accepts every declaration of the export; the script compares the number of declarations that it names with the number in the export. (Like Lean's kernel it runs on Lean's runtime.) |
| 6 comparison | con-leche, `--compare` | the theorem in the export has the statement of step 3, over the same definitions. A notation or a coercion in some other file could make a statement look right and mean something else; this step rules it out |
| 7 doppio | `checker/bin/doppio` | Doppio accepts the export of its own proof. This is one voice more: the theorem does not need it |

Step 7 runs at the same time as 5 and 6. `--lean-kernel` adds a step 8, Lean's kernel once more, on the export
(`leanchecker --from-export`, one thread).

| Exit status | Last line | Meaning |
|---:|---|---|
| 0 | `CHECKED: ...` | every step passed |
| 1 | `FAILED` | a step refuses (another statement, another axiom, a checker that rejects), or the build could not be done: the network, a full disk and too little memory end this way too. The log that the script names says which |
| 2 | a line that says why | a tool is missing or could not run, or the clone holds compiled files of an earlier run; no verdict |
| 3 | `NOT CONFIRMED: ...` | Lean accepts the theorem; con-leche or Doppio gave no answer on the export. If only Doppio's is missing, Lean and con-leche have both checked the proof |

**Options.** `--jobs=N`: con-leche's worker threads (without it, one per hardware thread). `--out=<folder>`: where the
logs and the export go; the script removes nothing. `--incremental`: go on from an earlier build. That trusts the
compiled files that lie there, and the last line then says `built from compiled files that were here`. Without it the
script checks the source from nothing, and it stops (exit status 2) in a clone that holds compiled files: after a run
that broke off, take a fresh clone or go on with `--incremental`.

**If con-leche gives no answer.** With very many threads it can be aborted where the address space is limited; the
script then says `NOT CONFIRMED`. With more than one worker it can also run on without an answer when the export is
wrong; the script waits, so stop it yourself when it has taken several times as long as the build. In both cases
`./check.sh --incremental --jobs=1` goes on from your own build and decides, more slowly and with less memory. The
script never says `CHECKED` without con-leche's answer.

## What it leaves to you

The check establishes that the theorem holds. It pins the words of the statement, in `check.conf`; what the
definitions under these words say is yours to read. In this order:

| Read | What it is |
|---|---|
| `Doppio/Headline/File.lean` | a file as Lean data: its bytes, and what its own headers say (the first instruction, the parts that are loaded) |
| `Doppio/Start/Os.lean` | the contract of the system calls |
| `Doppio/Start/CommandLine.lean` | how a command line lies in memory; which argument is FILE |
| `Doppio/Headline/Process.lean` | one step of the process (fetch, decode, run; or a system call), its start and its exit |
| `Doppio/Headline/Statement.lean` | `Soundness`: what the theorem says of a file |
| `Doppio/Bytes/Decode.lean` | the decoder of the instruction bytes |
| `Doppio/Bytes/Sha256.lean` | SHA-256 |
| `Doppio/Bytes/Section.lean` | names for parts of a file; you can skip it: the statement does not use them. It is here because the file with the bytes imports it |
| `Doppio/Bytes/Binary/Data.lean` and the `Rows` files beside it | the bytes of the binary, too long to read. You do not have to: no file above imports them, and the script asks Lean what their compiled form hands on: constants, and nothing that could change how the statement is read (no notation, instance, attribute or option) |

The theorem itself, `Doppio.sound` in `Doppio/Headline.lean`, is the statement shown under "In short": if Lean is a
64-bit program, then `Soundness` of the binary and its SHA-256. These files name definitions of two other projects:

| Project | What they are |
|---|---|
| Kraken: `X64/Syntax`, `X64/Semantics`, `X64/SIMD`, `X64/Sha256`, `BitVec`, `OmniSemantics`, `Effects`, `Mem`, `Layout`, `ToBytes` | what an instruction does; what "every run comes to" means (`Eventually`) |
| con-leche, the conclusion: `IsModel`, `Kernel/` (expressions, levels, names, the built-in constants), `SetTheory/`, `SetModel/Ops` | what a declaration is; what a set theory is; what a model is |
| con-leche, the parser: `Frontend/ExportC`, `Frontend/Scan/`, `Frontend/Export`, `Frontend/IdTable`, `Cached/ExprNodes` | how the bytes of an export are read as declarations |
| con-leche, the checking function: `Kernel/CheckDecl` and what it uses, the prelude and the pinned definitions | what "con-leche's plain checking function accepts" means |

You need not read all of this. The parser is long, and con-leche's own theorem about a file takes it as given too. The
checking function is longer still; it stands below one line of the statement, the one with `checkDeclsPure`, which a
reader can skip (`README.md`).

Beside Lean's own library nothing else enters the meaning of the theorem. The script shows it: in step 3 Lean reads
the statement in a file that sees these files of the repository, con-leche and Kraken, and no other, and in step 6
con-leche compares it with the theorem of the export.

You do not read the bytes: the theorem states their SHA-256, Lean's kernel computes it, and step 3 puts the number of
the file on your disk into the statement.

The files that the screen names ("In short") have to be the ones of the first table, but for its last row, the data.

What the check trusts: that the processor and Linux do what the statement's definitions say of them (`README.md`,
"What you trust"); that Lean's kernel and con-leche do not make the same mistake (Doppio's own answer adds a third
voice, and this theorem is about it); that Lean's front end reads the statement as you do; Lean's exporter, which
writes what the two checkers read; and con-leche's comparison (step 6). The build runs the code of this repository on
your machine, outside any sandbox. Such code could also change the answer: the check finds mistakes, not a repository
made to deceive it.

## By hand

The main steps without the script. `headline.ndjson` takes about as much disk as the export of `check.sh`.

```
sha256sum checker/bin/doppio
lake build
echo "import Doppio.Headline
universe w
example : System.Platform.numBits = 64 → Doppio.Soundness.{w} Doppio.binary 0x$(sha256sum checker/bin/doppio | cut -d' ' -f1) := @Doppio.sound
#print axioms Doppio.sound" > /tmp/statement.lean && lake env lean /tmp/statement.lean
lake env leanexport Doppio.Headline -- Doppio.sound > headline.ndjson
grep -c -E '^\{"(thm|def|opaque|axiom|inductive|quot)"' headline.ndjson
lake build @con-leche/con-leche
.lake/packages/con-leche/.lake/build/bin/con-leche --verified --jobs=8 -- headline.ndjson
checker/bin/doppio headline.ndjson
```

The first prints the SHA-256; the short file puts it into the statement. The build must end without a warning of a
`sorry`. Of the short file Lean says only which axioms the theorem uses: `propext`, `Classical.choice`, `Quot.sound`.
`grep` counts the declarations of the export (this one holds `Doppio.sound` and what it rests on; the script's also
`Doppio.safe` with what that one needs, so its number is larger), and con-leche must end with `con-leche: accepted <n>
declarations (--verified)`, n being that number and not 0: `leanexport` ends with the status 0 for a name that does
not exist, and a checker accepts an empty file. Doppio prints `verdict 0` and exits with the status 0. (Without
`--jobs=8` con-leche uses every hardware thread, and more memory. Lean's toolchain has a `con-leche` of its own; call
the one of the build by its path, as above.)

The `example` is a first comparison only: Lean reads it with everything that the files of the proof declare. The
comparison of step 6 is the following one. Its file carries only the statement, so the proof is left out with `sorry`,
and Lean warns of that; the proof is in the export:

```
mkdir /tmp/statement
echo "import Doppio.Headline.Statement
import Doppio.Bytes.Binary.Data
universe w
theorem _root_.Doppio.sound : System.Platform.numBits = 64 → Doppio.Soundness.{w} Doppio.binary 0x$(sha256sum checker/bin/doppio | cut -d' ' -f1) := sorry" > /tmp/statement/DoppioStatement.lean
lake env lean -R /tmp/statement -o /tmp/statement/DoppioStatement.olean /tmp/statement/DoppioStatement.lean
LEAN_PATH=/tmp/statement lake env leanexport DoppioStatement -- Doppio.sound > statement.ndjson
.lake/packages/con-leche/.lake/build/bin/con-leche --verified --jobs=8 --compare -- statement.ndjson headline.ndjson
```

It must end with the line `con-leche: theorem Doppio.sound justified by the solution`; "the solution" is the second
file. (Without `_root_` Lean reads the statement inside the namespace `Doppio`, where a constant of the proof's files
could take the place of one that is meant.)

The copy of Kraken can be compared with its source; the folder under `kraken/` is named after the commit. `git status`
shows that no file of the copy was changed on your disk; then `git rev-parse HEAD:kraken/<commit>` in this repository,
and `git rev-parse '<commit>^{tree}'` in a clone of `https://github.com/AeneasVerif/kraken`, print the same number. It
is git's number for the content of all files, another one than the SHA-256 of step 2.

## The binary

```
bash checker/build-start.sh checker/asm <a new file> --layout none
```

assembles and links the binary again from `checker/asm/` and `checker/start/`, twice, and compares the two. `cmp <a
new file> checker/bin/doppio` then prints nothing: the bytes are the same. It needs python3, llvm-objdump, objcopy, and
GNU as and ld; the bytes depend on the versions of `as` and `ld` (ours: 2.41), and with others the two files can
differ. (`--layout none` leaves out a comparison with a layout table that is not in this repository.) The check of the
theorem does not need this: the theorem is about the bytes, however they were made.

The Lean files about the bytes (`Doppio/Bytes/Binary/`) are made from the binary by a program too. In a built tree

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
python3 -I tools/check-planted/planted.py <a new folder> --check check.sh --doppio checker/bin/doppio --packages .lake/packages
```

It ends with `planted: <n> of <n> as required`, both numbers the same.

## One more theorem

The script checks one more theorem of this repository in the same run and in the same way: `Doppio.safe`, in
`Doppio/Headline/Safe.lean`. `Doppio.sound` does not need it. The export of step 4 holds both, step 6 compares both with
their statements, and the last line names both. Behind the lines on `Doppio.sound` ("In short") the screen shows:

```
check: 3 statement: as Lean reads it:
    Doppio.safe : System.Platform.numBits = 64 → Doppio.Safety Doppio.binary
check: 3 statement: the files that it is read with and the main statement is not, for you to read:
    Doppio.Headline.Safety ConLecheStatement.TwoCalls ConLecheStatement.Text ConLecheStatement.Heap
    ConLecheStatement.KrakenWP.Host ConLecheStatement.KrakenWP.Infix
check: 3 statement: axioms: Classical.choice Quot.sound propext
```

The files named there are those that Lean reads for this statement beside the ones of the first table under "What it
leaves to you". The statement itself, `Doppio.Safety`, is in the first of them, `Doppio/Headline/Safety.lean`.
