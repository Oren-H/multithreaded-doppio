# Leap/Binary: the theorems at the bytes of the binaries

The six theorems of `Challenge.lean` are about a Lean term: a Kraken program, at every placement Kraken admits.
The files of this folder state and prove what they give for the two binaries, about the bytes the loader maps.

| Theorem | Binary | What it says |
|---|---|---|
| `Leap.Machine.leap_asm_text` (`LeapAsmProof.lean`): `AsmRuns fun b => ¬ ConLeche.jsonWithTheoremFalse [b]` | `checker/bin/leap-asm` | From the state in which the kernel enters the process with the command line `args`, every run of the bytes reaches a `syscall` with the number of `exit_group` in `rax`. The status in `rdi` is 0, 1, 2, 3 or 125. It is 0 only if the command line has a FILE (`fileArg`) and the file system gives that name bytes that are not, as text, a file that declares a theorem of the type `False`. `AsmRuns Good` (`LeapAsm.lean`) is this statement for a meaning `Good` of the status 0. |
| `leap_asm_sound`: `AsmRuns Strong.NoProofOfFalse`; `leap_asm_runs`: `AsmRuns PureAcceptsOwnAnd` | the same | The same with a stronger meaning of the status 0: no record of the file declares a constant of the type `False` or `Empty` (con-leche's parser); con-leche's pure checker accepts the file. |
| `Leap.Machine.leap_accept_text`, `leap_two_step_text` (`Leap.lean`) | `checker/bin/leap` | The two statements of the six theorems at the bytes of `.hand.text` and `.hand.rodata` (`Call.lean`): a call of the entry at the offset 0 (two calls: at the offsets 189 and 386) under the conditions of the six theorems returns, and an ACCEPT means that the text of the input declares no theorem of the type `False`. |
| `leap_accept_sound`, `leap_two_step_sound`, `leap_accept`, `leap_two_step` | the same | The same with the stronger meanings of an ACCEPT. |
| `Leap.Machine.asm_fetch_unique` | `leap-asm` | The machine fetches one instruction at an address: the two code sections do not overlap. |
| `Leap.Machine.asm_entry_exists_of` (`LeapAsmWitness.lean`) | `leap-asm` | A kernel's entry state exists for every command line whose arguments hold no zero byte, with fewer than 2^32 arguments and fewer than 2^32 bytes in all: the theorem above is not about an empty set of states. `asm_entry_exists`: the same for the command line `leap f`. |

The premises are the statements `AcceptVersion5` and `TwoStepVersion5` (theorems of the export, `VERIFY.md`), that
Lean is a 64-bit build, and, for the meanings below "con-leche accepts", a model of con-leche's set theory. Lean
checks the proofs when it builds them (`lake build Proved`; `bash checker/binary.sh` also prints the axioms), from
`propext`, `Quot.sound` and `Classical.choice`. A second checker goes through them with
`bash proof/source-checkers.sh` (`VERIFY.md`): con-leche, and with `--leap` Leap itself, which accepts them.

**Without the two premises.** `Capstone.lean` (at the top of the repository) applies each theorem above to
`version5_accept` and `version5_two_step`: `Leap.Closed.leap_asm_text` and eight more, with no premise about the
checker left. There the two are holes of `Challenge.lean`. `proof/closed.sh` joins the export of the proofs with
the export of those nine theorems into one export, in which they have no hole, and `lake comparator` checks it
against `Capstone.lean` (`VERIFY.md`, "One export for the theorems at the bytes"). That export is larger than
Leap takes in one file. With `--leap` the script also joins the three of the nine that say that con-leche accepts
(`leap_asm_runs`, `leap_accept`, `leap_two_step`), and Leap accepts that file: the checker checks a proof, with no
hole, of the theorem about its own run.

## What a reader of `leap_asm_text` reads

| What | Where | Lines |
|---|---|---|
| the step of the process: the machine fetches an instruction; a `syscall` is the kernel's part, chosen by the number in `rax`; any other instruction is Kraken's; `Exits` | `Process.lean` | 77 |
| `Fetch`: the instruction at `pc` is what the decoder reads from the bytes of a code section; `run`: what it does | `Machine.lean` | 72 |
| the two code sections, the image, and `AsmEntry`: the state in which the kernel enters the process | `LeapAsm.lean` | 57 |
| `kernel`: what each of the six system calls may do; `Proc`, `Fresh`, `GivenBack`, `CStr` | `Leap/Start/Os.lean` | 187, of which the monitored step of the start-code theorem (`osCall`, `sysStep`, `OsEntries`) is not read |
| `ArgsAt`: the command line in memory; `fileArg`: which argument is FILE | `Leap/Start/CommandLine.lean` | 56 |
| the decoder, a section's bytes, and the meaning of a decoded instruction (Kraken's `Instr.interp`) | `Leap/Bytes/Decode.lean`, `Section.lean`, `Meaning.lean` | about 190 lines of decoder |
| Kraken's instruction semantics and `Eventually` (every run reaches) | Kraken | 556 declarations reached |
| the bytes of the four loaded sections | `Leap/Bytes/LeapAsm/` | they are the file of sha256 `f00ffb0a…76df`: `Leap/Bytes/FILE.md` |
| `ConLeche.jsonWithTheoremFalse`: the text of a file that declares a theorem of the type `False` | con-leche, `ConLeche/Accepts.lean` | 8 declarations reached |

The statement reaches 2,179 declarations: 185 of Leap, 556 of Kraken, 8 of con-leche, the rest Lean's library.
The statement of `version5_two_step` reaches 8,130: 1,935 of Leap, 659 of Kraken, 3,190 of con-leche. The two
statements of the export are named in `leap_asm_text` and not read: whatever they say, the export proves them and
the theorem uses them.

## What is no longer trusted for `leap-asm`, and what is taken

No longer trusted: the statements of the six theorems as a reading of the binary; the reader of the assembly,
Kraken's parser, GNU as and GNU ld; the placement and the labels (`asm_chain`: the five parts of the binary are
the parts of a placement of Kraken, built from the bytes); the start code and the reading of the command line
(`start_ends`); which file the process opens (the FILE of its command line); the six routines of `os.s`
(`asm_routines`, `routine_run`: at the bytes they are `movl $N, %eax`, `syscall`, `retq`, and running them is what
the start-code theorem takes a call to do); the assumptions of the start-code theorem about its program and its
entry state (`asm_entries`, `asm_start`); the script that writes the data files (`Leap/Bytes/FILE.md`).

Taken:

1. **The processor** runs the bytes as the decoder and Kraken's semantics say. Beside it: a test of each
   instruction form on a processor (`checker/forms/README.md`) and a test of the decoder (`Leap/Bytes/README.md`).
2. **The kernel** does at each of the six system calls what `kernel` says, enters the process in a state
   `AsmEntry`, and has mapped the segments as the file's program headers say. The file does not change while the
   process runs.
3. **The file** you run has the sha256 of `Leap.Bytes.LeapAsm.file_sha256`, and SHA-256 does not give two files
   one value.
4. **The check**: Lean's kernel for the theorems proved in source, and the check of the export for the two
   premises (`VERIFY.md`).
5. **The meaning**: what `jsonWithTheoremFalse` says of a text, and a model of con-leche's set theory.

## What the theorem does not say

- **One way only.** It says what the status 0 means. It does not say that the process ever exits with 0, and it
  says nothing of the other answers.
- **It is about a model.** In the model every run ends at the exit. A real process can end otherwise: a signal, the
  kernel out of memory, a fault at an access that the model does not check against a page's permissions (every
  access of a run is to a byte that the entry state or an answer of the kernel put in memory; whether the page may
  be written is not checked). Such an end is not an exit with the status 0.
- **The options.** Both modes are covered, and the FILE is the one of the command line. What number of GiB was
  read and whether `--one-call` was read are not in the statement.
- **What is printed.** The lines on the standard output and the standard error are not in the statement.
- **The binary of record.** `checker/bin/leap` starts in a C harness. Its theorems here are about a call of the
  checker (`Leap.lean`); who calls, and with what memory, is the harness's.

## Files

| Path | What | Trusted |
|---|---|---|
| `Machine.lean` | the machine that runs the bytes: `Fetch`, `run`, the checked step `step` and the step `stepAll`; `Loaded` | yes: definitions only |
| `Call.lean` | the statements of a call and of two calls at the bytes of a checker (`Image.AcceptStatement`, `Image.TwoStepStatement`) | yes: definitions only |
| `CallProof.lean` | a checker whose two sections hold its two parts meets those statements when its text meets the statements of the six theorems | no |
| `Leap.lean` | the theorems for the binary of record | |
| `Process.lean` | the process: `sysCall`, `procStep`, `Exits` | yes: definitions only |
| `ProcessRun.lean` | a run of the process of Kraken's program (`sysStep`) is a run of the process of the bytes (`procStep`); the open file stays one the process may open; `process_run` | no |
| `LeapAsm.lean` | `asmCode`, `asmImage`, `AsmEntry` | yes: definitions only |
| `LeapAsmParts.lean` | `asm_chain`: the five parts of `leap-asm` are the parts of a placement | no |
| `LeapAsmProof.lean` | the theorems for `leap-asm` | |
| `LeapAsmWitness.lean` | a kernel's entry state of `leap-asm` exists: a memory with the bytes of `.hand.rodata`, a stack and the command line | no |
