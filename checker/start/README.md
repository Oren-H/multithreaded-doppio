# checker/start: the start code in assembly

The binary of record, `checker/bin/leap`, starts in a harness written in C (`checker/harness/main.c`), which gcc
compiles and no theorem covers. This folder holds the same start written in assembly, and `checker/bin/leap-asm`
is the checker linked with it: no C in the binary, no gcc to make it. The written code and the written tables of
the two binaries are the same bytes.

| File | What |
|---|---|
| `_start.s` | the start code: 216 instructions and the texts of the lines it prints. Every instruction is in Kraken's syntax and on the list of allowed instructions; Lean reads the file (`Leap/Start/Text.lean`) |
| `os.s` | the six system calls, one routine each (`os_openat`, `os_fstat`, `os_mmap`, `os_madvise`, `os_write`, `os_exit`): 18 instructions. A routine sets the number of its call, executes `syscall` and returns. The six `syscall` are the only instructions of the binary outside Kraken's syntax; no Lean file reads this file |
| `MANIFEST` | the sha256 of `_start.s`, which `Leap/Start/Text.lean` pins |
| `link.ld` | the layout of `checker/harness/link.ld`, word for word but for its comments |
| `TEXT-HOLDS-PINS` | as in `checker/harness`: the text holds its pin data |

## What it does

The same as the C harness: the same command line (`leap FILE [--work-gib N] [--one-call]`), the same lines on the
standard output and the standard error, the same exit status. It reads the command line; opens FILE and maps it
read-only (one anonymous page for an empty file); maps the work region (N GiB and 2 MiB, private, anonymous, not
reserved) and rounds its address up to 2 MiB; asks for huge pages; calls `cl_parse`, gives the input's pages back
when the answer is PARSED, and calls `cl_fold` (with `--one-call`, `cl_check` alone); prints `verdict <n>` and
exits with `<n>`. A failure of its own prints three lines on the standard error and exits with 125.

It stores nothing but return addresses: its values are in registers, and the only memory it reads is the command
line and the eight bytes of the file's length in the buffer of `os_fstat`.

## How to make it

`bash checker/build-asm.sh` (from the top of the repository) runs the maker's command of the make record with
`--harness checker/start`, compares the sections `.hand.text` and `.hand.rodata` of what it made with those of
`checker/bin/leap` (they must be the same), reports the sha256 of the whole file beside that of
`checker/bin/leap-asm`, and writes `./leap-asm`. It needs python3, GNU as, GNU ld, llvm-objdump and objcopy. The
maker assembles a harness file named `*.s` with GNU as and the flags of the checker's files; it calls gcc only for
a harness file named `*.c` or `*.S`, and this folder has none.

`checker/bin/leap-asm`: sha256 `f00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df`, 2986064 bytes, made with GNU as 2.41 and GNU ld 2.41
(the versions of the make record of `checker/bin/leap`). The make record and `SHA256SUMS` of the binary of record
are as they were.

## The comparison with the binary of record

Run on one machine (Intel Xeon 8488C, Linux 6.12), both binaries on the same command lines.

| What | Result |
|---|---|
| `.hand.text` (128,156 bytes) and `.hand.rodata` (2,688,800 bytes) | the same bytes in both binaries |
| 152 command lines: 40 on the options and on files that cannot be opened, sized or mapped; 112 on the 28 small exports of the arena's tests (each with no option, `--one-call`, `--work-gib 1`, `--one-call --work-gib 3`) | the same standard output, standard error and exit status in every case: status 0 in 11, 1 in 48, 2 in 4, 3 in 62, 125 in 27 |
| the Mathlib export (6,326,141,213 bytes), two calls and `--one-call` | `verdict 0`, status 0, in both binaries and both modes; the figures are in the next table |
| a small export, user instructions (`perf stat -e instructions:u`) | `leap-asm` runs 65 to 122 fewer: 625,858 against 625,923 (two calls) and 625,819 against 625,941 (`--one-call`) on `constlevels.ndjson` |
| no argument (the usage lines, status 125) | 39 instructions against 254 |

| Mathlib export | user instructions | page faults | instructions less faults | peak memory |
|---|---|---|---|---|
| `leap`, two calls | 198,488,615,060 | 1,432,132 | 198,487,182,928 | 13,667,104 kB |
| `leap-asm`, two calls | 198,490,739,727 | 3,556,135 | 198,487,183,592 | 13,666,960 kB |
| `leap --one-call` | 198,491,705,320 | 4,520,695 | 198,487,184,625 | 19,845,848 kB |
| `leap-asm --one-call` | 198,489,659,197 | 2,475,538 | 198,487,183,659 | 19,844,544 kB |

The counter counts one more instruction for each page fault, and the number of faults changes from run to run (the
four runs above ran two at a time). Less the faults, the four counts are within 1,700 of each other, of 198 billion.
Each run took 3:01 to 3:19.

## What is proved, and what is taken

`Leap/Start/` holds a theorem about this start code, as Lean source (the other theorems of the repository are
checked from an export): `ConLecheX86.Start.start_ends` in `Leap/Start/Whole.lean`. From the kernel's entry state
every run of the process ends at `os_exit`; the exit status is one of the four answers or 125; it is 0 only if
con-leche's pure checker accepts the bytes of the file the process has opened; and the process hands `os_openat`
no name but the FILE of its command line (`fileArg`, `Leap/Start/CommandLine.lean`: the first argument after the
program's name that does not begin with `-`, where `--work-gib` takes the argument after it as its number). Both
modes are covered. It has two parts: `args_read` (`Leap/Start/Args.lean`), the reading of the command line, which
ends with a failure or at the directive `_start__parsed` with `rbx` 0 or the address of FILE; and `parsed_ends`
(`Leap/Start/Run.lean`), the run from there. On the way the second part shows what the table of
`checker/harness/README.md` only says of the C harness: at each of the three calls the conditions of the checker's
statement hold.

The theorem assumes:

| Assumption | Where |
|---|---|
| the checker's text meets its two statements (`Strong.AcceptStatementOf`, `Strong.TwoStepStatementOf`) | proved in the export (`VERIFY.md`) for `checker/asm` |
| the operating system: what each of the six calls does (`os_openat` opens the file of the name at `rsi`, with bytes that the file system gives that name; a new mapping is fresh pages, apart from what is mapped and from the binary's own image; anonymous pages hold zero bytes; the file's pages hold the file's bytes; `os_fstat` gives the file's length; `os_exit` ends the run). The file system is a parameter of the theorem, a relation between a name and the bytes of its file | `Leap/Start/Os.lean`, definitions |
| the six routines of `os.s` do those calls: read by eye, 18 instructions. A call of a routine is taken as the kernel's part and then the routine's `retq`, which reads the return address in the memory the kernel left (`osCall`) | `os.s`, `Leap/Start/Os.lean` |
| the kernel's entry state (`StartState`): the first directive of the start code, the direction flag clear, `rsp` 16-byte aligned, 152 bytes of mapped stack below it that are apart from the binary's own image, the text's tables in memory, and the command line at `rsp` (`ArgsAt`): the number of arguments, then the address of each, each argument its bytes and a zero byte; no argument's address is 0, and no byte of an argument is one of the 152 bytes below `rsp` | `Leap/Start/Args.lean`, `Leap/Start/CommandLine.lean` |
| the program is the start code followed by the rest; the six routines' addresses are distinct, and Kraken has no instruction to run at any of them (`OsEntries`) | `Leap/Start/Os.lean` |
| Kraken's step for the start code's own instructions; it does not check an access against a page's permissions | Kraken |

For `checker/bin/leap-asm` all of these but the first two and the last are theorems of `Leap/Binary/`, which
carries `start_ends` to the bytes of the binary (`Leap.Machine.leap_asm_text`, `Leap/Binary/README.md`): the five
parts of the binary are a placement of the start code followed by a rest (`asm_chain`); the six routines are, at
the bytes, `movl $N, %eax`, `syscall` and `retq`, and running them is what `osCall` says (`asm_routines`,
`routine_run`); their addresses are distinct and Kraken has no instruction to run there (`asm_entries`); and the
entry state `StartState` follows from a state of the bytes, `AsmEntry` (`asm_start`). What is left there: the two
statements of the export, the contract of the six system calls, the entry state at the bytes, and the processor.

What the theorem says of the command line: the name the process hands to `os_openat` is FILE. The theorem is
about the runs of a step with a monitor (`may`, `Leap/Start/Os.lean`): a call of `os_openat` with another name than
FILE is no step, so the theorem would be false of a start code that could make one. What it does not say: that the
two options are read as the usage line says. The reading of the command line is proved to end, with a failure or
in the state the rest of the run needs, and to read no byte outside the arguments; what number of GiB was read and
whether `--one-call` was read are not in the statement. The comparison above tests them.

Which bytes the file of a name holds is a parameter of the theorem (the file system `fs`), and the theorem holds
for every file system: `os_openat` is taken to give an opened file bytes that `fs` gives the name it was handed.
The conclusion of the theorem speaks of the bytes of the file the process has opened; it does not name `fs`.

`lake build Leap.Start.Whole` builds the theorem with its two parts; `lake build Proved` builds the second part
with the other theorems that are proved here as Lean source.
