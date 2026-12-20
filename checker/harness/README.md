# The harness (x86-64 Linux, no C library)

The harness is in the binary and under no theorem. It holds no logic of the checker: it starts the process, hands
the checker its memory, calls it and reports the answer.

| File | What |
|---|---|
| `main.c` | all of it, about 140 lines: the process entry `_start`, six system calls (`openat`, `fstat`, `mmap`, `madvise`, `write`, `exit_group`), the arguments, the two mappings, the calls, the answer |
| `TEXT-HOLDS-PINS` | the name of the table that the maker requires of an assembly made with this harness: the harness hands over no pin data, so the assembly must hold them (`checker/asm/pn_data.s`) |
| `link.ld` | the layout: written code alone at 0x20000000 (`.hand.text`, R X), written tables alone at 0x30000000 (`.hand.rodata`, R), the harness from 0x401000; it refuses a harness with writable data |

## Run

    leap FILE [--work-gib N] [--one-call]

`FILE` is an export in the NDJSON format of lean4export. The exit status is the checker's answer: 0 ACCEPT,
1 REJECT, 2 DECLINE, 3 NO_CLAIM (the checker gave up: it claims nothing); 125 when the harness itself fails
(usage, the file, memory). One line `verdict <n>` goes to stdout. The binary reads no file but `FILE`.

## What it does

1. It maps `FILE` read-only and private.
2. It maps the work region: `N` GiB (default 21) of fresh anonymous memory, `MAP_NORESERVE`, so only the pages the
   checker touches cost memory; the region starts at a multiple of 2 MiB (the checker's own layout of it is then
   the same in every run); huge pages are advised.
3. It calls `cl_parse` with the input and its length in the first and second argument and the work region and its
   length in the fifth and sixth (the third and fourth are not read; 0 is passed). When the answer is 4 (PARSED)
   it gives the input's pages back to the system (one `madvise` call; `cl_fold` reads no byte of the input) and
   calls `cl_fold` with the same arguments. This is what keeps the memory of a run near the touched part of the work region.
   With `--one-call` it makes one call of `cl_check` instead, and the input stays in memory to the end.
4. It prints the answer and exits with it.

## The conditions of a call, and where each comes from

The statements admit a call only under conditions (`Leap/Statement/Strong.lean`). The harness tests none of
them at run time; each follows from what Linux and the C compiler do.

| Condition | Why it holds |
|---|---|
| a System V call: the return address at `rsp`, `rsp + 8` a multiple of 16, the direction flag clear | the entries are called as C functions, by gcc |
| the input is readable; no buffer wraps past the top of the address space | a mapping of the file; user addresses end far below the top |
| the work region is writable, all zero, and used by this call alone | a fresh anonymous mapping, of one process with one thread |
| the work region is apart from the assembly's instruction bytes and from the other buffers | the kernel places a mapping where nothing is mapped (no address is asked for) |
| the stack: the entry uses no byte of the caller's stack but the return address | the statement's stack room is 0; the checker keeps its stack in the work region |
| the processor | the assembly uses no instruction beyond plain x86-64, so there is nothing to test |

For `cl_fold`: the same arguments, and the work region as `cl_parse` left it at the answer PARSED; nothing runs
between the two calls but the `madvise` call on the input.

A fault inside a call is not caught: the process ends by the signal.

## FILE must not change during the run

The input is a private read-only mapping of the file. The checker cannot write the file, but the mapping does not
freeze it: if another process rewrites the file in place during a run, a later read can see other bytes than an
earlier one. The statements are about a call whose input bytes are fixed, so the caller keeps the file unchanged for
the length of the run.

## Build

The maker (`checker/maker/mkbin.py`) compiles every `.c` and `.S` file of this folder with gcc to an object
`H_<stem>.o`, assembles the assembly files as one
unit with GNU as, and links with GNU ld under `link.ld`. The command lines are the lists `HARNESS_CFLAGS`, `AS` and
`LD` at the top of `mkbin.py`.

**The same start in assembly.** `checker/start/` holds this harness written in assembly (a harness file named `*.s`
is assembled with GNU as, not compiled), and `checker/bin/leap-asm` is the checker linked with it. For that start the
rows of the table above are a theorem from the point where the command line is read (`Leap/Start/Run.lean`); its
README says what the theorem assumes.
