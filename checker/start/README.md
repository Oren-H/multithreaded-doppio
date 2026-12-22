# checker/start: the start code of the binary

The binary is the checker's assembly linked with the start code of this folder, assembly too: no C, no C compiler.

| File | What |
|---|---|
| `_start.s` | the start code: 192 instructions and the texts of the lines it prints. Every instruction is in Kraken's syntax and on the list of allowed instructions; Lean reads the file (`Leap/Start/Text.lean`) |
| `os.s` | the six system calls, one routine each (`os_openat`, `os_read`, `os_mmap`, `os_madvise`, `os_write`, `os_exit`): 18 instructions. A routine sets the number of its call, executes `syscall` and returns. The six `syscall` are the only instructions of the binary outside Kraken's syntax |
| `link.ld` | the layout: the start code from 0x401000 (code, then read-only data), the checker's code alone at 0x20000000, its tables alone at 0x30000000, each of the four in a segment of its own; nothing in the binary is writable |
| `MANIFEST` | the sha256 of `_start.s`, which Lean's reader pins |
| `SHA256SUMS` | the sha256 of the four files that the build reads |
| `TEXT-HOLDS-PINS` | the name of a table that the maker requires of the checker's text: the start code hands over no pin data, so the text must hold them |

## Run

    leap FILE [--work-gib N]

Exit status: 0 ACCEPT, 1 REJECT, 2 DECLINE, 3 NO_CLAIM (the checker claims nothing), 125 for a failure of the start
code itself. For the first four, one line `verdict <n>` on the standard output; for 125, the reason and the usage
on the standard error.

**The command line**, left to right: `--work-gib` takes the next argument as N, a decimal number of 1 to 65536
(default 21); any other argument that begins with `-` is refused; exactly one other argument must be there, FILE.
An argument that is refused ends the run with 125, whatever the others are.

**N** is the size of the work region in GiB, and of the memory for the input as well. Both are address space: a run
uses what it touches. An input of N GiB or more is refused with 125. A process has 128 TiB of address space for the
two together, so from an N of about 64,000 on the run ends with 125, "cannot map memory".

That is what the start code takes. The checker's text has a bound of its own inside it: a work region of 264 GiB or more takes the
layout that never empties its tables, on which a large input ends with 3 (NO_CLAIM). So N stays below 264. The largest input tried,
a proof export of 7.9 GB, is accepted at 26.

## What it does

| Step | Call | On failure |
|---|---|---|
| 1. read the command line | - | 125 |
| 2. open FILE for reading | `openat(-100, FILE, 0)` | 125 |
| 3. map the input's memory, S = N GiB of fresh pages, and ask for huge pages there | `mmap(0, S, 3, 0x4022, -1, 0)`, `madvise(in, S, 14)` | 125; the advice's answer is not read |
| 4. read until `read` answers 0 | `read(fd, in + got, S - got)`, again and again | 125 on every error, an interrupted call included |
| 5. map the work region, S and 2 MiB of fresh pages; round its address up to 2 MiB; ask for huge pages | `mmap(0, S + 2 MiB, 3, 0x4022, -1, 0)`, `madvise(work, S, 14)` | as in 3 |
| 6. call `cl_parse(in, got, 0, 0, work, S)` | - | answer 0: 125; any answer but 4 (PARSED) is the answer |
| 7. give the input's memory back | `madvise(in, S, 4)` | 125 |
| 8. call `cl_fold` with the same arguments | - | an answer above 3: 125 |
| 9. print the answer and exit with it | `write(1, ...)`, `exit_group(answer)` | the answer of `write` is not read |

**The input is what `read` gave** until it answered 0. The size that the file system reports is not asked for: it is
0 for a pipe and for a file of `/proc`, and a start that believes it checks an empty input and accepts. When the
input fills its memory (`got` reaches S) the run ends with 125, so a part of an input is never checked as the whole,
and `read` is never called with the length 0, whose answer 0 would not mean the end. Once read, the input cannot
change: what another process does to the file afterwards has no effect.

It stores nothing but the return addresses of its calls, in the 8 bytes below `rsp`; its values are in registers.

**Outside what it can see:** a launcher that answers system calls in the kernel's place (a seccomp filter, a tracer)
can make `read` answer 0 without reading. The process then sees an empty input. The theorem states as a premise
that the kernel itself carries out the calls.

## How to make the binary

    bash checker/build-start.sh <text folder> <out file> --layout none

The text folder holds the checker's assembly files and their `MANIFEST` (link order, one sha256 per file); it must
define `cl_parse` and `cl_fold`. The script checks every sha256, makes the binary twice, compares the two files byte
for byte, and prints the sha256 of the binary and of its four sections. It needs python3, GNU as and ld,
llvm-objdump and objcopy. The bytes depend on the versions of as and ld (2.41 where the binary was made).
`--layout none` leaves out a comparison of the text with the templates that it was made from, which are not
in this repository; the bytes do not depend on it.

## Tests

`checker/start-tests/` (its README says what is tested).
