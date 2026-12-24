# checker/start: the part of `doppio` that runs first

`doppio` reads a file of proofs and answers with its exit status. This folder holds its first part, the start code: it
reads the command line, reads FILE into memory, calls the checker (`checker/asm/`), and exits with the checker's answer.
It is assembly like the rest: no C, no C compiler.

The theorem about `doppio` covers this part too, from the first instruction to the exit. It takes as given that Linux
itself answers the six system calls made here; what they may do is written in `Doppio/Start/Os.lean`, and
`checker/start-tests/` compares that with a real Linux.

## Run

    doppio FILE [--work-gib N]

| Exit status | Meaning |
|---:|---|
| 0 | accepted: the theorem applies |
| 1 | rejected |
| 2 | declined: FILE uses something that `doppio` does not support, or has more expressions than it can number |
| 3 | no claim: `doppio` ran out of room while it worked |
| 125 | no answer: the command line, the file or the memory was not in order |

For 0 to 3 the program prints one line, `verdict <n>`; for 125 it prints the reason.

**Choosing N.** N is an amount of address space in GiB, once for the file and once for the work; a run uses only what
it touches. Leave the option out at first. The values:

| N | What it is |
|---|---|
| 21 | the value without the option; right for nearly every FILE |
| 14 to 263 | the useful values. Among these a larger one can leave more room for the memory that one declaration needs, and takes a larger FILE |
| below 14 | the checker has no room to work: no FILE gets a yes |
| 264 and more | the checker never clears its work tables. It needs much more memory, and a FILE that fills a table may end with 3 |
| 1 to 65536 | what the start code takes; every other value ends the run with 125 |

FILE has to be smaller than N GiB, or the run ends with 125. How many expressions Doppio can number depends on N as
well: with a value below the usual one it is fewer, and a FILE that has more ends with 2. No value is the best for
every FILE. Another N can cost an answer or give one; it never makes a 0 wrong.

Any other argument that begins with `-`, a second FILE, or an N that is no such number ends the run with 125.

## What it does, step by step

| Step | System call | If it fails |
|---|---|---|
| 1. read the command line | - | 125 |
| 2. open FILE for reading | `openat(-100, FILE, 0)` | 125 |
| 3. get N GiB of fresh memory for the file; ask for huge pages there | `mmap(0, S, 3, 0x4022, -1, 0)`, `madvise(in, S, 14)`, with S = N GiB | 125; the advice may fail |
| 4. read until `read` says that the file has ended | `read(fd, in + got, S - got)`, again and again | 125 on every error, an interrupted call included |
| 5. get memory for the work, 2 MiB more than N GiB; start it at a multiple of 2 MiB; ask for huge pages | `mmap(0, S + 2 MiB, 3, 0x4022, -1, 0)`, `madvise(work, S, 14)` | as in 3 |
| 6. first half of the checker: `cl_parse` turns the bytes into declarations | - | it returns 4 to go on; 0 to 3 is the exit status already, but 0 cannot come from here and gives 125 |
| 7. give the memory of the file back | `madvise(in, S, 4)` | 125 |
| 8. second half: `cl_fold` checks the declarations | - | it returns 0 to 3, the exit status; anything else gives 125 |
| 9. print the line and exit | `write(1, ...)`, `exit_group(status)` | a failed `write` changes nothing |

**A part of a file is never taken for the whole.** The program does not ask how large FILE is: for a pipe or a file of
`/proc` Linux would say 0. It reads until `read` returns 0. If the file fills its memory, the run ends with 125. Once
read, the bytes cannot change: what another process does to the file afterwards has no effect.

**If something else answers in the place of Linux,** a filter or a tracer that makes up answers, the program can be told
that the file has ended before anything was read; it then sees an empty file and accepts it. Nothing of the kind
happens when you start `doppio` in the ordinary way.

## The files

| File | What |
|---|---|
| `_start.s` | the start code and the texts that it prints. Lean reads this file (`Doppio/Start/Text.lean`) |
| `os.s` | the six system calls, one short routine each. The six `syscall` are the only instructions of `doppio` that the Lean model of x86-64 (Kraken) does not describe: `Doppio/Start/Os.lean` does |
| `link.ld` | where the parts lie in memory; nothing in the binary is writable |
| `MANIFEST`, `SHA256SUMS` | the sha256 of `_start.s`, which Lean compares, and of the four files that the build reads |
| `TEXT-HOLDS-PINS` | read by the build script only: the name of a table that the checker's assembly must contain |

## Make the binary again

    bash checker/build-start.sh checker/asm /tmp/doppio.elf --layout none

It assembles and links `checker/asm/` and this folder twice, compares the two results, and prints the sha256. With the
same versions of as and ld as ours (2.41) it is that of `checker/bin/doppio`; with others the bytes can differ. It
needs python3, GNU as and ld, llvm-objdump and objcopy. `--layout none` leaves out a comparison with a layout table
that is not in this repository; the bytes do not depend on it.
