# The harness of the written binaries (x86-64 Linux, no libc)

The harness is OUTSIDE THE THEOREMS; it holds no logic of any operation of the checker. It maps the input, the pin
buffer, a zero work region and a call stack, calls `cl_check` once through a trampoline that checks the kept
registers (with `--steps two`: `cl_parse`, then `cl_fold`), prints one line and exits.

| File | What |
|---|---|
| `hsys.h` | types, x86-64 system calls (inline `syscall`), `struct stat` |
| `hlib.c` | `memcpy`/`memset`/`memcmp` (for gcc's own use), printing, `h_die` (exit 125) |
| `start.S` | `_start`; `hcall`, the trampoline (marked rbx rbp r12-r15, rsp from the harness's stack, EFLAGS.AC cleared, `cld`, call, records rax rdx, the six kept registers, rsp, rflags, MXCSR, the x87 control word); `h_restorer` |
| `main.c` | modes `FILE`, `check`, `time`, `info`, `rig` (calls `rig_main`, a weak symbol, when one is linked in); options; the mappings; signals; the two-step call; the timer that gives memory back |
| `pins.S`, `pins/` | the default pin buffer: con-leche's own four pin dumps (copied unchanged, `pins/ORIGIN.md`, Apache 2.0), each after its 64-bit length word, embedded by `.incbin` in the harness's read-only data and handed as is (no copy); `--pins none` gives an empty buffer, `--pins F` a file (test options) |
| `link.ld` | written code alone at 0x20000000 (`.hand.text`, R X) and 0x30000000 (`.hand.rodata`, R); harness from 0x401000 |

## Build

The maker (`assembly/tools/maker/mkbin.py`) compiles every `.c` and `.S` file of this folder with gcc to an object
`H_<stem>.o` (the folder is on the include path, which finds `pins/*.json`), assembles the files of the text as one
unit with GNU as, and links with GNU ld under `link.ld`. The command lines are the lists `HARNESS_CFLAGS`, `AS` and
`LD` at the top of `mkbin.py`.

## Call and answer

`cl_check(rdi in, rsi in_len, rdx pins, rcx pins_len, r8 work, r9 work_len)`, the answer in `rax` (0 ACCEPT,
1 REJECT, 2 DECLINE, 3 NO_CLAIM), a detail word in `rdx` (printed, not interpreted). At the call: `rsp` is 8 mod 16
(System V), the direction flag and the alignment-check flag EFLAGS.AC are clear, rbx rbp r12-r15 hold marks, rax
r10 r11 hold junk. Exit status: 0 ONLY
when the call returned with rax = 0 and everything kept; 1, 2, 3 likewise; 4 rax outside 0..3; 5 a fault
(SIGSEGV, SIGBUS, SIGILL, SIGFPE, SIGTRAP) or the timeout; 6 a kept register, rsp, the direction flag, MXCSR's
control bits or the x87 control word changed; 7 the processor lacks a feature the harness asks for
(cl_check is not called; line `verdict none status cpu-missing <names>`); 8 the `info` mode (not a
verdict: a FILE named `info` never exits 0); 9 a handed region meets the written code (cl_check is not called; line
`verdict none status region-overlaps-text <region> <span>`); 125 a failure of the harness (usage, a file, memory).

EFLAGS.AC: with AC = 1 every unaligned data access faults under Linux, and Kraken has no field for it, so the
trampoline clears AC before the call (pushfq / andq / popfq on the harness's own stack, next to `cld`) and again
after it. `start.S` built with `-DH_PLANT_AC` sets AC at the call instead: a test build, in which an unaligned load
of the entry faults.

Code and data apart: the statement admits a call only when no address of its write set is an address of the text's
instruction bytes (`CodeApart` in `ConLecheX86/Check/Statement2.lean`). Before every call `regions_apart`
(main.c) compares each handed region (input, pins, work region, the call stack with its return cell) with the
written code's text span and read-only span (`__hand_text_start/_end`, `__hand_ro_start/_end`, defined in
`link.ld`), exactly under wrap, and exits 9 with no call on a hit. Builds with `-DH_PLANT_OVERLAP=1..4` are test
builds that move one region onto the written code (input onto the text, pins onto the read-only span, work region
over the text, stack over the text's end); they exit 9 with the region named.

Processor test: before the call, cpuid leaf 1 ECX bits 23 POPCNT, 26 XSAVE, 27 OSXSAVE, 28 AVX; leaf 7 subleaf 0
EBX bits 3 BMI1, 5 AVX2, 8 BMI2, 19 ADX; XCR0 (xgetbv 0, read only when OSXSAVE is set) bits 1 and 2. If one is
missing the harness exits 7 without a call. A build with `-DH_CPU_PRETEND_MISSING=<mask>` (bit k = row k of
`cpu_req` in main.c) treats those bits as missing: the test of the refusal path.

Memory handed to the call: `in` = the input's bytes, read into an anonymous mapping (default `--in read`, with
huge pages), read-only, zero to the end of its last page, an inaccessible guard page after it; `pins` = the embedded
pin buffer (2660850 bytes; the binary reads no file at run time besides the input); `work` = `--work-gib` GiB
(default 4096) of anonymous zero memory, `MAP_NORESERVE` (only touched pages cost memory), huge pages advised
(default `--thp all`), an inaccessible guard page directly below it and one directly above it; the stack:
`--stack-mib` MiB (default 1024) with a guard page below it.

Test guards (`--guard-at OFF`, up to 8, a TEST AID): the page `[W' + OFF - 4096, W' + OFF)` is made inaccessible,
`W'` = the work base rounded up to 2 MiB (the layout's rule, row `S_WBASE` of `assembly/layout/R0.tsv`).
With `OFF` = the table's `W_STACK_LO` it is the page directly below the stack area's low end, so a stack use that
goes past the stack limit's room faults (exit 5) instead of writing the areas below. A run with a test guard is
outside the statement's call condition (the work region is not all writable); the arena's call form never passes
it. Each guard is reported on stderr.

## Why read with huge pages (measured)

The leaderboard counts the whole process, kernel included. A function that reads one byte of every 4 KiB page of
an input of 347,772,063 bytes, `perf stat -e instructions`, user and kernel: `--in mmap` 48.8 M instructions
(5,315 page faults), `--in populate` 92.5 M, `--in read` (small pages) 356.3 M (84,913 faults),
`--in read --thp all` 33.9 M (598 faults). The default is the last one. A stub entry that returns at once costs
about 2,500 user-level instructions of harness in all.

## Input release (`--release`): the mapped input's pages are given back

With `--in mmap` (or `populate`) a profiling timer (ITIMER_PROF, `--release-ms`, default 10 ms of process CPU time)
interrupts the call; its handler runs on the harness's alternate signal stack, gives the input's pages back
(MADV_DONTNEED on the private read-only file mapping: the page tables only; a later read faults the same bytes in
from the file) and reads the state word S_ORDER_N (W' + 1200, a row of `R0.tsv`; zero in a fresh work region,
written once by pr_prepare right after fr_parse of the input). At the first tick that sees it nonzero the last
give-back is made and the timer stops. `--release behind` (default with mmap/populate): every tick gives back;
`end`: only the last one; `off`: no timer; `protect` (TEST AID): after the parse the input is made PROT_NONE, so a
later read faults (exit 5). Refused with `--in read` (anonymous pages would come back as zeros).
`--release-report`: ticks on stderr.

## The files a run reads must not change during the run

With `--in mmap` or `--in populate` the input is a private read-only mapping of the file. The checker cannot write the
file, but the mapping does not freeze it: if another process rewrites the file in place during a run, a later read can
see other bytes than an earlier one. The same holds for a pin file named with `--pins`, between `cl_parse` and
`cl_fold` too. The statements are about a call whose input and pin bytes are fixed, so the caller keeps both files
unchanged for the length of the run; `--in read` copies the input into memory first.

## Known defects of test aids

They are in the binary of record and not on its call line (`check <input> --work-gib N --in mmap --steps two`):

- `--steps-neg twice`: the line about the second `cl_fold` is printed, but the verdict line and the exit status are the
  first fold's.
- `--steps-neg other-pins` together with `--pins none`: the harness ends with exit 125 before the call, because it asks
  for a mapping of length zero.
- `time --reps R` with `--release-report`: the counts reported for a repetition include those of the repetitions
  before it.
