# checker: the program, and how its binary is made

Everything the binary is made of is in this folder. The paths in the table are relative to it.

| Path | What |
|---|---|
| `asm/` | the checker's assembly: 383 `.s` files and a `MANIFEST` that lists them, in link order, with their sha256. The theorems are about these files (Lean reads them through `Leap/Asm.lean`, which pins the sha256 of the `MANIFEST`). One of them, `pn_data.s`, holds no code: it is con-leche's pin data (its four pin files, each after its byte length) as tables |
| `harness/` | the harness, about 140 lines of C with no C library (`harness/main.c`): the process entry, the mapping of the input and of the work region, the calls (`cl_parse`, one `madvise` call that gives the mapped input's pages back, `cl_fold` with the same six arguments; with `--one-call`, `cl_check` alone), the printing of the answer. It is in the binary and outside the theorems; `harness/README.md` lists the conditions of a call and why each holds. `harness/TEXT-HOLDS-PINS` names the table that the maker requires of an assembly made with this harness, which hands over no pin data |
| `start/` | the same start written in assembly (`start/_start.s`, 216 instructions that Lean reads, and `start/os.s`, the six system calls), with its link script. `bin/leap-asm` is the checker linked with it instead of the harness: no C in it, no gcc to make it. `Leap/Start/` proves, from the point where the command line is read, that every run ends at the exit and that the exit status 0 means an accepted input; `start/README.md` says what is proved, what is taken and how the two binaries were compared |
| `maker/` | the maker (`maker/make_binary`, `maker/mkbin.py`): it checks the syntax and the instruction forms of every assembly file, assembles the files unchanged as one unit with GNU as, compiles the harness with gcc (a harness file named `*.s` is assembled with GNU as instead, so `start/` needs no gcc), links with GNU ld, and reads every written instruction back from the disassembly of the linked file (llvm-objdump). `maker/layout/` holds the layout table (`R0.tsv`) and the 360 templates (`tmpl/`) from which the assembly files that hold layout constants were made; the maker checks each such file against its template (`maker/subst.py` puts the values of the table into a template). `maker/PIN-DATA.tsv` records the length and the sha256 of con-leche's pin data; the maker reads the pin tables back from the linked binary and refuses other bytes |
| `bin/` | the binary of record `leap` (ELF, Linux x86-64), `SHA256SUMS` with its sha256, and the make record `MADE-FROM.tsv`: one row with the binary, its sha256, the folder of the assembly with the sha256 of its `MANIFEST`, the tools and the maker's command. Beside it `leap-asm`, the same written code and tables with the assembly start code of `start/`; it is not a binary of record and has no row |
| `remake.sh` | makes the binary of record again from the assembly and compares its sha256 with the make record, with `bin/SHA256SUMS` and with `bin/leap` |
| `build.sh` | builds the checker with the tools at hand (`make` at the top of the repository calls it) and compares the written code and tables of what it built with those of the binary of record |
| `build-asm.sh` | builds `leap-asm`: the maker's command of the make record with `--harness checker/start`. No gcc. It compares the written code and tables of what it built with those of the binary of record, and reports the sha256 of the whole file beside that of `bin/leap-asm` |

**How to make it again.** From the top of the repository: `bash checker/remake.sh . <a new folder>`. The script checks
the sha256 of the `MANIFEST` and of every file it names, runs the maker on the files in the order of the `MANIFEST`,
and compares the sha256 of the file it made with the make record and with `checker/bin/SHA256SUMS`. The maker needs
gcc, GNU as and ld, and llvm-objdump, and the bytes depend on their versions (the make record names the versions the
binary was made with). A passing run prints `remake: leap: SAME` and ends with `PASS 1 of 1`.

**Building with other tool versions.** `make` (or `bash checker/build.sh <out file>`) runs the same maker and writes
`./leap`. With another gcc the harness compiles to other bytes, so the sha256 of the whole file is not that of the
binary of record. The script therefore compares the two sections that hold the written code and the written tables,
`.hand.text` and `.hand.rodata`, with those of `checker/bin/leap`: they must be the same byte for byte, and the script
ends with `SAME` only then.

**What the binary holds outside the proved code.** Its harness. The written code is alone in its own segment and the
written tables in theirs (`harness/link.ld`). Every written function is under a proved entry: `cl_parse` and `cl_fold`
are the entries of the two-step theorem, and `cl_check`, the first function of the assembly, is the entry of the
one-call theorem. What the harness does outside the proved code: before the first call it starts the process and maps
the input and one fresh work region (the pin data are tables of the assembly); it calls `cl_parse`; between the calls it
reads the answer and, when that is PARSED, gives the input's pages back with one `madvise` call; it calls `cl_fold`
with the same six arguments; it prints the answer. Run with `--one-call` the binary makes one call of `cl_check`
instead.
