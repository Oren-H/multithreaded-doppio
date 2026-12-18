# assembly: how the binary is made from the text

The checker's assembly text is a pinned set under `text/`: 380 `.s` files and a `MANIFEST` that lists them, in link
order, with their sha256. `assembly/` holds what makes the binary from the text, and nothing of the text itself. The
make record `assembly/MADE-FROM.tsv` has one row: the binary `programs/F2U-62cf02c3.elf`, its sha256, the text set
`text/e358ed43/` with the sha256 of its `MANIFEST`, the tools and the maker's command. In the names, `F2` and `F2U`
stand for this text. The paths in the table below are relative to `assembly/`.

| Path | What |
|---|---|
| `tools/make_binary`, `tools/maker/` | the maker: it checks the syntax and the instruction forms of every file, assembles the files unchanged as one unit with GNU as, compiles the harness with gcc, links with GNU ld, and reads every written instruction back from the disassembly of the linked file (llvm-objdump). `tools/maker/subst.py` puts the values of the layout table into a template |
| `harness/` | the harness, about 140 lines of C with no C library (`harness/main.c`): the process entry, the mapping of the input and of the work region, the calls (`cl_parse`, one `madvise` call that gives the mapped input's pages back, `cl_fold` with the same six arguments; with `--one-call`, `cl_check` alone), the printing of the answer. It is in the binary and outside the theorems; `harness/README.md` lists the conditions of a call and why each holds. `harness/pins/` holds con-leche's own pin files with their licence and origin note |
| `layout/` | the layout table (`layout/R0.tsv`) and the 360 templates (under `layout/tmpl/`) from which the files of the text that hold layout constants were made; the maker checks each such file against its template |
| `MADE-FROM.tsv` | the make record |
| `remake.sh` | makes the binary of the make record again from its text and compares its sha256 with the record, with `programs/SHA256SUMS` and with the file under `programs/` |
| `build.sh` | builds the checker with the tools at hand (`make` at the top of the repository calls it) and compares the written code and tables of what it built with those of the binary of record |

**How to make it again.** From the top of the folder: `bash assembly/remake.sh . <a new folder>`. The script checks the
sha256 of the set's `MANIFEST`, runs the maker on the files of the set in the order of the `MANIFEST`, and compares the
sha256 of the file it made with the make record and with `programs/SHA256SUMS`. The maker needs gcc, GNU as and ld, and
llvm-objdump, and the bytes depend on their versions (the make record names the versions the binary was made with). A
passing run prints `remake: F2U-62cf02c3.elf: SAME` and ends with `PASS 1 of 1`.

**Building with other tool versions.** `make` (or `bash assembly/build.sh <out file>`) runs the same maker and writes
`./checker`. With another gcc the harness compiles to other bytes, so the sha256 of the whole file is not that of the
binary of record. The script therefore compares the two sections that hold the written code and the written tables,
`.hand.text` and `.hand.rodata`, with those of `programs/F2U-62cf02c3.elf`: they must be the same byte for byte, and
the script ends with `SAME` only then.

**What the binary holds outside the proved code.** Its harness. The written code is alone in its own segment and the
written tables in theirs (`harness/link.ld`). Every written function is under a proved entry: `cl_parse` and `cl_fold`
are the entries of the two-step theorem, and `cl_check`, the first function of the text, is the entry of the one-call
theorem. What the harness does outside the proved code: before the first call it starts the process and maps the input and
one fresh work region (the pin data is part of the binary); it calls `cl_parse`; between the calls it reads the answer
and, when that is PARSED, gives the input's pages back with one `madvise` call; it calls `cl_fold` with the same six
arguments; it prints the answer. Run with `--one-call` the binary makes one call of `cl_check` instead.
