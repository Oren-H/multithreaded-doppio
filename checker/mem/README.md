# checker/mem: an experiment with less memory

**These programs are not verified.** No theorem speaks of their bytes. They are the release (`checker/bin/doppio`) and
`doppio-par` with about 170 changed lines (`mem.patch`) and one new file (`asm/mem_sizes.s`). The release's files are not touched:
`build.sh` patches a temporary copy.

    bash checker/mem/build.sh                      makes bin/doppio-mem and bin/doppio-par-mem, a few seconds
    bash checker/mem/build.sh --test               and bin/doppio-par-mem-test, which starts children for small files too
    checker/mem/bin/doppio-mem FILE                like doppio FILE
    checker/mem/bin/doppio-par-mem FILE --jobs 4   like doppio-par FILE --jobs 4

## What is different

- **Tables sized from the file.** The tables of results (types, weak head forms, other results, compared pairs, `lm`) start
  small, by the length of the file, and never get larger than the release's. The first three double when they are full.
- **Forgetting.** The room for temporary expressions is limited to twice the parsed ones plus 64M words. Beyond it the
  release's own flush (`cap_flush`) forgets the temporary expressions and the results.
- **Children** start with half of the slots, because each does a part of the work.
- **After parsing,** the lists from the file's numbers to the expressions are given back to Linux.
- **Huge pages** only where the memory fills evenly.
- **When memory runs out,** the second try uses the release's sizes.

With `--work-gib 264` or more the release uses another layout. There only the advice on huge pages differs.

## Measurements

4 processors, 16 GB, medians of 9 interleaved runs, whole libraries exported from Lean 4.37. Memory is the peak over all processes.

| File | Jobs | Time, release and new | Memory, release and new |
|---|---|---|---|
| `Init` (369 MB) | 1 | 2.3 s, 2.3 s | 1.43 GiB, 0.74 GiB |
| `Init` | 4 | 1.4 s, 1.3 s | 3.63 GiB, 1.72 GiB |
| `Std` (606 MB) | 1 | 3.6 s, 3.6 s | 2.38 GiB, 1.36 GiB |
| `Std` | 4 | 2.1 s, 2.1 s | 5.40 GiB, 2.98 GiB |
| `Lean` (811 MB) | 1 | 4.5 s, 4.5 s | 2.69 GiB, 1.63 GiB |
| `Lean` | 4 | 2.9 s, 2.8 s | 5.86 GiB, 3.33 GiB |

## Tests

The exit status was the release's for the 238 Arena files, 10 library modules and 5 broken copies of `Init`, with one and with
several processes, with `--work-gib` 14, 21 and 300, and in builds with tiny tables that flush, grow and start again all the time.
`checker/par/test.py`, run on a copy with these programs, found 0 problems.

## Not tested

- Mathlib, or any file larger than `Lean`. No flush came up by itself on `Lean`; each one forced there cost about 0.4 s.
- A machine without huge pages, and memory that really runs out (the second try was only forced).
