#!/usr/bin/env python3
"""Choose where to cut a file of proofs, so that several workers finish at about the same time.

    split.py FILE JOBS          prints JOBS-1 (or fewer) cut points, numbers of declarations

A cut point c means: one worker checks the declarations before number c, the next one goes on from c.
NOTHING HERE MATTERS FOR CORRECTNESS. A bad cut point makes the run slower, never wrong: doppio-par makes ranges
without a gap from whatever this file answers, and checks that itself.

How: the time to check a declaration is close to proportional to the bytes that it takes in the file (its own line and
the lines of expressions before it). So the file is cut by bytes, and then a byte offset is turned into the number of
the declaration there. Reading 800 MB to count the declaration lines would take about as long as checking the file, so
in a large file they are counted in 2048 windows of 8 KB, evenly spread.

The number of a declaration is its place in the order in which doppio checks. That is the order in the file, except
that five basic types come first (from the file, or built in when the file lacks them) and that a few definitions
about Nat are moved forward. This file ignores both: the error is a few declarations.
"""
import os
import re
import sys

WINDOW = 8192               # bytes looked at in one place
PLACES = 2048               # how many places at most
MIN_BYTES = 2_000_000       # do not start another worker for less than this
# The time that a worker spends on a byte before its range, as a part of the time for a byte in its range.
BEFORE = 0.10

DECLARATION = re.compile(rb'\n[ \t]*\{[ \t]*"(?:thm|def|opaque|inductive|axiom|quot)"')


def fractions(jobs):
    """Where to cut, as fractions of the file's bytes: a[0] = 0 < a[1] < ... < 1.

    A worker with the range from a to b needs  BEFORE*a + (b - a)  on top of the time to read the file, which is the
    same for all. Equal times t mean  b = a + t - BEFORE*a; t is chosen so that the last range ends at 1.
    """
    t = BEFORE / (1 - (1 - BEFORE) ** jobs)
    cuts, a = [], 0.0
    for _ in range(jobs - 1):
        a += t - BEFORE * a
        cuts.append(a)
    return cuts


def split(fd, size, jobs):
    """Cut points for the open file fd, in ascending order; at most jobs-1 of them."""
    jobs = min(jobs, size // MIN_BYTES)
    if jobs < 2:
        return []
    step = max(WINDOW, size // PLACES)
    wanted = [f * size for f in fractions(jobs)]
    cuts, seen = [], 0.0
    for offset in range(0, size, step):
        while len(cuts) < len(wanted) and wanted[len(cuts)] <= offset:
            cuts.append(round(seen))
        window = os.pread(fd, WINDOW + 16, offset)
        found = sum(1 for m in DECLARATION.finditer(window) if m.start() < WINDOW)
        seen += found * (step / WINDOW)
    # Drop cuts that would leave a worker with nothing to do.
    return [c for i, c in enumerate(cuts) if 0 < c < seen and (i == 0 or c > cuts[i - 1])]


if __name__ == "__main__":
    if len(sys.argv) != 3 or not sys.argv[2].isdecimal() or int(sys.argv[2]) < 1:
        sys.exit("usage: split.py FILE JOBS")
    with open(sys.argv[1], "rb") as f:
        print(*split(f.fileno(), os.fstat(f.fileno()).st_size, int(sys.argv[2])))
