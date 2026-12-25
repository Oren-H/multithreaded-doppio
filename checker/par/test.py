#!/usr/bin/env python3
"""test.py FOLDER: doppio-par must give the same exit status as the verified checker/bin/doppio on every *.ndjson file
under FOLDER: with its own cuts, with random cuts, and with the standard descriptors closed. Exits with 1 if not."""
import collections
import glob
import os
import random
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

PAR = os.path.dirname(os.path.abspath(__file__))
RELEASE = os.path.join(PAR, "..", "bin", "doppio")
KINDS = [b'"%s":' % k for k in (b"thm", b"def", b"opaque", b"inductive", b"axiom", b"quot")]


def status(program, file, options="", closed=""):
    command = ["bash", "-c", f'exec "$0" "$1" {options} {closed}', program, file]
    try:
        return subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=120).returncode
    except subprocess.TimeoutExpired:
        return "timeout"


def check(file):
    with open(file, "rb") as f:
        count = sum(any(k in line[:200] for k in KINDS) for line in f)
    rng = random.Random(file)
    cuts = "--cuts " + ",".join(map(str, sorted(rng.sample(range(1, count + 9), min(3, count + 8)))))
    expected = status(RELEASE, file)
    different = []
    for options, closed in (("--jobs 4", ""), ("--jobs 4", "<&-"), ("--jobs 4", ">&-"), (cuts, ""),
                            (cuts, "<&- >&- 2>&-")):
        got = status(os.path.join(PAR, "doppio-par"), file, options, closed)
        if got != expected:
            different.append(f"{file} {options} {closed}: doppio {expected}, doppio-par {got}")
    return expected, different


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: test.py FOLDER")
    files = sorted(glob.glob(os.path.join(sys.argv[1], "**", "*.ndjson"), recursive=True))
    if not files:
        sys.exit("no *.ndjson files there")
    with ThreadPoolExecutor(2) as pool:
        results = list(pool.map(check, files))
    print(len(files), "files, statuses of doppio:", dict(collections.Counter(e for e, _ in results)))
    different = [d for _, ds in results for d in ds]
    print(*different, f"{len(different)} differences", sep="\n")
    sys.exit(bool(different))
