#!/usr/bin/env python3
"""arm/test.py FOLDER [--emu qemu-aarch64] : run arm/bin/doppio-arm and checker/bin/doppio on every .ndjson file of
FOLDER and compare the exit status and the output. On an AArch64 machine give --emu ''. A test, not a proof."""
import argparse, concurrent.futures, os, pathlib, subprocess, sys

here = pathlib.Path(__file__).resolve().parent
ap = argparse.ArgumentParser()
ap.add_argument("folder", type=pathlib.Path)
ap.add_argument("--emu", default="qemu-aarch64")
ap.add_argument("--timeout", type=int, default=120)
a = ap.parse_args()
files = sorted(a.folder.rglob("*.ndjson"), key=lambda f: -f.stat().st_size)


def run(cmd):
    try:
        p = subprocess.run(cmd, capture_output=True, timeout=a.timeout)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return "timeout", b"", b""


def one(f):
    return f, run([here.parent / "checker/bin/doppio", f]), run([*a.emu.split(), here / "bin/doppio-arm", f])


if not files:
    sys.exit("no .ndjson file there")
bad, count = 0, {}
with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
    for f, x, y in pool.map(one, files):
        count[x[0]] = count.get(x[0], 0) + 1
        if x != y:
            bad += 1
            print(f"DIFFERENT {f}: x86-64 {x}, AArch64 {y}")
print(f"{len(files)} files, {bad} different; exit statuses {count}")
sys.exit(1 if bad else 0)
