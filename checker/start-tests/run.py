#!/usr/bin/env python3
"""run.py: the tests of the start code (checker/start) against Linux.

usage: run.py --bin BINARY --tools FOLDER --exports FOLDER --out NEW-FOLDER [--ref 'COMMAND {}'] [--jobs N]
              [--groups a,b,...] [--seed S]

BINARY     the checker linked with checker/start (gate/maker/make.sh)
--tools    the folder with the programs `trace` and `filter` (made by start-tests/build.sh)
--exports  a folder of small export files (*.ndjson), for example con-leche's tests/e2e
--ref      a command of another binary with the same checker text; {} stands for the input file. The group `answers`
           compares the exit status with it.
--out      a new folder: the inputs that the tests make, and results.tsv with one row per run

Groups (each one independent of the others):
  answers   every export as a regular file: the traced calls meet the contract; the bytes read are the file's; the
            exit status is the one of --ref
  kinds     what FILE can be: pipes, FIFOs, /proc and /sys files, devices, directories, links, closed descriptors
  short     short reads: lengths cut at random, writers that deliver in pieces
  replace   FILE renamed over, appended to, cut, rewritten while it is read
  errors    a system call that fails, at every place of the sequence
  sizes     inputs around the size of the input's memory
  cmdline   generated command lines against the definition `command_line` below
  entry     the kernel's entry state for environments of many lengths; an empty argument vector
  filter    a launcher that answers calls in the kernel's place: what the stated premise is for

The property tested in every run that ends with the status 0 (group filter apart): the bytes that `read` gave,
written to a regular file, get the status 0 from the same binary too. `trace` checks each call against the contract.
Last line: "start-tests: PASS ..." (exit 0) or "start-tests: FAILED ..." (exit 1).
"""
import argparse
import concurrent.futures as cf
import hashlib
import itertools
import os
import random
import re
import subprocess
import sys
import threading
import time

sys.set_int_max_str_digits(0)
ap = argparse.ArgumentParser()
ap.add_argument("--bin", required=True)
ap.add_argument("--tools", required=True)
ap.add_argument("--exports", required=True)
ap.add_argument("--out", required=True)
ap.add_argument("--ref")
ap.add_argument("--jobs", type=int, default=min(24, os.cpu_count() or 1))
ap.add_argument("--groups", default="answers,kinds,short,replace,errors,sizes,cmdline,entry,filter")
ap.add_argument("--seed", type=int, default=1)
A = ap.parse_args()
BIN, TOOLS, OUT = (os.path.abspath(x) for x in (A.bin, A.tools, A.out))
TRACE, FILTER = TOOLS + "/trace", TOOLS + "/filter"
os.mkdir(OUT)
LIMIT = 60
lock = threading.Lock()
rows, failures, counter = [], [], itertools.count(1)
answer_of = {}          # sha256 of an input -> the status of the binary on it as a regular file


def new(name, data=None):
    p = "%s/%05d-%s" % (OUT, next(counter), name)
    if data is not None:
        with open(p, "xb") as f:
            f.write(data)
    return p


def record(group, case, status, fields, problems):
    with lock:
        rows.append((group, case, str(status), fields.get("read", "-"), fields.get("reads", "-"),
                     fields.get("violations", "-"), fields.get("seq", "-"), "; ".join(problems) or "ok"))
        for p in problems:
            failures.append("%s: %s: %s" % (group, case, p))


def regular(data):
    """The status of the binary on these bytes as a regular file."""
    h = hashlib.sha256(data).hexdigest()
    with lock:
        if h in answer_of:
            return answer_of[h]
    st = subprocess.run([BIN, new("copy.ndjson", data)], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                        timeout=LIMIT).returncode
    with lock:
        answer_of[h] = st
    return st


def fields_of(line):
    head, _, path = line.partition(" path=")
    d = dict(x.split("=", 1) for x in head.split(" ") if "=" in x)
    d["path"] = bytes.fromhex(path)
    return d


def traced(group, case, args, opts=(), want=None, want_read=None, stdin=subprocess.DEVNULL, env=None, cwd=None,
           pass_fds=(), judge=True, allow_timeout=False, expect_gib=None, want_err=None, want_path=None, preexec=None):
    """One traced run. want: the status, a set of them, or None (any). want_read: the bytes `read` must have given."""
    cap = new("read.bin")
    cmd = [TRACE, "--capture", cap, *opts, "--", BIN, *args]
    problems = []
    try:
        p = subprocess.run(cmd, stdin=stdin, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=LIMIT, env=env,
                           cwd=cwd, pass_fds=pass_fds, preexec_fn=preexec)
    except subprocess.TimeoutExpired:
        record(group, case, "timeout", {}, [] if allow_timeout else ["no end after %d s" % LIMIT])
        return None, b"", {}
    lines = [x for x in p.stdout.decode("latin-1").split("\n") if x]
    last = [x for x in lines if x.startswith("status=")]
    if not last:
        record(group, case, "?", {}, ["the tracer gave no result: %s" % p.stderr.decode("latin-1")[:200]])
        return None, b"", {}
    f = fields_of(last[-1])
    status = int(f["status"])
    data = open(cap, "rb").read()
    problems += [x for x in lines if x.startswith("VIOLATION")]
    if int(f["read"]) != len(data) and "--answer" not in opts:
        problems.append("read gave %s bytes, captured %d" % (f["read"], len(data)))
    if want is not None and status not in (want if isinstance(want, (set, tuple)) else (want,)):
        problems.append("status %d, wanted %s" % (status, want))
    if want_read is not None and data != want_read:
        problems.append("the bytes read (%d) are not the %d bytes given" % (len(data), len(want_read)))
    if judge and status in (0, 1, 2, 3):
        r = regular(data)
        if r != status:
            problems.append("status %d, but the same bytes as a regular file get %d" % (status, r))
    if status in (0, 1, 2, 3) and "verdict %d" % status not in lines:
        problems.append("no line 'verdict %d'" % status)
    if expect_gib is not None and int(f["gib"]) != expect_gib:
        problems.append("N read as %s, wanted %d" % (f["gib"], expect_gib))
    if want_path is not None and f["path"] != want_path:
        problems.append("opened %r, wanted %r" % (f["path"], want_path))
    if want_err is not None:
        got = p.stderr.decode("latin-1")
        if got != want_err + USAGE:
            problems.append("said %r, wanted %r" % (got, want_err + USAGE))
    record(group, case, status, f, problems)
    return status, data, f


E = {"no_map": "doppio: cannot map memory (the input, or a work region this large)",
     "bad_number": "doppio: --work-gib takes a number of GiB, 1 to 65536",
     "unknown": "doppio: unknown argument", "no_file": "doppio: no input file",
     "no_open": "doppio: cannot open the input file", "no_read": "doppio: cannot read the input file",
     "too_large": "doppio: the input is not smaller than the work region (--work-gib)",
     "no_give_back": "doppio: cannot give the input's pages back"}
# what follows on the standard error after each of them
USAGE = "\nusage: doppio FILE [--work-gib N]\n"

exports = sorted(f for f in os.listdir(A.exports) if f.endswith(".ndjson"))
EXP = {f: open(os.path.join(A.exports, f), "rb").read() for f in exports}


def pick(wanted, n):
    """n exports of 20 lines or more that get one of the wanted statuses, small ones first."""
    out = []
    for f in sorted(EXP, key=lambda f: (len(EXP[f]), f)):
        if EXP[f].count(b"\n") >= 20 and regular(EXP[f]) in wanted:
            out.append((f, EXP[f]))
            if len(out) == n:
                break
    return out


def spread(n):
    """n exports, with every status that occurs among the small ones."""
    small = sorted(EXP, key=lambda f: (len(EXP[f]), f))
    by = {}
    for f in small[:240]:
        by.setdefault(regular(EXP[f]), []).append(f)
    out = []
    while len(out) < n and any(by.values()):
        for s in sorted(by):
            if by[s] and len(out) < n:
                out.append(by[s].pop(0))
    return [(f, EXP[f]) for f in out]


# ------------------------------------------------------------------------------------------------------ the groups
def g_answers(run):
    def one(f):
        st, data, _ = traced("answers", f, [os.path.join(os.path.abspath(A.exports), f)], want_read=EXP[f],
                             judge=False)
        with lock:
            answer_of.setdefault(hashlib.sha256(EXP[f]).hexdigest(), st)
        if A.ref:
            cmd = [x.replace("{}", os.path.join(os.path.abspath(A.exports), f)) for x in A.ref.split()]
            r = subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=LIMIT).returncode
            if r != st:
                with lock:
                    failures.append("answers: %s: status %s, the other binary %d" % (f, st, r))
    for f in exports:
        run(one, f)


def g_kinds(run):
    good, bad = pick({0}, 1)[0][1], pick({1, 3}, 1)[0][1]
    cases = [("accepted", good), ("not-accepted", bad)] + [("e-" + n, d) for n, d in spread(12)]

    def pipe(name, d):
        want = regular(d)
        r, w = os.pipe()
        t = threading.Thread(target=feed, args=(w, d))
        t.start()
        traced("kinds", "pipe /dev/fd: " + name, ["/dev/fd/%d" % r], want=want, want_read=d, pass_fds=(r,))
        os.close(r)
        t.join()

    def stdin_pipe(name, d):
        want = regular(d)
        r, w = os.pipe()
        t = threading.Thread(target=feed, args=(w, d))
        t.start()
        traced("kinds", "pipe /dev/stdin: " + name, ["/dev/stdin"], want=want, want_read=d, stdin=r)
        os.close(r)
        t.join()

    def fifo(name, d):
        want = regular(d)
        p = new("fifo")
        os.mkfifo(p)
        t = threading.Thread(target=lambda: feed(os.open(p, os.O_WRONLY), d))
        t.start()
        traced("kinds", "FIFO: " + name, [p], want=want, want_read=d)
        t.join()

    def environ(name, d):
        # /proc/self/environ of a process whose environment holds the export: a file of size 0 with bytes
        env = {b"X": d}
        full = b"X=" + d + b"\0"
        want = regular(full)
        traced("kinds", "/proc/self/environ: " + name, ["/proc/self/environ"], want=want, want_read=full, env=env)

    def environ_plain():
        # the review's case: the environment is exactly an export that is not accepted
        d = b'\n{"in":1,"str":{"pre":0,"str":"False"}}\n\n{"ie":0,"const":{"name":1,"us":[]}}\n\n' \
            b'{"in":2,"str":{"pre":0,"str":"oops"}}\n\n{"thm":{"all":[2],"levelParams":[],"name":2,"type":0,"value":0}}\n'
        st = regular(d)
        if st == 0:
            record("kinds", "the review's export", st, {}, ["accepted as a regular file"])
        environ("the review's export", d)
        pipe("the review's export", d)
        stdin_pipe("the review's export", d)
        fifo("the review's export", d)

    def link(name, d):
        want = regular(d)
        p, q = new("target.ndjson", d), new("link")
        os.symlink(p, q)
        traced("kinds", "symbolic link: " + name, [q], want=want, want_read=d)
        fd = os.open(p, os.O_RDONLY)
        os.rename(p, p + ".moved")
        traced("kinds", "/proc/self/fd of a moved file: " + name, ["/proc/self/fd/%d" % fd], want=want, want_read=d,
               pass_fds=(fd,))
        os.close(fd)
        m = os.memfd_create("export")
        os.write(m, d)
        traced("kinds", "memory file: " + name, ["/dev/fd/%d" % m], want=want, want_read=d, pass_fds=(m,))
        os.close(m)

    for n, d in cases:
        run(pipe, n, d)
        run(stdin_pipe, n, d)
        run(fifo, n, d)
        run(link, n, d)
        if b"\0" not in d and len(d) < 100000:
            run(environ, n, d)
    run(environ_plain)
    one = ["--work-gib", "1"]
    for f in ["/proc/version", "/proc/self/cmdline", "/proc/cpuinfo", "/proc/self/maps", "/proc/self/status",
              "/proc/meminfo", "/proc/filesystems", "/sys/kernel/mm/transparent_hugepage/enabled",
              "/sys/fs/cgroup/cgroup.controllers", "/proc/sys/kernel/ostype", "/proc/self/smaps", "/proc/interrupts"]:
        if os.path.exists(f):
            run(lambda f=f: traced("kinds", f, [f]))
    run(lambda: traced("kinds", "/dev/null (no byte)", ["/dev/null"], want_read=b"", want=regular(b"")))
    for f in ["/dev/zero", "/dev/full", "/dev/urandom"]:
        run(lambda f=f: traced("kinds", f + " (no end)", [f] + one, want=125, want_err=E["too_large"]))
    for f in ["/proc/self/mem", "/proc/kcore", "/proc/kmsg", "/dev/tty", "/dev/mem", "/proc/self/pagemap"]:
        run(lambda f=f: traced("kinds", f, [f] + one, want={125, 1, 2, 3}, preexec=os.setsid))
    for f in ["/", ".", "/proc", "/proc/self", "/proc/self/fd", "/sys", "/sys/fs/cgroup", "/dev", "/dev/shm", "/tmp",
              "/run", "/dev/pts", OUT]:
        run(lambda f=f: traced("kinds", "directory " + f, [f], want=125, want_err=E["no_read"], want_read=b""))
    run(lambda: traced("kinds", "directory . in /proc", ["."], want=125, want_err=E["no_read"], cwd="/proc"))
    sock = new("socket")
    import socket
    s = socket.socket(socket.AF_UNIX)
    cwd = os.getcwd()
    s.bind(os.path.relpath(sock, cwd)) if len(sock) > 100 else s.bind(sock)
    run(lambda: traced("kinds", "a socket", [sock], want=125, want_err=E["no_open"]))
    loop = new("loop")
    os.symlink(loop, loop)
    run(lambda: traced("kinds", "a link to itself", [loop], want=125, want_err=E["no_open"]))
    run(lambda: traced("kinds", "no such file", [OUT + "/none"], want=125, want_err=E["no_open"]))
    noread = new("unreadable", good)
    os.chmod(noread, 0)
    if os.geteuid():
        run(lambda: traced("kinds", "a file without read permission", [noread], want=125, want_err=E["no_open"]))
    run(lambda: traced("kinds", "an empty regular file", [new("empty", b"")], want_read=b""))

    def closed():
        # descriptors 0, 1 and 2 closed: FILE gets the descriptor 0
        def pre():
            for k in (0, 1, 2):
                os.close(k)
        for name, d in cases[:4]:
            st = subprocess.Popen([BIN, new("in.ndjson", d)], preexec_fn=pre).wait(LIMIT)
            record("kinds", "descriptors 0 to 2 closed: " + name, st, {},
                   [] if st == regular(d) else ["status %d, wanted %d" % (st, regular(d))])
    run(closed)


def feed(w, d, rng=None):
    """Write d to the descriptor w, whole or in random pieces with pauses, and close it."""
    try:
        i = 0
        while i < len(d):
            n = len(d) if rng is None else rng.choice((1, 7, 64, 1000, 4095, 4096, 4097, 20000))
            i += os.write(w, d[i:i + n])
            if rng is not None and rng.random() < 0.3:
                time.sleep(rng.random() * 0.002)
    except BrokenPipeError:
        pass
    finally:
        os.close(w)


def g_short(run):
    some = spread(60)

    def cut(name, d, seed):
        traced("short", "cut %d: %s" % (seed, name), [new("in.ndjson", d)], opts=["--short", str(seed)],
               want=regular(d), want_read=d)

    def pieces(name, d, seed):
        r, w = os.pipe()
        want = regular(d)
        t = threading.Thread(target=feed, args=(w, d, random.Random(seed)))
        t.start()
        traced("short", "pieces %d: %s" % (seed, name), ["/dev/fd/%d" % r], want=want, want_read=d, pass_fds=(r,))
        os.close(r)
        t.join()
    for i, (n, d) in enumerate(some):
        for k in range(3):
            run(cut, n, d, A.seed * 1000 + 3 * i + k)
        run(pieces, n, d, A.seed * 1000 + i)
    big = max(EXP.items(), key=lambda x: len(x[1]))
    for k in range(4):
        run(cut, big[0], big[1], A.seed * 1000 + 900 + k)


def g_replace(run):
    good, bad = pick({0}, 12)[-1][1], pick({1}, 3)[-1][1]
    gs, bs = regular(good), regular(bad)

    def renamed(name, a, b, when):
        f, other = new("file.ndjson", a), new("other.ndjson", b)
        traced("replace", "%s, %s" % (name, when), [f], want=regular(a), want_read=a,
               opts=["--at", "%s:mv -f '%s' '%s'" % (when, other, f)])
    for when in ("257:1:exit", "0:1:entry", "0:1:exit", "9:2:entry"):
        run(renamed, "an accepted file renamed over by another", good, bad, when)
        run(renamed, "a rejected file renamed over by an accepted one", bad, good, when)

    def before(a, b):
        f, other = new("file.ndjson", a), new("other.ndjson", b)
        traced("replace", "renamed over before it is opened", [f], want=regular(b), want_read=b,
               opts=["--at", "257:1:entry:mv -f '%s' '%s'" % (other, f)])
    run(before, good, bad)
    run(before, bad, good)

    def appended(name, a, b):
        f, other = new("file.ndjson", a), new("more", b)
        traced("replace", name, [f], want=regular(a + b), want_read=a + b,
               opts=["--at", "0:1:exit:cat '%s' >> '%s'" % (other, f)])
    run(appended, "appended to after the first read: a rejected export", good, bad)
    run(appended, "appended to after the first read: a broken line", good, b'{"thm":')
    run(appended, "appended to after the first read: nothing", good, b"")

    def late(name, a, b):
        f, other = new("file.ndjson", a), new("more", b)
        traced("replace", name, [f], want=regular(a), want_read=a,
               opts=["--at", "9:2:entry:cat '%s' >> '%s'" % (other, f)])
    run(late, "appended to after the end was read", good, bad)

    def cut(name, a, k, when, left):
        f = new("file.ndjson", a)
        traced("replace", name, [f], want_read=left, want=regular(left),
               opts=["--at", "%s:truncate -s %d '%s'" % (when, k, f)])
    run(cut, "cut to nothing before the first read", bad, 0, "0:1:entry", b"")
    run(cut, "cut in the middle before the first read", good, len(good) // 2, "0:1:entry", good[:len(good) // 2])
    run(cut, "cut to nothing after the first read", bad, 0, "0:1:exit", bad)
    run(cut, "cut to nothing after the first read, accepted", good, 0, "0:1:exit", good)

    def rewritten(name, a, b, when):
        # the same file, other bytes in place: with a mapping of the file the checker would see them
        f, other = new("file.ndjson", a), new("other", b)
        traced("replace", "%s, %s" % (name, when), [f], want=regular(a), want_read=a,
               opts=["--at", "%s:cat '%s' > '%s'" % (when, other, f)])
    broken = good.replace(b'"value"', b'"valve"', 1)
    for when in ("0:2:exit", "9:2:entry", "9:2:exit", "28:2:exit"):
        run(rewritten, "rewritten in place after it was read", good, broken, when)
        run(rewritten, "rewritten in place after it was read, a rejected file", bad, good[:len(bad)], when)

    def race(seed):
        # another process rewrites the file all the time; whatever was read is what is answered
        rng = random.Random(seed)
        f = new("file.ndjson", good)
        stop = threading.Event()

        def writer():
            while not stop.is_set():
                d = rng.choice((good, bad, good[:len(good) // 2], broken))
                fd = os.open(f, os.O_WRONLY | (os.O_TRUNC if rng.random() < 0.5 else 0))
                os.write(fd, d)
                os.close(fd)
        t = threading.Thread(target=writer)
        t.start()
        for k in range(12):
            traced("replace", "a writer all the time %d.%d" % (seed, k), [f], opts=["--short", str(seed * 100 + k)])
        stop.set()
        t.join()
    for s in range(12):
        run(race, A.seed * 100 + s)
    assert gs == 0 and bs == 1


def g_errors(run):
    good = pick({0}, 1)[0][1]
    f = new("good.ndjson", good)
    for what, e in (("ENOENT", 2), ("EINTR", 4), ("EACCES", 13), ("EMFILE", 24), ("ENOSYS", 38)):
        run(lambda what=what, e=e: traced("errors", "openat fails: " + what, [f], opts=["--answer", "257:1:%d" % -e],
                                          want=125, want_err=E["no_open"]))
    for what, e in (("EINTR", 4), ("EIO", 5), ("EAGAIN", 11), ("EFAULT", 14), ("EISDIR", 21), ("EINVAL", 22),
                    ("the last error number", 4095)):
        for k in (1, 2, 3, 5):
            # the k-th read fails, after k - 1 short ones
            run(lambda what=what, e=e, k=k: traced("errors", "read %d fails: %s" % (k, what), [f], want=125,
                                                   want_err=E["no_read"], judge=False,
                                                   opts=["--piece", "100", "--answer", "0:%d:%d" % (k, -e)]))
    for k in (1, 2):
        run(lambda k=k: traced("errors", "mmap %d fails" % k, [f], opts=["--answer", "9:%d:-12" % k], want=125,
                               want_err=E["no_map"]))
        run(lambda k=k: traced("errors", "the huge-page advice %d fails" % k, [f], opts=["--answer", "28:%d:-22" % k],
                               want=0, want_read=good))
    run(lambda: traced("errors", "the input cannot be given back", [f], opts=["--answer", "28:3:-22"], want=125,
                       want_err=E["no_give_back"]))

    def write_fails():
        # the answer's line is not written; the status is
        for e in (-32, -9, -28, 0, 3):
            p = subprocess.run([TRACE, "--answer", "1:1:%d" % e, "--", BIN, f], stdout=subprocess.PIPE,
                               stderr=subprocess.DEVNULL, timeout=LIMIT)
            d = fields_of(p.stdout.decode().strip().split("\n")[-1])
            record("errors", "write answers %d" % e, d["status"], d,
                   [] if d["status"] == "0" and d["violations"] == "0" else ["status %s" % d["status"]])
    run(write_fails)
    import resource
    for gib, want in ((8, 125), (30, 125), (50, 0)):
        lim = gib << 30
        run(lambda gib=gib, want=want, lim=lim: traced(
            "errors", "an address space of %d GiB" % gib, [f], want=want, want_err=E["no_map"] if want else None,
            preexec=lambda: resource.setrlimit(resource.RLIMIT_AS, (lim, lim))))


def g_sizes(run):
    good = pick({0}, 1)[0][1]
    first, rest = good.split(b"\n", 1)
    bad = pick({1}, 1)[0][1]
    G = 1 << 30

    def sized(name, size, args, want, tail=b"", err=None):
        # an accepted export of exactly `size` bytes: blanks after the first line's object, then `tail`
        p = new("sized.ndjson")
        with open(p, "xb") as f:
            f.write(first)
            left = size - len(first) - 1 - len(rest) - len(tail)
            block = b" " * (1 << 24)
            while left:
                left -= f.write(block[:min(left, len(block))])
            f.write(b"\n" + rest + tail)
        assert os.path.getsize(p) == size
        t = subprocess.run([TRACE, "--", BIN, p, *args], stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=LIMIT)
        d = fields_of(t.stdout.decode("latin-1").strip().split("\n")[-1])
        pr = []
        if int(d["status"]) not in want or d["violations"] != "0":
            pr.append("status %s, wanted %s; violations %s" % (d["status"], want, d["violations"]))
        if 125 not in want and int(d["read"]) != size:
            pr.append("read %s of %d bytes" % (d["read"], size))
        said = t.stderr.decode("latin-1").split("\n")[0]
        if err is not None and said != err:
            pr.append("said %r" % said)
        record("sizes", name, d["status"], d, pr)
        os.truncate(p, 0)
    one = ["--work-gib", "1"]
    # with one GiB the checker itself has no room (NO_CLAIM): what is tested is that the whole input is taken or none
    run(sized, "one byte less than the input's memory", G - 1, one, {3})
    run(sized, "as large as the input's memory", G, one, {125}, b"", E["too_large"])
    run(sized, "one byte more", G + 1, one, {125}, b"", E["too_large"])
    run(sized, "a full accepted part and then a rejected end", G + len(bad), one, {125}, bad, E["too_large"])
    run(sized, "more than one read can give (2 GiB less 4096), accepted", 2 * G + 12345, [], {0})
    run(sized, "the same with a broken end", 2 * G + 12345, [], {1, 2, 3}, b'{"thm":')
    run(sized, "2 GiB less 4096 exactly", 2 * G - 4096, [], {0})


def command_line(args):
    """The command line, as checker/start/README.md defines it: ('run', FILE, N) or the reason of the failure.
    Left to right: `--work-gib` takes the next argument as N, a decimal number of 1 to 65536; any other argument
    that begins with '-' is refused; one other argument, FILE, must be there and no second one."""
    name, n, i = None, 21, 0
    while i < len(args):
        a = args[i]
        if a == b"--work-gib":
            if i + 1 == len(args):
                return "unknown"
            v = args[i + 1]
            if not re.fullmatch(rb"[0-9]+", v) or not 1 <= int(v) <= 65536:
                return "bad_number"
            n = int(v)
            i += 2
        elif a[:1] == b"-" or name is not None:
            return "unknown"
        else:
            name = a
            i += 1
    return "no_file" if name is None else ("run", name, n)


def file_arg(args):
    """The base's definition of FILE in Lean (Doppio/Start/CommandLine.lean, fileArg)."""
    while args:
        if args[0][:1] != b"-":
            return args[0]
        args = args[2:] if args[0] == b"--work-gib" else args[1:]
    return None


def g_cmdline(run):
    rng = random.Random(A.seed * 7919)
    good, bad = new("g", pick({0}, 1)[0][1]).encode(), new("b", pick({1}, 1)[0][1]).encode()
    W = b"--work-gib"
    tokens = [W, b"1", b"16", b"21", b"0", b"65536", b"65537", b"030", b"", b"-", b"--", b"-x", good, bad, b"none",
              b"--work-gib=3", b"--work-gi", b"--work-gibb", b"--one-call"]
    lines = [t for n in range(0, 4) for t in itertools.product(tokens, repeat=n)]
    if len(lines) > 4200:
        lines = lines[:381] + rng.sample(lines[381:], 3800)
    near = [W[:k] + bytes([c]) + W[k + 1:] for k in range(len(W)) for c in (0x20, 0x2d, W[k] ^ 1, W[k] ^ 0x20, 0xff)]
    near += [W[:k] for k in range(1, len(W))] + [W + bytes([c]) for c in (0x20, 0x30, 0xff)]
    lines += [(x, b"16", good) for x in near] + [(good, x) for x in near]
    numbers = [b"%d" % k for k in (1, 2, 9, 10, 15, 16, 17, 99, 100, 1000, 32000, 40000, 60000, 63000, 65535, 65536,
                                   65537, 65539, 99999, 655360, 655369, 2 ** 32 + 16, 2 ** 64 + 16, 10 ** 40)]
    numbers += [b"0", b"00", b"016", b"0" * 5000 + b"16", b"+16", b"-16", b" 16", b"16 ", b"1 6", b"0x10", b"16G", b"1.5",
                b"/", b":", b"1/", b"1:", b"\xb1", b"\xff", b"1\x80"]
    lines += [(W, v, good) for v in numbers] + [(good, W, v) for v in numbers]
    for _ in range(1500):
        k = rng.randint(1, 8)
        lines.append(tuple(rng.choice(tokens + [W, b"16", good]) for _ in range(k)))
    for _ in range(400):       # names of arbitrary bytes
        name = bytes(rng.choice(range(1, 256)) for _ in range(rng.randint(1, 40)))
        lines.append((name,) if rng.random() < 0.5 else (W, b"16", name))
    lines += [(b"n" * k,) for k in (100, 4000, 4096, 100000)]
    lines += [(W, b"16") * k + (good,) for k in (2, 100, 20000)] + [(good,) + (W, b"16") * 3000 + (b"-",)]
    big = 1 << 47
    # the huge-page advice for the work region is answered without being done: the same run on small pages, which
    # is much faster on an input this small
    quick = ["--answer", "28:2:0"]

    def one(chunk):
        for args in chunk:
            want = command_line(args)
            case = " ".join(repr(a)[1:] if len(a) < 60 else "<%d bytes>" % len(a) for a in args[:8])
            args_ = list(args)
            if isinstance(want, str):
                traced("cmdline", case, args_, want=125, want_err=E[want], want_path=b"")
                continue
            _, name, n = want
            if file_arg(args) != name:
                record("cmdline", case, "-", {}, ["fileArg of the Lean text gives %r" % file_arg(args)])
            if name in (good, bad):
                if 2 * (n << 30) > big - (3 << 40):
                    # two regions of n GiB: whether they fit depends on the random places of what is mapped
                    traced("cmdline", case, args_, want={0, 3, 1, 125}, want_path=name, judge=False, opts=quick)
                elif 2 * (n << 30) >= big:
                    traced("cmdline", case, args_, want=125, want_err=E["no_map"], want_path=name)
                else:
                    data = open(name, "rb").read()
                    st = {0, 3} if name == good else {1, 3}
                    traced("cmdline", case, args_, want=st, want_read=data, expect_gib=n, want_path=name, judge=False,
                           opts=quick)
            else:
                # a name of random bytes can be a directory ("/"): Linux opens it and refuses to read it
                e = "no_read" if os.path.isdir(name) else "no_open"
                traced("cmdline", case, args_, want=125, want_err=E[e], want_path=name[:4199])
    for i in range(0, len(lines), 40):
        run(one, lines[i:i + 40])


def g_entry(run):
    good = new("g", pick({0}, 1)[0][1])
    quick = ["--answer", "28:2:0"]        # as in g_cmdline
    for k in range(0, 130):
        run(lambda k=k: traced("entry", "environment of %d bytes" % k, [good], env={"P": "x" * k}, want=0, opts=quick))
    for k in range(0, 40):
        run(lambda k=k: traced("entry", "a name of %d more bytes" % k, ["/" * k + good], env={}, want=0, opts=quick))
    run(lambda: traced("entry", "a large environment", [good], env={"V%d" % i: "y" * 1000 for i in range(1000)},
                       want=0))
    run(lambda: traced("entry", "an empty argument vector", [], opts=["--argc0"], want=125))
    run(lambda: traced("entry", "no argument", [], want=125, want_err=E["no_file"]))


def g_filter(run):
    """A launcher that makes a call answer 0 without doing it. The contract does not cover it: these rows show what
    happens then, and that a filter on fstat, which this start code does not call, changes nothing."""
    good, bad = new("g", pick({0}, 1)[0][1]), new("b", pick({1}, 1)[0][1])

    def under(name, nr, want, stdin=None, why=""):
        with open(stdin or "/dev/null", "rb") as f:
            st = subprocess.run([FILTER, str(nr), BIN, bad], stdin=f, stdout=subprocess.DEVNULL,
                                stderr=subprocess.DEVNULL, timeout=LIMIT).returncode
        record("filter", name, st, {}, [] if st == want else ["status %d, wanted %d %s" % (st, want, why)])
    run(under, "no effect: a filter on getpid, which is never called", 39, 1)
    run(under, "no effect: a filter on fstat (the review's case), which is not called any more", 5, 1)
    run(under, "OUTSIDE THE PREMISE: read answers 0, the process sees an empty input", 0, 0)
    run(under, "OUTSIDE THE PREMISE: openat answers 0, the process reads its standard input", 257, 0, good)


def main():
    t0 = time.time()
    if A.ref is None:
        print("start-tests: no --ref: the answers are not compared with another binary")
    print("start-tests: %s sha256 %s" % (BIN, hashlib.sha256(open(BIN, "rb").read()).hexdigest()))
    print("start-tests: Linux %s, %d jobs, seed %d, %d exports of %s" % (os.uname().release, A.jobs, A.seed,
                                                                         len(EXP), A.exports))
    with cf.ThreadPoolExecutor(A.jobs) as pool:
        if set(A.groups.split(",")) & {"kinds", "short"}:
            list(pool.map(regular, sorted(EXP.values(), key=len)[:240]))
        futures = []
        for g in A.groups.split(","):
            fs = []
            globals()["g_" + g](lambda fn, *a: fs.append(pool.submit(fn, *a)))
            futures += [(g, f) for f in fs]
        for g, f in futures:
            try:
                f.result()
            except Exception as e:                      # a test that broke is a failure, not a pass
                failures.append("%s: the test itself failed: %r" % (g, e))
    with open(OUT + "/results.tsv", "x") as f:
        f.write("group\tcase\tstatus\tbytes_read\treads\tviolations\tcalls\tresult\n")
        for r in sorted(rows):
            f.write("\t".join(x.replace("\t", " ").replace("\n", " ") for x in r) + "\n")
    for g in A.groups.split(","):
        rs = [r for r in rows if r[0] == g]
        by = {}
        for r in rs:
            by[r[2]] = by.get(r[2], 0) + 1
        nf = sum(1 for x in failures if x.startswith(g + ":"))
        print("start-tests: %-8s %5d runs, status %s: %s" % (
            g, len(rs), ", ".join("%s in %d" % (k, by[k]) for k in sorted(by)), "ok" if not nf else "%d FAILED" % nf))
    for x in failures[:60]:
        print("FAILED " + x[:400])
    n = len(rows)
    print("start-tests: %s, %d runs, %d failures, %.0f s" % ("PASS" if not failures else "FAILED", n, len(failures),
                                                           time.time() - t0))
    return 1 if failures else 0


sys.exit(main())
