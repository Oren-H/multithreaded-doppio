#!/usr/bin/env python3
"""test.py FOLDER: test doppio-par against the verified checker/bin/doppio. About two minutes; exits with 1 if anything
is not as it should be. FOLDER: the Arena's tests that .github/workflows/checker-ci.yml downloads, unpacked.

Run `build.sh` and `build.sh --test` first. Most files here are too small for doppio-par to start children, so nearly
all runs are of bin/doppio-par-test, the same program without that limit (build.sh says what differs).

  answers   every *.ndjson file under FOLDER, with several numbers of jobs, and with standard descriptors closed
  wrong     two good files in which one declaration was made wrong, for EVERY definition and theorem in turn: so also
            the ones just before and after each cut point, in the first, the middle and the last range
  process   killed children, a killed parent, ignored SIGCHLD, other children, failing system calls; needs strace, and
            root for the limit on processes (it leaves out, and says so, what it cannot run)
"""
import collections
import glob
import itertools
import json
import os
import resource
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

PAR = os.path.dirname(os.path.abspath(__file__))
RELEASE = os.path.join(PAR, "..", "bin", "doppio")
NORMAL = os.path.join(PAR, "bin", "doppio-par")
TEST = os.path.join(PAR, "bin", "doppio-par-test")
problems = []


def expect(what, got, wanted):
    if got != wanted:
        problems.append(f"{what}: got {got}, not {wanted}")


def answer(program, file, options="", shell="", timeout=300, **how):
    """The exit status and the standard output of one run. `shell`: redirections, as bash writes them."""
    command = ["bash", "-c", f'exec "$0" "$1" {options} {shell}', program, file]
    try:
        r = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout, **how)
        return r.returncode, r.stdout.decode()
    except subprocess.TimeoutExpired:
        return "timeout", ""


def side_by_side(function, items):
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        return list(pool.map(function, items))


# --- answers

def one_file(file):
    wanted = answer(RELEASE, file)
    for options in ("--jobs 1", "--jobs 2", "--jobs 3", "--jobs 4", "--jobs 16"):
        expect(f"{file} {options}", answer(TEST, file, options), wanted)
    expect(f"{file} (normal build)", answer(NORMAL, file), wanted)
    for closed in ("<&-", ">&-", "<&- >&- 2>&-"):
        expect(f"{file} {closed}", answer(TEST, file, "", closed)[0], wanted[0])
    return wanted[0]


def test_answers(folder):
    files = sorted(glob.glob(os.path.join(folder, "**", "*.ndjson"), recursive=True))
    if not files:
        sys.exit("no *.ndjson files there")
    statuses = collections.Counter(side_by_side(one_file, files))
    print(f"answers: {len(files)} files, statuses of doppio {dict(statuses)}", flush=True)


# --- wrong

def spoilt(file, kinds, folder):
    """For every definition and theorem of the file, copies of the file in which it is wrong."""
    with open(file, "rb") as f:
        lines = f.read().split(b"\n")
    before = None
    for i, line in enumerate(lines):
        if not line.startswith((b'{"def":', b'{"thm":')):
            continue
        d = json.loads(line)
        (body,) = d.values()
        for kind in kinds:
            new = dict(body)
            if kind == "value":          # its proof is its own statement
                new["value"] = body["type"]
            elif kind == "type":         # its statement is its own proof
                new["type"] = body["value"]
            elif before is not None:     # it has the name of the one before
                new["name"], new["all"] = before, [before]
            path = os.path.join(folder, f"{os.path.basename(file)}.{i}.{kind}")
            changed = json.dumps({k: new for k in d}, separators=(",", ":")).encode()
            yield path, b"\n".join(lines[:i] + [changed] + lines[i + 1:])
        before = body["name"]


def one_spoilt(item):
    path, content = item
    with open(path, "wb") as f:
        f.write(content)
    wanted = answer(RELEASE, path)
    for jobs in (2, 3, 5, 16):
        expect(f"{path} --jobs {jobs}", answer(TEST, path, f"--jobs {jobs}"), wanted)
    os.unlink(path)
    return wanted[0]


def test_wrong(folder):
    for name, kinds in (("nat-shift-huge", ("value", "type", "name")), ("prop-struct-projections", ("value",))):
        (file,) = glob.glob(os.path.join(folder, "**", name + ".ndjson"), recursive=True)
        with tempfile.TemporaryDirectory() as tmp:
            statuses = collections.Counter(side_by_side(one_spoilt, spoilt(file, kinds, tmp)))
        print(f"wrong: {name}, statuses of doppio {dict(statuses)}", flush=True)
        if statuses[1] < 100:
            problems.append(f"wrong: too few changed copies of {name} are rejected for a test")


# --- process

def children(pid):
    try:
        with open(f"/proc/{pid}/task/{pid}/children") as f:
            return [int(p) for p in f.read().split()]
    except OSError:
        return []


def runs(pid):
    """Is there a process with this number that is not just waiting to be collected?"""
    try:
        with open(f"/proc/{pid}/stat") as f:
            return f.read().rsplit(")", 1)[1].split()[0] not in "ZX"
    except OSError:
        return False


def none_left(what, pids):
    end = time.time() + 5
    while any(map(runs, pids)) and time.time() < end:
        time.sleep(0.01)
    expect(f"{what}: children left", [p for p in pids if runs(p)], [])


def started(file, jobs=4):
    """A run whose children have all been started and then stopped with SIGSTOP, so that none of them can end too
    early. It is tried again when one was faster."""
    for _ in range(200):
        p = subprocess.Popen([TEST, file, "--jobs", str(jobs)], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        while len(children(p.pid)) < jobs and p.poll() is None:
            pass
        pids = children(p.pid)
        time.sleep(0.005)  # for their call of prctl
        try:
            for pid in pids:
                os.kill(pid, signal.SIGSTOP)
            if len(pids) == jobs and all(map(runs, pids)):
                return p, pids
        except ProcessLookupError:
            pass
        p.kill()
        p.communicate()
    sys.exit(f"test.py: could not stop all children of a run on {file}")


def end_of(what, p, pids):
    """The exit status, the output and the errors of a run that has to end by itself now."""
    try:
        out, err = p.communicate(timeout=20)
    except subprocess.TimeoutExpired:
        for pid in [p.pid, *pids]:
            if runs(pid):
                os.kill(pid, signal.SIGKILL)
        p.communicate()
        return "it did not end", b"", b""
    none_left(what, pids)
    return p.returncode, out, err


def test_process(folder):
    (file,) = glob.glob(os.path.join(folder, "**", "grind-ring-5.ndjson"), recursive=True)  # long ranges
    (short,) = glob.glob(os.path.join(folder, "**", "nat-shift-huge.ndjson"), recursive=True)
    left_out = []

    for victim in range(4):
        for how in (signal.SIGKILL, signal.SIGSEGV, signal.SIGTERM):
            p, pids = started(file)
            os.kill(pids[victim], how)
            for pid in pids:
                os.kill(pid, signal.SIGCONT)
            what = f"process: child {victim} gets {how.name}"
            status, out, err = end_of(what, p, pids)
            expect(what, (status, out, b"a child process ended without an answer" in err), (125, b"", True))

    for how in (signal.SIGKILL, signal.SIGTERM, signal.SIGINT):
        p, pids = started(file)
        p.send_signal(how)
        what = f"process: the parent gets {how.name}"
        expect(what, end_of(what, p, pids)[0], -how)

    # An early no: a declaration in range 0 is wrong, and that child says so while the others are held.
    with tempfile.TemporaryDirectory() as tmp:
        path, content = list(itertools.islice(spoilt(file, ("value",), tmp), 200))[-1]
        with open(path, "wb") as f:
            f.write(content)
        expect("process: early no, doppio", answer(RELEASE, path)[0], 1)
        p, pids = started(path)
        os.kill(pids[-1], signal.SIGCONT)  # range 0 is started last
        expect("process: early no", end_of("process: early no", p, pids)[0], 1)
        # and at full speed, with a wrong first declaration: then the parent may end before a child came to its prctl
        path, content = next(spoilt(file, ("value",), tmp))
        with open(path, "wb") as f:
            f.write(content)
        stray = 0
        for _ in range(100):
            p = subprocess.Popen([TEST, path, "--jobs", "16"], stdout=subprocess.DEVNULL, start_new_session=True)
            expect("process: early no", p.wait(), 1)
            time.sleep(0.02)
            stray += subprocess.run(["pgrep", "-s", str(p.pid), "-r", "R,S,D,T"],
                                    stdout=subprocess.DEVNULL).returncode == 0
        print(f"process: {stray} of 100 runs with an early no left a child running")

    # SIGCHLD ignored by whoever starts the program: Linux keeps this through execve
    expect("process: SIGCHLD ignored",
           answer(TEST, file, preexec_fn=lambda: signal.signal(signal.SIGCHLD, signal.SIG_IGN)), (0, "verdict 0\n"))
    # children that the process had before execve: one that has ended with 1, one that has ended with 0, one that runs
    r = subprocess.run(["bash", "-c", '(exit 1) & (exit 0) & sleep 60 >/dev/null 2>&1 & echo $! >&2; sleep 0.1; exec "$0" "$1"', TEST,
                        file], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    expect("process: other children", (r.returncode, r.stdout), (0, b"verdict 0\n"))
    os.kill(int(r.stderr.split()[0]), signal.SIGKILL)
    # a pipe
    r = subprocess.run(["bash", "-c", 'cat "$1" | "$0" /dev/stdin', TEST, file], stdout=subprocess.PIPE)
    expect("process: from a pipe", (r.returncode, r.stdout), (0, b"verdict 0\n"))
    # too little address space: the program cannot get its memory
    expect("process: too little address space",
           answer(TEST, short, preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_AS, (2 ** 35, 2 ** 35))), (125, ""))

    # A limit on the number of processes, for a user of its own: the program itself is one, so with the limit n
    # Linux refuses all but n - 1 children. It does not hold root to the limit.
    if os.getuid() == 0:
        with tempfile.TemporaryDirectory() as tmp:
            os.chmod(tmp, 0o755)
            program, copy = shutil.copy(TEST, tmp), shutil.copy(short, tmp)
            os.chmod(copy, 0o644)
            for limit in (5, 4, 3, 2, 1):  # 5 first: children that are still ending count, too
                def other_user():
                    os.setgid(54321)
                    os.setuid(54321)
                    resource.setrlimit(resource.RLIMIT_NPROC, (limit, limit))
                r = subprocess.run([program, copy, "--jobs", "4"], stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                   preexec_fn=other_user)
                expect(f"process: at most {limit} processes",
                       (r.returncode, r.stdout, b"cannot start a child" in r.stderr),
                       (0, b"verdict 0\n", False) if limit == 5 else (125, b"", True))
    else:
        left_out.append("the limit on processes (needs root)")

    # Single system calls that fail or answer something else. strace gives the answer in the place of Linux.
    if shutil.which("strace"):
        cases = [(f"clone:error={e}:when={i}", 125) for e in ("EAGAIN", "ENOMEM") for i in range(1, 5)]
        cases += [(f"wait4:error={e}:when={i}", 125) for e in ("ECHILD", "EINTR") for i in range(1, 5)]
        cases += [(f"wait4:retval={v}:when={i}", 125) for v in (0, 1) for i in range(1, 5)]
        cases += [("prctl:error=EINVAL", 0), ("clone:error=EAGAIN", 125)]
        for case, wanted in cases:
            r = subprocess.run(["strace", "-f", "-o", "/dev/null", "-e", "trace=clone,wait4,prctl", "-e",
                                "inject=" + case, TEST, short, "--jobs", "4"], stdout=subprocess.PIPE,
                               stderr=subprocess.PIPE)
            expect("process: " + case, (r.returncode, r.stdout), (wanted, b"" if wanted else b"verdict 0\n"))
    else:
        left_out.append("failing system calls (needs strace)")
    print("process: done" + "".join(", LEFT OUT: " + s for s in left_out))


def test_command_line(folder):
    (file,) = glob.glob(os.path.join(folder, "**", "nat-shift-huge.ndjson"), recursive=True)
    for options, wanted in (("--jobs 16", 0), ("--work-gib 16 --jobs 2", 0), ("--jobs 2 --work-gib 16", 0),
                            ("--jobs 0", 125), ("--jobs 17", 125), ("--jobs", 125), ("--jobs x", 125),
                            ("--jobs ''", 125), ("--jobs -1", 125), ("--jobs 18446744073709551617", 125),
                            ("--job 2", 125), ("--jobs2", 125), ("--work-gib 0", 125), ("--work-gib 65537", 125),
                            ("--work-gib", 125), ("--range 0 1", 125), ("second-file", 125), ("-", 125)):
        expect(f"command line {options}", answer(TEST, file, options), (wanted, "" if wanted else "verdict 0\n"))
    expect("command line, no file", subprocess.run([TEST], stderr=subprocess.DEVNULL).returncode, 125)
    expect("command line, no such file", answer(TEST, "/nowhere")[0], 125)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: test.py FOLDER")
    for program in (NORMAL, TEST):
        if not os.path.exists(program):
            sys.exit(f"there is no {program}: run build.sh and build.sh --test first")
    test_command_line(sys.argv[1])
    test_process(sys.argv[1])
    test_answers(sys.argv[1])
    test_wrong(sys.argv[1])
    print(*problems, f"{len(problems)} problems", sep="\n")
    sys.exit(bool(problems))
