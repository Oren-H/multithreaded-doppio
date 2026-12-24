// trace.c: runs the binary under ptrace and compares every system call with the contract that the theorem of the
// start code assumes (Doppio/Start/Os.lean), and with the call sequence of checker/start/_start.s.
//
// usage: trace [options] -- PROGRAM [ARGS...]
//   --capture FILE        write there the bytes that `read` gave, in order
//   --short SEED          make the reads short: each length is cut to a random one (1 .. 3 * 2^k bytes)
//   --piece N             make the reads short: at most N bytes each
//   --answer NR:K:VALUE   the K-th call (from 1) of number NR is not done and answered with VALUE
//   --at NR:K:WHEN:CMD    run the shell command CMD at the K-th call of number NR, WHEN = entry or exit
//   --argc0               start PROGRAM with an empty argument vector
//   -v                    print every call
// Output, one line: key=value fields (path in hexadecimal); `violations=0` when every call met the contract. Each violation is a line
// "VIOLATION ..." before it. Exit 0 when the program ended by exit, 3 when a signal ended it, 2 on an error.
// It traces and stops only the child it starts.
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ptrace.h>
#include <sys/types.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <unistd.h>

typedef unsigned long long u64;
typedef struct user_regs_struct regs;
enum { N_READ = 0, N_WRITE = 1, N_MMAP = 9, N_MADVISE = 28, N_EXIT = 231, N_OPENAT = 257 };
#define MIB2 (2ull << 20)
#define NEAR 4096

static pid_t pid;
static int memfd, violations, verbose;
static char seq[4096];

static void bad(const char *what, u64 a, u64 b) {
  printf("VIOLATION %s: %#llx, %#llx\n", what, a, b);
  violations++;
}
static void add(const char *s) {
  if (strlen(seq) + strlen(s) + 2 < sizeof seq) { if (*seq) strcat(seq, ","); strcat(seq, s); }
}
static long get(u64 a, void *p, size_t n) { return pread(memfd, p, n, (off_t)a); }

typedef struct { u64 lo, hi; char line[200]; } map;
static int maps(map *m, int max) {
  char p[64]; snprintf(p, sizeof p, "/proc/%d/maps", pid);
  FILE *f = fopen(p, "r"); int n = 0;
  if (!f) return 0;
  while (n < max && fgets(m[n].line, sizeof m[n].line, f))
    if (sscanf(m[n].line, "%llx-%llx", &m[n].lo, &m[n].hi) == 2) n++;
  fclose(f);
  return n;
}
static int wait_stop(void) {   // 1: a system-call stop, 0: the child is gone (status in *st)
  static int st;
  for (;;) {
    if (waitpid(pid, &st, 0) < 0) { perror("waitpid"); exit(2); }
    if (WIFEXITED(st) || WIFSIGNALED(st)) return -st - 1;
    if (WSTOPSIG(st) == (SIGTRAP | 0x80)) return 1;
    ptrace(PTRACE_SYSCALL, pid, 0, WSTOPSIG(st) == SIGTRAP ? 0 : WSTOPSIG(st));
  }
}
static int all_zero(const unsigned char *p, long n) { for (long i = 0; i < n; i++) if (p[i]) return 0; return 1; }

struct inj { long nr; int k; long long value; } answers[8];
struct hook { long nr; int k; int at_exit; const char *cmd; } hooks[8];
static int nans, nhook;

int main(int argc, char **argv) {
  const char *capture = 0; int argc0 = 0, k = 1; long seed = -1; u64 piece = 0;
  for (; k < argc && strcmp(argv[k], "--"); k++) {
    if (!strcmp(argv[k], "--capture")) capture = argv[++k];
    else if (!strcmp(argv[k], "--short")) seed = atol(argv[++k]);
    else if (!strcmp(argv[k], "--piece")) piece = (u64)atoll(argv[++k]);
    else if (!strcmp(argv[k], "--argc0")) argc0 = 1;
    else if (!strcmp(argv[k], "-v")) verbose = 1;
    else if (!strcmp(argv[k], "--answer") && nans < 8) {
      struct inj *a = &answers[nans++];
      if (sscanf(argv[++k], "%ld:%d:%lld", &a->nr, &a->k, &a->value) != 3) { fprintf(stderr, "bad --answer\n"); return 2; }
    } else if (!strcmp(argv[k], "--at") && nhook < 8) {
      struct hook *h = &hooks[nhook++]; char when[8]; int off = 0;
      if (sscanf(argv[++k], "%ld:%d:%5[a-z]:%n", &h->nr, &h->k, when, &off) != 3 || !off) { fprintf(stderr, "bad --at\n"); return 2; }
      h->at_exit = !strcmp(when, "exit"); h->cmd = argv[k] + off;
    } else { fprintf(stderr, "trace: unknown option %s\n", argv[k]); return 2; }
  }
  if (++k >= argc) { fprintf(stderr, "trace: no program\n"); return 2; }
  if (seed >= 0) srandom((unsigned)seed + 1);
  int cap = capture ? open(capture, O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0644) : -1;
  if (capture && cap < 0) { perror("capture"); return 2; }
  fflush(stdout);
  pid = fork();
  if (pid == 0) {
    ptrace(PTRACE_TRACEME, 0, 0, 0);
    char *none[] = { NULL };
    execv(argv[k], argc0 ? none : argv + k);
    _exit(127);
  }
  int st; waitpid(pid, &st, 0);
  if (!WIFSTOPPED(st)) { fprintf(stderr, "trace: the program did not start\n"); return 2; }
  ptrace(PTRACE_SETOPTIONS, pid, 0, PTRACE_O_TRACESYSGOOD | PTRACE_O_EXITKILL);
  char mp[64]; snprintf(mp, sizeof mp, "/proc/%d/mem", pid);
  memfd = open(mp, O_RDONLY | O_CLOEXEC);
  if (memfd < 0) { perror("mem"); return 2; }

  // the entry state
  regs r0; ptrace(PTRACE_GETREGS, pid, 0, &r0);
  if (r0.rsp % 16) bad("entry: rsp is not a multiple of 16", r0.rsp, 0);
  if (r0.eflags & 0x400) bad("entry: the direction flag is set", r0.eflags, 0);
  static map m[512]; int nm = maps(m, 512);
  u64 slo = 0, shi = 0;
  for (int i = 0; i < nm; i++) if (strstr(m[i].line, "[stack]")) { slo = m[i].lo; shi = m[i].hi; }
  if (slo && r0.rsp - 8 < slo) {   // rsp is the first byte of the stack's mapping (one start in 256 when the argument addresses take more
    // than 128 KB). Linux then maps the 8 bytes at the first access, if every limit of the program allows it. A read by the tracer is held
    // against the tracer's limits, so the program reads them itself: its first instruction is replaced by mov -8(%rsp),%rax; int3, and put back.
    long code = ptrace(PTRACE_PEEKTEXT, pid, r0.rip, 0); int t = 0;
    ptrace(PTRACE_POKETEXT, pid, r0.rip, (code & ~0xffffffffffffL) | 0xccf824448b48L);
    ptrace(PTRACE_CONT, pid, 0, 0); waitpid(pid, &t, 0);
    if (!WIFSTOPPED(t)) { fprintf(stderr, "trace: the program ended at the 8 bytes below rsp\n"); return 2; }
    if (WSTOPSIG(t) != SIGTRAP) bad("entry: the program cannot read the 8 bytes below rsp: signal", r0.rsp, WSTOPSIG(t));
    ptrace(PTRACE_POKETEXT, pid, r0.rip, code); ptrace(PTRACE_SETREGS, pid, 0, &r0);
    nm = maps(m, 512);
    for (int i = 0; i < nm; i++) if (strstr(m[i].line, "[stack]")) { slo = m[i].lo; shi = m[i].hi; }
  }
  if (!slo || r0.rsp - 8 < slo || r0.rsp >= shi) bad("entry: the 8 bytes below rsp are not in the stack's mapping", r0.rsp, slo);
  for (int i = 0; i < nm; i++)
    if (strstr(m[i].line, "[stack]") && !strstr(m[i].line, " rw")) bad("entry: the stack cannot be read and written", m[i].lo, m[i].hi);
  u64 below = r0.rsp - slo > 65536 ? 65536 : r0.rsp - slo;
  size_t sn = (size_t)(shi - (r0.rsp - below));
  unsigned char *s0 = malloc(sn), *s1 = malloc(sn);
  if (get(r0.rsp - below, s0, sn) != (long)sn) bad("entry: the stack is not readable", r0.rsp, sn);
  u64 ac = 0; get(r0.rsp, &ac, 8);

  u64 S = 0, in = 0, got = 0, work_raw = 0, work = 0, fd = ~0ull; int count[512] = {0}, status = -1;
  int n_mmap = 0, n_adv = 0, opened = 0, ended = 0, exiting = 0, nreads = 0;
  char path[4200] = "";
  static unsigned char b0[2 * NEAR], b1[2 * NEAR]; static unsigned char buf[1 << 20];
  for (;;) {
    ptrace(PTRACE_SYSCALL, pid, 0, 0);
    int w = wait_stop();
    if (w < 0) { st = -(w + 1); break; }
    regs e, x; ptrace(PTRACE_GETREGS, pid, 0, &e);
    long nr = (long)e.orig_rax; int nth = nr >= 0 && nr < 512 ? ++count[nr] : 0;
    if (verbose) printf("CALL %ld %#llx %#llx %#llx %#llx %#llx %#llx\n", nr, e.rdi, e.rsi, e.rdx, e.r10, e.r8, e.r9);
    // the arguments, against the sequence of _start.s
    long nb0 = 0, na0 = 0; static map before[512]; int nbefore = 0;
    if (exiting) bad("a call after exit", nr, 0);
    if (nr == N_OPENAT) {
      if (opened || e.rdi != (u64)-100 || (e.rdx & 0xffffffff)) bad("openat: arguments", e.rdi, e.rdx);
      long n = get(e.rsi, path, sizeof path - 1); if (n < 0) n = 0; path[n] = 0;
    } else if (nr == N_READ) {
      if (!opened || ended || n_mmap != 1) bad("read: not at its place", n_mmap, ended);
      if (e.rdi != fd || e.rsi != in + got || e.rdx != S - got || e.rdx == 0) bad("read: arguments", e.rsi - in, e.rdx);
      nb0 = got >= NEAR ? get(e.rsi - NEAR, b0, NEAR) : 0;
    } else if (nr == N_MMAP) {
      if (e.rdi || (e.rdx & 0xffffffff) != 3 || e.r10 != 0x4022 || e.r8 != (u64)-1 || e.r9) bad("mmap: arguments", e.r10, e.rdx);
      if (n_mmap == 0) { S = e.rsi; if (!S || S % (1ull << 30)) bad("mmap: the input's length", S, 0); }
      else if (n_mmap == 1) { if (e.rsi != S + MIB2 || !ended) bad("mmap: the work region's length or place", e.rsi, S); }
      else bad("mmap: a third call", e.rsi, 0);
      nbefore = maps(before, 512);
    } else if (nr == N_MADVISE) {
      n_adv++;
      if (n_adv == 1 ? !(e.rdi == in && e.rsi == S && e.rdx == 14 && !ended)
        : n_adv == 2 ? !(e.rdi == work && e.rsi == S && e.rdx == 14)
        : n_adv == 3 ? !(e.rdi == in && e.rsi == S && e.rdx == 4) : 1) bad("madvise: arguments", e.rdi, e.rdx);
      if (e.rdx == 4) { nb0 = get(work, b0, NEAR); na0 = get(work + S - NEAR, b0 + NEAR, NEAR); }
    } else if (nr == N_WRITE) {
      if (e.rdi != 1 && e.rdi != 2) bad("write: descriptor", e.rdi, 0);
    } else if (nr == N_EXIT) {
      status = (int)(e.rdi & 0xffffffff); exiting = 1;
      if (e.rdi > 125 || (e.rdi > 3 && e.rdi != 125)) bad("exit: status", e.rdi, 0);
      if (get(r0.rsp - below, s1, sn) != (long)sn) bad("exit: the stack is not readable", 0, 0);
      for (size_t i = 0; i < sn; i++)
        if (s0[i] != s1[i] && !(i >= below - 8 && i < below)) { bad("exit: a stack byte other than the 8 below rsp changed", i, below); break; }
    } else bad("a system call that the contract does not have", nr, 0);

    long long forced = 0; int force = 0;
    for (int i = 0; i < nans; i++) if (answers[i].nr == nr && answers[i].k == nth) { force = 1; forced = answers[i].value; }
    for (int i = 0; i < nhook; i++) if (hooks[i].nr == nr && hooks[i].k == nth && !hooks[i].at_exit && system(hooks[i].cmd)) bad("the hook's command failed", i, 0);
    if (force) { regs f = e; f.orig_rax = (u64)-1; ptrace(PTRACE_SETREGS, pid, 0, &f); }
    else if (nr == N_READ && (seed >= 0 || piece)) {
      u64 c = piece ? piece : 1 + (u64)random() % (3ull << (random() % 19));
      if (c < e.rdx) { regs f = e; f.rdx = c; ptrace(PTRACE_SETREGS, pid, 0, &f); }
    }
    ptrace(PTRACE_SYSCALL, pid, 0, 0);
    w = wait_stop();
    if (w < 0) { st = -(w + 1); if (nr != N_EXIT) bad("the process ended inside a call", nr, 0); break; }
    ptrace(PTRACE_GETREGS, pid, 0, &x);
    if (force) { x.rax = (u64)forced; ptrace(PTRACE_SETREGS, pid, 0, &x); }
    if (nr == N_READ && !force && (seed >= 0 || piece)) { x.rdx = e.rdx; ptrace(PTRACE_SETREGS, pid, 0, &x); }
    if (verbose) printf("  -> %#llx (%lld)%s\n", x.rax, (long long)x.rax, force ? " forced" : "");
    for (int i = 0; i < nhook; i++) if (hooks[i].nr == nr && hooks[i].k == nth && hooks[i].at_exit && system(hooks[i].cmd)) bad("the hook's command failed", i, 0);
    // what the call may change, against the contract
    if (x.rbx != e.rbx || x.rbp != e.rbp || x.rsp != e.rsp || x.rdi != e.rdi || x.rsi != e.rsi || x.rdx != e.rdx ||
        x.r8 != e.r8 || x.r9 != e.r9 || x.r10 != e.r10 || x.r12 != e.r12 || x.r13 != e.r13 || x.r14 != e.r14 ||
        x.r15 != e.r15 || x.rip != e.rip || (x.eflags & 0x400)) bad("a call changed a register other than rax, rcx, r11", nr, 0);
    long long a = (long long)x.rax; char t[64];
    if (nr == N_OPENAT) { add(a < 0 ? "openat!" : "openat"); if (a >= 0) { opened = 1; fd = (u64)a; } }
    else if (nr == N_MMAP) {
      n_mmap++; int ok = x.rax <= (u64)-4096; add(ok ? "mmap" : "mmap!");
      if (ok && !force) {
        u64 len = (e.rsi + 4095) / 4096 * 4096;
        if (x.rax % 4096 || x.rax + len > (1ull << 47)) bad("mmap: the address", x.rax, len);
        for (int i = 0; i < nbefore; i++) if (x.rax < before[i].hi && before[i].lo < x.rax + len) bad("mmap: the pages were mapped before", x.rax, before[i].lo);
        for (int i = 0; i < 3; i++) {
          u64 q = i == 0 ? x.rax : i == 1 ? x.rax + len - 4096 : x.rax + (u64)random() % (len / 4096) * 4096;
          if (get(q, buf, 4096) != 4096 || !all_zero(buf, 4096)) bad("mmap: a fresh page is not zero", q, 0);
        }
      }
      if (ok && n_mmap == 1) in = x.rax;
      if (ok && n_mmap == 2) { work_raw = x.rax; work = (x.rax + MIB2 - 1) / MIB2 * MIB2;
        if (in < work_raw + S + MIB2 && work_raw < in + S) bad("the input and the work region meet", in, work_raw); }
    } else if (nr == N_READ) {
      nreads++;
      if (nb0 > 0 && !force) { get(e.rsi - NEAR, b1, NEAR); if (memcmp(b0, b1, (size_t)nb0)) bad("read: bytes before the buffer changed", got, 0); }
      if (a > 0) {
        if ((u64)a > e.rdx) bad("read: more bytes than asked", x.rax, e.rdx);
        for (u64 o = 0; cap >= 0 && !force && o < (u64)a;) {
          size_t c = (u64)a - o < sizeof buf ? (size_t)((u64)a - o) : sizeof buf;
          if (get(e.rsi + o, buf, c) != (long)c || write(cap, buf, c) != (long)c) { bad("read: cannot capture", o, c); break; }
          o += c;
        }
        got += (u64)a;
        long n = got + 4096 <= S ? get(in + got, buf, 4096) : 0;
        if (n > 0 && !force && !all_zero(buf, n)) add("tail-changed");   // the contract allows it; say so
      } else if (a == 0) { ended = 1; snprintf(t, sizeof t, "read*%d", nreads); add(t); }
      else { snprintf(t, sizeof t, "read*%d!", nreads); add(t); }
    } else if (nr == N_MADVISE) {
      snprintf(t, sizeof t, "madvise%llu%s", e.rdx, a < 0 ? "!" : ""); add(t);
      if (e.rdx == 4 && !force) {
        if (nb0 > 0) { get(work, b1, NEAR); if (memcmp(b0, b1, NEAR)) bad("madvise 4: the work region changed", 0, 0); }
        if (na0 > 0) { get(work + S - NEAR, b1, NEAR); if (memcmp(b0 + NEAR, b1, NEAR)) bad("madvise 4: the work region's end changed", 0, 0); }
      }
    } else if (nr == N_WRITE) add(e.rdi == 1 ? "write1" : "write2");
  }
  add("exit");
  if (cap >= 0) close(cap);
  int sig = WIFSIGNALED(st) ? WTERMSIG(st) : 0;
  if (!sig && WEXITSTATUS(st) != status) bad("the status of the process is not the one it handed to exit", WEXITSTATUS(st), status);
  printf("status=%d signal=%d gib=%llu read=%llu reads=%d argc=%llu violations=%d seq=%s path=", sig ? -1 : status, sig,
         S >> 30, got, nreads, ac, violations, seq);
  for (size_t i = 0; path[i]; i++) printf("%02x", (unsigned char)path[i]);
  printf("\n");
  return sig ? 3 : 0;
}
