/* main.c: the harness. It starts the process, hands the checker its memory, calls it and reports the answer.
 *
 * The harness is in the binary and under no theorem. It holds no logic of the checker. Linux on x86-64, no C
 * library: the binary is this file and the assembly, linked by link.ld.
 *
 *   leap FILE [--work-gib N] [--one-call]
 *
 * FILE is an export in the NDJSON format of lean4export. The exit status is the checker's answer:
 *   0 ACCEPT   1 REJECT   2 DECLINE   3 NO_CLAIM (the checker gave up: it claims nothing)
 * and 125 when the harness itself fails (usage, the file, memory). One line `verdict <n>` goes to stdout.
 *
 * What the checker is handed (System V calling convention; it reads the first, second, fifth and sixth argument):
 *   the input        FILE, mapped read-only and private; its bytes and its length
 *   the work region  N GiB (default 21) of fresh anonymous memory: zero, used by this one run, and apart from every
 *                    other mapping of the process, the instruction bytes of the assembly among them. It starts at
 *                    a multiple of 2 MiB, so that the checker's own layout of it is the same in every run.
 * The pin data (con-leche's pin files) are tables of the assembly; the caller hands none. The checker keeps its own
 * stack inside the work region; of the caller's stack it uses the return address alone.
 *
 * The calls. By default two, in turn: cl_parse, and when it answers 4 (PARSED), cl_fold with the same arguments
 * and the work region as cl_parse left it. Between the two the pages of the input are given back to the system
 * (cl_fold reads no byte of the input), which is what keeps the run's memory near the work region's.
 * With --one-call: one call of cl_check instead, the input in memory to the end.
 *
 * FILE must not change during the run: the mapping does not freeze the file against another writer. */

typedef unsigned long u64;
typedef long i64;
typedef unsigned char u8;

/* the entries of the assembly; the third and the fourth argument are not read (0 is passed) */
u64 cl_check(const u8 *in, u64 in_len, u64 unused3, u64 unused4, u8 *work, u64 work_len);
u64 cl_parse(const u8 *in, u64 in_len, u64 unused3, u64 unused4, u8 *work, u64 work_len);
u64 cl_fold(const u8 *in, u64 in_len, u64 unused3, u64 unused4, u8 *work, u64 work_len);

/* the process entry: the initial stack pointer (argc, argv) goes to hstart */
__asm__(".text\n.globl _start\n.type _start, @function\n_start:\n"
        "  xorl %ebp, %ebp\n  movq %rsp, %rdi\n  andq $-16, %rsp\n  callq hstart\n  hlt\n");

enum { SYS_write = 1, SYS_fstat = 5, SYS_mmap = 9, SYS_madvise = 28, SYS_exit_group = 231, SYS_openat = 257 };
enum { PROT_READ = 1, PROT_WRITE = 2, MAP_PRIVATE = 2, MAP_ANONYMOUS = 0x20, MAP_NORESERVE = 0x4000 };
enum { MADV_DONTNEED = 4, MADV_HUGEPAGE = 14, AT_FDCWD = -100 };
#define TWO_MIB (1ul << 21)

static i64 sys(i64 n, i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) {
  register i64 r10 __asm__("r10") = d;
  register i64 r8 __asm__("r8") = e;
  register i64 r9 __asm__("r9") = f;
  i64 ret;
  __asm__ volatile("syscall" : "=a"(ret) : "a"(n), "D"(a), "S"(b), "d"(c), "r"(r10), "r"(r8), "r"(r9)
                   : "rcx", "r11", "memory");
  return ret;
}

static void put(int fd, const char *s) {
  u64 n = 0;
  while (s[n]) n++;
  sys(SYS_write, fd, (i64)s, (i64)n, 0, 0, 0);
}

static __attribute__((noreturn)) void quit(int code) {
  for (;;) sys(SYS_exit_group, code, 0, 0, 0, 0, 0);
}

static __attribute__((noreturn)) void die(const char *why) {
  put(2, "leap: ");
  put(2, why);
  put(2, "\nusage: leap FILE [--work-gib N] [--one-call]\n");
  quit(125);
}

static int same(const char *a, const char *b) {
  while (*a && *a == *b) a++, b++;
  return *a == *b;
}

static void *map(u64 len, int prot, int flags, i64 fd) {
  i64 p = sys(SYS_mmap, 0, (i64)len, prot, flags, fd, 0);
  if (p < 0 && p > -4096) die("cannot map memory (the input, or a work region this large)");
  return (void *)p;
}

__attribute__((noreturn)) void hstart(u64 *sp) {
  int argc = (int)sp[0];
  char **argv = (char **)(sp + 1);
  const char *file = 0;
  u64 gib = 21;
  int one_call = 0;
  for (int i = 1; i < argc; i++) {
    const char *a = argv[i];
    if (same(a, "--one-call")) {
      one_call = 1;
    } else if (same(a, "--work-gib") && i + 1 < argc) {
      gib = 0;
      for (const char *d = argv[++i]; *d; d++) {
        if (*d < '0' || *d > '9' || gib > 65536) die("--work-gib takes a number of GiB, 1 to 65536");
        gib = gib * 10 + (u64)(*d - '0');
      }
      if (gib < 1 || gib > 65536) die("--work-gib takes a number of GiB, 1 to 65536");
    } else if (a[0] != '-' && !file) {
      file = a;
    } else {
      die("unknown argument");
    }
  }
  if (!file) die("no input file");

  /* the input: the file's bytes, read-only; an empty file is handed as zero bytes of an empty page */
  i64 fd = sys(SYS_openat, AT_FDCWD, (i64)file, 0 /* O_RDONLY */, 0, 0, 0);
  if (fd < 0) die("cannot open the input file");
  u64 st[18]; /* struct stat of x86-64 Linux, 144 bytes: the size is the seventh 64-bit word */
  if (sys(SYS_fstat, fd, (i64)st, 0, 0, 0, 0) < 0) die("cannot read the size of the input file");
  u64 in_len = st[6];
  const u8 *in = in_len ? map(in_len, PROT_READ, MAP_PRIVATE, fd) : map(4096, PROT_READ, MAP_PRIVATE | MAP_ANONYMOUS, -1);

  /* the work region: fresh anonymous memory is zero and overlaps no other mapping; 2 MiB more is mapped so that
   * the region can start at a multiple of 2 MiB (untouched pages cost nothing); huge pages are only advice */
  u64 work_len = gib << 30;
  u8 *mapped = map(work_len + TWO_MIB, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1);
  u8 *work = (u8 *)(((u64)mapped + TWO_MIB - 1) & ~(TWO_MIB - 1));
  sys(SYS_madvise, (i64)work, (i64)work_len, MADV_HUGEPAGE, 0, 0, 0);

  u64 answer;
  if (one_call) {
    answer = cl_check(in, in_len, 0, 0, work, work_len);
  } else {
    answer = cl_parse(in, in_len, 0, 0, work, work_len);
    if (answer == 0) die("cl_parse answered ACCEPT, which only cl_fold may answer");
    if (answer == 4) { /* PARSED */
      if (in_len && sys(SYS_madvise, (i64)in, (i64)((in_len + 4095) & ~4095ul), MADV_DONTNEED, 0, 0, 0) < 0)
        die("cannot give the input's pages back");
      answer = cl_fold(in, in_len, 0, 0, work, work_len);
    }
  }
  if (answer > 3) die("the checker returned a code that is none of its four answers");
  char line[] = "verdict 0\n";
  line[8] = (char)('0' + answer);
  put(1, line);
  quit((int)answer);
}
