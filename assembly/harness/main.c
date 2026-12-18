/* main.c: the harness of every written binary (x86-64 Linux, no libc): reads the input, maps the buffers and the
 * work region, calls the entry once, reports the answer.
 *
 * The entry it calls is
 *     cl_check(rdi in, rsi in_len, rdx pins, rcx pins_len, r8 work, r9 work_len) -> rax answer (rdx detail)
 * with the answers 0 ACCEPT, 1 REJECT, 2 DECLINE, 3 NO_CLAIM. The call goes through the trampoline hcall
 * (start.S), which puts marks into the callee-saved registers and records them after the return, so that a
 * changed register shows. The work region is a fresh anonymous mapping, all zero. The exit status carries
 * the answer (see "Exit status" below).
 *
 * OUTSIDE THE THEOREMS; HOLDS NO LOGIC OF ANY OPERATION OF THE CHECKER. Everything here is plumbing: map, call,
 * compare registers, print, exit.
 *
 * Usage
 *   <binary> FILE                         = <binary> check FILE (the arena's call form: run: ./<binary> "$IN")
 *   <binary> check FILE [options]         one call of cl_check on FILE
 *   <binary> time FILE [--reps R] [opts]  R calls, each on a fresh zero work region; prints "call k verdict V ns T"
 *                                         and "min_ns T" (the mapping and the input reading are not timed)
 *   <binary> info                         prints the address of the entry (cl_check); exit 8
 *   <binary> rig ...                      a function test rig (rig_main), if one is linked in
 * Options
 *   --pins F|none   the pin buffer is file F, mapped read-only; none = an empty buffer (pins_len 0, a readable
 *                   page); default: the embedded buffer of pins.S (con-leche's own four pin dumps, each after its
 *                   64-bit length), in the harness's read-only data
 *   --work-gib N    the work region is N GiB (default 4096), anonymous, zero, MAP_NORESERVE: only touched pages
 *                   cost memory
 *   --stack-mib N   the call stack is N MiB (default 1024), anonymous, with an unmapped guard page below it
 *   --steps one|two F2: one = one call of cl_check (default, every mode below); two = the two-step call (needs
 *                   --in mmap; no timer, no SIGPROF handler): cl_parse, ONE madvise(MADV_DONTNEED) on the input,
 *                   cl_fold on the same region (see two_steps). TEST AID --steps-neg K: the guards of cl_fold; TEST AID --steps-hwm: each step's own peak.
 *   --thp off|work|all
 *                   transparent huge pages (madvise MADV_HUGEPAGE; the host's THP mode is 'madvise'): off;
 *                   work = on the work region; all = work region, call stack and (with --in read) the input.
 *                   Changes no byte the call sees, only how the kernel backs the pages (default: all)
 *   --in mmap|populate|read
 *                   how the input gets into memory: mmap = the file mapped read-only; populate = the
 *                   same with MAP_POPULATE (all pages faulted in by one system call); read = read(2) into an
 *                   anonymous mapping, then made read-only (default). The call sees the same in_len bytes, zero to the end
 *                   of the last page, and an inaccessible guard page after it (with --in read --thp all, the
 *                   rest of the last 2 MiB is unmapped instead). The work region and the empty buffer have a
 *                   guard page after them too (the work region also one before it), the stack one below it: a test aid, so that a defect that reads
 *                   or writes past a buffer faults instead of reaching a neighbour mapping
 *   --timeout-s S   SIGALRM after S seconds ends the process (exit 5)
 *   --idmaps give|trace|off  (default give) the parse's id maps given back once the tiers are fixed (small
 *                   map only); trace = the test aid; --idmaps-report prints what was done (the id-map block below)
 *   --guard-at OFF  TEST AID (up to 8): the page below W' + OFF is made inaccessible, W' = the work base rounded
 *                   up to 2 MiB (layout table R0.tsv, row S_WBASE); OFF = the table's W_STACK_LO puts it directly below the stack area.
 *                   Such a run is outside the statement's call condition (the work region is not all writable)
 * Output: one line on stdout, "verdict V detail D kept K status returned" (or "status fault|timeout ...").
 * Exit status:
 *   0 ACCEPT: the call returned, rax = 0, and the kept registers, rsp, the direction flag, MXCSR and the x87
 *     control word are as before the call. THE ONLY EXIT 0.
 *   1, 2, 3: rax (REJECT, DECLINE, NO_CLAIM), with the same register checks
 *   4 rax is not one of 0..3        5 a fault (SIGSEGV, SIGBUS, SIGILL, SIGFPE, SIGTRAP) or the timeout
 *   6 a kept register changed       125 a failure of the harness itself (usage, a file, memory); message on
 *                                     stderr, no verdict line
 *   7 the processor lacks a feature the harness asks for (cpu_ok below): cl_check is NOT called;
 *     the line is "verdict none status cpu-missing <names>"
 *   8 the info mode (prints the entry's address; not a verdict)
 *   9 a handed region (input, pins, work region, call stack with the return cell) meets the written code's text or
 *     read-only span (regions_apart below): cl_check is NOT called; the line is
 *     "verdict none status region-overlaps-text <region> <span>"
 * Processor features: before any call the harness reads cpuid leaf 1 ECX bits 23 POPCNT, 26 XSAVE, 27 OSXSAVE,
 * 28 AVX; leaf 7 subleaf 0 EBX bits 3 BMI1, 5 AVX2, 8 BMI2, 19 ADX; and (only when OSXSAVE is set, else xgetbv
 * faults) XCR0 bits 1 SSE and 2 AVX state. If one is missing it exits 7 without a call.
 * Built with -DH_CPU_PRETEND_MISSING=<mask> (bit k = row k of cpu_req) it treats those bits as missing:
 * the test of the refusal path. Outside the theorems.
 */
#include "hsys.h"

/* the trampoline's context: the offsets are written in start.S */
struct hctx {
  u64 fn;          /*   0 */
  u64 arg[6];      /*   8 rdi rsi rdx rcx r8 r9 */
  u64 sp_in;       /*  56 */
  u64 kin[6];      /*  64 rbx rbp r12 r13 r14 r15 */
  u64 rax_out;     /* 112 */
  u64 rdx_out;     /* 120 */
  u64 kout[6];     /* 128 */
  u64 sp_out;      /* 176 */
  u64 rflags_out;  /* 184 */
  u32 mxcsr_out;   /* 192 */
  u16 fpucw_out;   /* 196 */
  u16 pad0;
  u32 mxcsr_in;    /* 200 */
  u16 fpucw_in;    /* 204 */
  u16 pad1;
};
_Static_assert(__builtin_offsetof(struct hctx, kin) == 64, "hctx layout");
_Static_assert(__builtin_offsetof(struct hctx, sp_out) == 176, "hctx layout");
_Static_assert(__builtin_offsetof(struct hctx, mxcsr_in) == 200, "hctx layout");

void hcall(struct hctx *c);
void h_restorer(void);
extern char cl_check[] __attribute__((weak));
extern char cl_parse[] __attribute__((weak)); /* F2: the two-step entry (cl_check.s), --steps two */
extern char cl_fold[] __attribute__((weak));
int rig_main(int argc, char **argv) __attribute__((weak));

static const char *const kept_name[6] = {"rbx", "rbp", "r12", "r13", "r14", "r15"};

/* ---- signals: a fault or the timeout ends the process with exit 5 and a status line ---- */

struct h_sigaction { void *handler; u64 flags; void *restorer; u64 mask; };
#define SA_SIGINFO 4
#define SA_ONSTACK 0x08000000
#define SA_RESTORER 0x04000000
#define SA_NODEFER 0x40000000

static int idm_fault(u64 addr, void *uctx); /* --idmaps trace: 1 = a first touch of the protected room, handled */

static void on_fault(int sig, void *info, void *uctx) {
  u64 addr = *(u64 *)((u8 *)info + 16);          /* siginfo_t.si_addr */
  if (sig == 11 && idm_fault(addr, uctx)) return;
  u64 pc = *(u64 *)((u8 *)uctx + 40 + 16 * 8);   /* ucontext_t.uc_mcontext.gregs[REG_RIP] */
  h_puts(1, sig == 14 ? "verdict none status timeout" : "verdict none status fault signal ");
  if (sig != 14) {
    h_putu(1, (u64)sig);
    h_puts(1, " pc ");
    h_puthex(1, pc);
    h_puts(1, " addr ");
    h_puthex(1, addr);
  }
  h_puts(1, "\n");
  h_exit(5);
}

static u8 altstack[65536] __attribute__((aligned(16)));

static void arm_signals(void) {
  struct { void *sp; i32 flags; i32 pad; u64 size; } ss = {altstack, 0, 0, sizeof altstack};
  if (hsys3(SYS_sigaltstack, &ss, 0, 0) < 0) h_die("sigaltstack failed");
  static const int sigs[] = {4 /* SIGILL */, 5 /* SIGTRAP */, 7 /* SIGBUS */, 8 /* SIGFPE */, 11 /* SIGSEGV */,
                             14 /* SIGALRM */};
  for (u64 k = 0; k < sizeof sigs / sizeof sigs[0]; k++) {
    struct h_sigaction sa = {(void *)on_fault, SA_SIGINFO | SA_ONSTACK | SA_RESTORER | SA_NODEFER,
                             (void *)h_restorer, 0};
    if (hsys6(SYS_rt_sigaction, sigs[k], (i64)&sa, 0, 8, 0, 0) < 0) h_die("rt_sigaction failed");
  }
}

static void set_timeout(u64 s) {
  struct { i64 isec, iusec, vsec, vusec; } it = {0, 0, (i64)s, 0};
  if (hsys3(SYS_setitimer, 0 /* ITIMER_REAL */, &it, 0) < 0) h_die("setitimer failed");
}

/* ---- input release (--release): the mapped input's pages are given back once read ----
 * With --in mmap (or populate) the input is a private read-only FILE mapping. Its pages count in the resident set
 * (GNU time's maximum resident set, the figure the arena publishes) although the text reads each byte of the input
 * only while fr_main's fr_parse(S_IN, S_IN_LEN) runs (S_IN, state word 1408, is read by fr_main alone; every string
 * is COPIED into the store by st_intern_str). MADV_DONTNEED on such a mapping removes the pages from the process's
 * page tables only: a later read faults the SAME bytes in again from the file (the page cache), so no byte the call
 * reads can change; it is the kernel's demand paging, invisible to the call. (With --in read the input is anonymous
 * memory, where MADV_DONTNEED would give ZERO pages: the release is refused there.)
 * When: a profiling timer (ITIMER_PROF, process CPU time, every --release-ms ms, default 10) interrupts the call;
 * its handler runs on the harness's alternate signal stack (nothing is written on the call's stack or work region;
 * the kernel saves and restores every register, the flags, MXCSR and the x87 state around it) and READS one word of
 * the state block, S_ORDER_N (R0.tsv row, W' + 1200; zero in the fresh work region, written once by pr_prepare, which
 * fr_main calls right after fr_parse of the input returns). Modes (--release):
 *   behind (default with mmap/populate): every tick gives back the whole input range (the pages behind the parser;
 *           the page under the parser comes back by itself as a minor fault); at the first tick that sees
 *           S_ORDER_N != 0 the last give-back is made and the timer is stopped.
 *   end:    only that last give-back.
 *   off:    no timer.
 *   protect (TEST AID, outside the arena's call form): at the first tick that sees S_ORDER_N != 0 the input is made
 *           PROT_NONE, so that a read of the input after the parse faults (exit 5) instead of passing unseen.
 * The word's offset is a layout constant: a variant that moves S_ORDER_N builds with -DH_PARSE_DONE_OFF=<its value>.
 * If the word were wrong the answers would still not change (any give-back is safe); only the memory would.
 * --release-report prints the ticks and the give-backs on stderr. */
#ifndef H_PARSE_DONE_OFF
#define H_PARSE_DONE_OFF 1200
#endif
#define MADV_DONTNEED 4
#define SIGPROF_NO 27
#define SA_RESTART 0x10000000
enum { REL_OFF, REL_BEHIND, REL_END, REL_PROTECT };
static struct {
  u8 *in;
  u64 span;
  const volatile u64 *done_word;
  int mode, armed;
  u64 ticks, drops, done_tick;
} rel;

static void rel_timer(u64 us) {
  struct { i64 isec, iusec, vsec, vusec; } it = {(i64)(us / 1000000), (i64)(us % 1000000), (i64)(us / 1000000),
                                                 (i64)(us % 1000000)};
  hsys3(SYS_setitimer, 2 /* ITIMER_PROF */, &it, 0);
}

static int idm_armed(void);
static void idm_tick(void);

static void on_prof(int sig, void *info, void *uctx) {
  (void)sig;
  (void)info;
  (void)uctx;
  if (rel.armed) {
    rel.ticks++;
    int done = *rel.done_word != 0;
    if (done || rel.mode == REL_BEHIND) {
      h_madvise(rel.in, rel.span, MADV_DONTNEED);
      rel.drops++;
    }
    if (done) {
      if (rel.mode == REL_PROTECT) h_mprotect(rel.in, rel.span, PROT_NONE);
      rel.done_tick = rel.ticks;
      rel.armed = 0;
    }
  }
  if (idm_armed()) idm_tick();
  if (!rel.armed && !idm_armed()) rel_timer(0);
}

static void rel_arm_signal(void) {
  struct h_sigaction sa = {(void *)on_prof, SA_SIGINFO | SA_ONSTACK | SA_RESTORER | SA_RESTART, (void *)h_restorer, 0};
  if (hsys6(SYS_rt_sigaction, SIGPROF_NO, (i64)&sa, 0, 8, 0, 0) < 0) h_die("rt_sigaction (SIGPROF) failed");
}

/* before a call: the input range and W' + H_PARSE_DONE_OFF of this call's work region; the timer starts */
static void rel_start(const u8 *in, u64 in_len, const u8 *work, u64 us) {
  if (rel.mode == REL_OFF || in_len == 0) return;
  u64 wb = ((u64)work + (1ul << 21) - 1) & ~((1ul << 21) - 1);
  rel.in = (u8 *)in;
  rel.span = (in_len + 4095) & ~4095ul;
  rel.done_word = (const volatile u64 *)(wb + H_PARSE_DONE_OFF);
  rel.armed = 1;
  rel_timer(us);
}

static void rel_stop(int report) {
  if (rel.armed) {
    rel.armed = 0;
    rel_timer(0);
  }
  if (report && rel.mode != REL_OFF) {
    h_puts(2, "harness: release ticks ");
    h_putu(2, rel.ticks);
    h_puts(2, " give-backs ");
    h_putu(2, rel.drops);
    h_puts(2, " parse-end seen at tick ");
    h_putu(2, rel.done_tick);
    h_puts(2, "\n");
  }
}

/* ---- id-map release (--idmaps): the parse's id maps given back once the tiers are fixed ----
 * In the SMALL map (S_SMALL = 1, entry_layout__small) the parse-time maps NMAP, LMAP, EMAP (4 * C_IDMAP_SM bytes
 * each) and HOISTIX (S_HOISTIX_BYTES) lie at the top end of the arena: the room [S_NMAP_BASE, S_HOISTIX_BASE +
 * S_HOISTIX_BYTES) = [B + 8 (A - R/8), B + 8 A), B = S_ARENA_B, A = S_ARENA_END. The words that name them are read
 * by entry_layout, fr_reset_ids and the pa_* parsers (NMAP, LMAP, EMAP, S_IDMAP_CAP) and by pr_hoist (HOISTIX)
 * only, all inside fr_main. cap_tiers (cl_check, right after fr_main) moves the arena limit to A: from then on the
 * room is arena space ABOVE the arena top, which the text only writes (a maker writes a node at the top) before it
 * reads. The maps are ANONYMOUS memory: MADV_DONTNEED makes their pages read as zero afterwards, which no reader
 * sees, since there is none (the trace mode below tests it).
 * When: the profiling timer of the input release (ITIMER_PROF, --release-ms) also runs this; a tick READS S_SMALL (2184), S_ARENA_END
 * (2192) and S_ARENA_LIMIT (80) of the state block; the first tick that sees S_SMALL != 0, A != 0 and LIMIT = A
 * (only cap_tiers writes LIMIT := A; entry_layout__small leaves LIMIT = A - R/8) acts once and stops. On the FULL
 * map (S_SMALL = 0 once S_ORDER_N (1200) != 0) it stops without acting.
 * Range: [max(page_up(S_NMAP_BASE), page_up(B + s * S_ARENA_TOP + H_IDM_GUARD)), page_down(hi)), s = the bytes
 * of one arena handle (8 in the base's 8-byte words, 4 in the 12-byte node's 4-byte units; read as (hi - B) / A,
 * which must be exactly 8 or 4, or fixed by -DH_ARENA_SCALE): the pages of the room above the arena top at that
 * tick plus a guard (a maker may be writing a node just above the top). If hi != B + s * A or the room starts
 * below the top (a layout that is not the one read here), nothing is done and the report says "layout-mismatch".
 * Modes (--idmaps): give (the form): madvise DONTNEED on the range; trace (TEST AID): mprotect PROT_NONE on the
 * range; every first touch of a page faults into on_fault, which classifies it (a WRITE at the arena's frontier,
 * [B + s * top - 64, + H_IDM_GUARD); any other write; any READ), logs the first H_IDM_LOG non-frontier ones
 * (pc, address, error code, frontier), makes that 4 KiB page read-write again and returns, so the call goes on
 * with the same bytes; off: nothing. A READ first touch means the text read the room's old contents: the maps
 * would have to stay. --idmaps-report prints the range and the counts on stderr. */
#ifndef H_ARENA_SCALE
#define H_ARENA_SCALE 0 /* bytes per arena handle; 0 = read from the layout: (hi - B) / A, which must be 8 or 4 */
#endif
#ifndef H_IDM_GUARD
#define H_IDM_GUARD (128ul << 20)
#endif
#ifndef H_IDM_LOG
#define H_IDM_LOG 32
#endif
#define H_S_ARENA_TOP 72
#define H_S_ARENA_LIMIT 80
#define H_S_NMAP_BASE 1024
#define H_S_HOISTIX_BASE 1608
#define H_S_ARENA_B 2144
#define H_S_HOISTIX_BYTES 2160
#define H_S_SMALL 2184
#define H_S_ARENA_END 2192
enum { IDM_OFF, IDM_GIVE, IDM_TRACE };
enum { IDM_R_NONE, IDM_R_DONE, IDM_R_FULLMAP, IDM_R_EMPTY, IDM_R_MISMATCH, IDM_R_SYSFAIL };
static struct {
  int mode, armed, result;
  const volatile u64 *st;
  u64 ticks, done_tick, room_lo, room_hi, top, lo, hi, scale;
  volatile u64 plo, phi;                /* the protected range (trace), 0 when none */
  u64 frontier, other_w, reads, max_front_addr;
  u64 nlog, log_pc[H_IDM_LOG], log_addr[H_IDM_LOG], log_err[H_IDM_LOG], log_front[H_IDM_LOG];
} idm;

static int idm_armed(void) { return idm.armed; }

static void idm_tick(void) {
  const volatile u64 *S = idm.st;
  idm.ticks++;
  u64 small = S[H_S_SMALL / 8], a = S[H_S_ARENA_END / 8], lim = S[H_S_ARENA_LIMIT / 8];
  if (!small) {
    if (S[H_PARSE_DONE_OFF / 8]) {
      idm.result = IDM_R_FULLMAP;
      idm.done_tick = idm.ticks;
      idm.armed = 0;
    }
    return;
  }
  if (!a || lim != a) return;
  idm.done_tick = idm.ticks;
  idm.armed = 0;
  u64 b = S[H_S_ARENA_B / 8], top = S[H_S_ARENA_TOP / 8];
  u64 lo = S[H_S_NMAP_BASE / 8], hi = S[H_S_HOISTIX_BASE / 8] + S[H_S_HOISTIX_BYTES / 8];
  idm.room_lo = lo;
  idm.room_hi = hi;
  idm.top = top;
  u64 sc = H_ARENA_SCALE ? H_ARENA_SCALE : hi - b == 8 * a ? 8 : hi - b == 4 * a ? 4 : 0;
  idm.scale = sc;
  if (!sc || hi != b + sc * a || lo >= hi || lo < b + sc * top) {
    idm.result = IDM_R_MISMATCH;
    return;
  }
  u64 f = b + sc * top + H_IDM_GUARD;
  u64 x = (lo > f ? lo : f);
  x = (x + 4095) & ~4095ul;
  u64 y = hi & ~4095ul;
  if (x >= y) {
    idm.result = IDM_R_EMPTY;
    return;
  }
  idm.lo = x;
  idm.hi = y;
  if (idm.mode == IDM_GIVE) {
    if (h_madvise((u8 *)x, y - x, MADV_DONTNEED) < 0) {
      idm.result = IDM_R_SYSFAIL;
      return;
    }
  } else if (idm.mode == IDM_TRACE) {
    idm.plo = x;
    idm.phi = y;
    if (h_mprotect((u8 *)x, y - x, PROT_NONE) < 0) {
      idm.plo = idm.phi = 0;
      idm.result = IDM_R_SYSFAIL;
      return;
    }
  }
  idm.result = IDM_R_DONE;
}

static int idm_fault(u64 addr, void *uctx) {
  if (idm.mode != IDM_TRACE || !idm.phi || addr < idm.plo || addr >= idm.phi) return 0;
  u64 pc = *(u64 *)((u8 *)uctx + 40 + 16 * 8);   /* gregs[REG_RIP] */
  u64 err = *(u64 *)((u8 *)uctx + 40 + 19 * 8);  /* gregs[REG_ERR]: bit 1 = a write */
  u64 front = idm.st[H_S_ARENA_B / 8] + idm.scale * idm.st[H_S_ARENA_TOP / 8];
  int wr = (int)(err >> 1 & 1);
  if (wr && addr + 64 >= front && addr < front + H_IDM_GUARD) {
    idm.frontier++;
    if (addr > idm.max_front_addr) idm.max_front_addr = addr;
  } else {
    if (wr) idm.other_w++;
    else idm.reads++;
    if (idm.nlog < H_IDM_LOG) {
      idm.log_pc[idm.nlog] = pc;
      idm.log_addr[idm.nlog] = addr;
      idm.log_err[idm.nlog] = err;
      idm.log_front[idm.nlog] = front;
      idm.nlog++;
    }
  }
  if (h_mprotect((u8 *)(addr & ~4095ul), 4096, PROT_READ | PROT_WRITE) < 0) {
    h_puts(1, "verdict none status idmaps-trace-mprotect-failed\n");
    h_exit(5);
  }
  return 1;
}

/* before a call: W' of this call's work region; the timer starts (again) */
static void idm_start(const u8 *work, u64 us) {
  if (idm.mode == IDM_OFF) return;
  u64 wb = ((u64)work + (1ul << 21) - 1) & ~((1ul << 21) - 1);
  idm.st = (const volatile u64 *)wb;
  idm.result = IDM_R_NONE;
  idm.ticks = idm.done_tick = idm.lo = idm.hi = idm.top = idm.room_lo = idm.room_hi = idm.scale = 0;
  idm.plo = idm.phi = 0;
  idm.frontier = idm.other_w = idm.reads = idm.max_front_addr = idm.nlog = 0;
  idm.armed = 1;
  rel_timer(us);
}

static void idm_stop(int report) {
  if (idm.armed) {
    idm.armed = 0;
    rel_timer(0);
  }
  idm.plo = idm.phi = 0;
  if (!report || idm.mode == IDM_OFF) return;
  static const char *const rname[] = {"none", "done", "full-map", "empty", "layout-mismatch", "syscall-failed"};
  h_puts(2, "harness: idmaps ");
  h_puts(2, idm.mode == IDM_GIVE ? "give" : "trace");
  h_puts(2, " result ");
  h_puts(2, rname[idm.result]);
  h_puts(2, " ticks ");
  h_putu(2, idm.ticks);
  h_puts(2, " at-tick ");
  h_putu(2, idm.done_tick);
  h_puts(2, " room ");
  h_puthex(2, idm.room_lo);
  h_puts(2, " ");
  h_puthex(2, idm.room_hi);
  h_puts(2, " top ");
  h_putu(2, idm.top);
  h_puts(2, " scale ");
  h_putu(2, idm.scale);
  h_puts(2, " range ");
  h_puthex(2, idm.lo);
  h_puts(2, " ");
  h_puthex(2, idm.hi);
  h_puts(2, " bytes ");
  h_putu(2, idm.hi - idm.lo);
  h_puts(2, "\n");
  if (idm.mode != IDM_TRACE) return;
  h_puts(2, "harness: idmaps trace first-touch frontier-writes ");
  h_putu(2, idm.frontier);
  h_puts(2, " other-writes ");
  h_putu(2, idm.other_w);
  h_puts(2, " reads ");
  h_putu(2, idm.reads);
  h_puts(2, " highest-frontier-page ");
  h_puthex(2, idm.max_front_addr);
  h_puts(2, "\n");
  for (u64 k = 0; k < idm.nlog; k++) {
    h_puts(2, "harness: idmaps trace touch pc ");
    h_puthex(2, idm.log_pc[k]);
    h_puts(2, " addr ");
    h_puthex(2, idm.log_addr[k]);
    h_puts(2, " err ");
    h_puthex(2, idm.log_err[k]);
    h_puts(2, " frontier ");
    h_puthex(2, idm.log_front[k]);
    h_puts(2, "\n");
  }
}

/* ---- memory ---- */

static u8 *map_anon(u64 bytes, int prot) {
  u8 *p = h_mmap(0, bytes, prot, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  if (h_mmap_failed(p)) h_die("cannot map anonymous memory (work region, stack or a buffer)");
  return p;
}

/* A reservation of `bytes` (a multiple of 4096) followed by a guard page: all PROT_NONE; the caller maps over
 * the first `bytes`. So that a read or write just past a buffer faults (a test aid: the theorems say the
 * written code never goes there; the guard makes a defect visible instead of reading a neighbour mapping). */
static u8 *reserve_guarded(u64 bytes) {
  u8 *p = h_mmap(0, bytes + 4096, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  if (h_mmap_failed(p)) h_die("cannot reserve address space");
  return p;
}
static u8 *map_anon_guarded(u64 bytes, int prot) {
  u8 *r = reserve_guarded(bytes);
  u8 *p = h_mmap((u64)r, bytes, prot, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE | MAP_FIXED, -1, 0);
  if (h_mmap_failed(p)) h_die("cannot map anonymous memory (work region, stack or a buffer)");
  return p;
}

/* The work region: [guard page][bytes][guard page], both guards PROT_NONE (a write just below or just above
 * the region faults, exit 5). Returns the first byte of `bytes`. */
static u8 *map_work(u64 bytes) {
  u8 *r = h_mmap(0, bytes + 8192, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  if (h_mmap_failed(r)) h_die("cannot reserve address space");
  u8 *p = h_mmap((u64)r + 4096, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE | MAP_FIXED,
                 -1, 0);
  if (h_mmap_failed(p)) h_die("cannot map anonymous memory (work region)");
  return p;
}

/* TEST GUARDS (--guard-at OFF, a test aid; a run with one is outside the statement's call condition, which says
 * the whole work region is writable): the page [W' + OFF - 4096, W' + OFF) is made PROT_NONE, W' = the work base
 * rounded up to 2 MiB (the layout's rule, R0.tsv row S_WBASE). With OFF = the table's W_STACK_LO it is the page directly
 * below the stack area's low end: a stack use that passes the limit check's room faults (exit 5) instead of
 * writing the area below. Each guard is reported on stderr. */
#define H_MAX_GUARDS 8
static void put_guards(u8 *work, u64 bytes, const u64 *off, int n) {
  u64 wb = ((u64)work + (1ul << 21) - 1) & ~((1ul << 21) - 1);
  for (int k = 0; k < n; k++) {
    u64 page = wb + off[k] - 4096;
    if (off[k] < 4096 || (off[k] & 4095) || page < (u64)work || page + 4096 > (u64)work + bytes)
      h_die("a --guard-at page is not inside the work region (or OFF is not a multiple of 4096)");
    if (h_mprotect((u8 *)page, 4096, PROT_NONE) < 0) h_die("cannot make a test guard page");
    h_puts(2, "harness: test guard page below W' + ");
    h_putu(2, off[k]);
    h_puts(2, "\n");
  }
}

/* An empty buffer: one readable zero page, length 0. */
static const u8 *empty_buffer(u64 *len) {
  *len = 0;
  return map_anon_guarded(4096, PROT_READ);
}

enum { IN_MMAP, IN_POPULATE, IN_READ };

static const u8 *map_input(const char *path, u64 *len, int how, int thp) {
  i64 fd = h_open(path, O_RDONLY | O_NONBLOCK /* a FIFO without writer would block the open */);
  if (fd < 0) h_die("cannot open an input file");
  struct h_stat st;
  if (hsys3(SYS_fstat, fd, &st, 0) < 0) h_die("cannot stat an input file");
  if ((st.mode & 0170000u) != 0100000u) h_die("an input file is not a regular file (give a regular file)");
  u64 n = (u64)st.size;
  if (n == 0) {
    h_close((int)fd);
    return empty_buffer(len);
  }
  *len = n;
  if (how != IN_READ) {
    u8 *r = reserve_guarded((n + 4095) & ~4095ul);
    void *p = h_mmap((u64)r, n, PROT_READ, MAP_PRIVATE | MAP_FIXED | (how == IN_POPULATE ? MAP_POPULATE : 0),
                     (int)fd, 0);
    if (h_mmap_failed(p)) h_die("cannot map an input file");
    h_close((int)fd);
    return p;
  }
  const u64 H = 1ul << 21;
  u64 vis = (n + 4095) & ~4095ul;
  u8 *p;
  if (thp) {
    u64 span = (n + H - 1) & ~(H - 1), total = span + H;
    u8 *raw = map_anon(total, PROT_READ | PROT_WRITE);
    p = (u8 *)(((u64)raw + H - 1) & ~(H - 1));
    if (p > raw) h_munmap(raw, (u64)(p - raw));
    u64 after = (u64)raw + total - ((u64)p + span);
    if (after) h_munmap(p + span, after);
    if (h_madvise(p, span, MADV_HUGEPAGE) < 0) h_puts(2, "harness: MADV_HUGEPAGE refused on the input\n");
    if (span > vis) h_munmap(p + vis, span - vis);
  } else {
    p = map_anon_guarded(vis, PROT_READ | PROT_WRITE);
  }
  u64 got = 0;
  while (got < n) {
    i64 r = h_read((int)fd, p + got, n - got);
    if (r <= 0) h_die("cannot read an input file");
    got += (u64)r;
  }
  h_close((int)fd);
  if (h_mprotect(p, vis, PROT_READ) < 0) h_die("cannot make the input read-only");
  return p;
}

/* The default pin buffer (pins.S): con-leche's own four pin dumps, each after its length word, handed where the
 * loader put them (the harness's read-only data; no copy, so it costs no instruction at run time). --pins none
 * hands an empty buffer; --pins F a file. */
extern const u8 h_pins_data[], h_pins_end[];
static const u8 *map_pins(const char *path, u64 *len) {
  if (path && h_streq(path, "none")) return empty_buffer(len);
  if (path) return map_input(path, len, IN_MMAP, 0);
  *len = (u64)(h_pins_end - h_pins_data);
  return h_pins_data;
}

/* The call stack: [guard page, unmapped][bytes of stack]; returns the top (16-aligned). */
static u64 map_stack(u64 bytes, int thp) {
  u8 *p = map_anon(bytes + 4096, PROT_READ | PROT_WRITE);
  if (h_mprotect(p, 4096, PROT_NONE) < 0) h_die("cannot make the stack guard page");
  if (thp && h_madvise(p + 4096, bytes, MADV_HUGEPAGE) < 0) h_puts(2, "harness: MADV_HUGEPAGE refused on the stack\n");
  return (u64)(p + 4096 + bytes);
}

/* ---- the handed regions and the written code are apart ----
 * The statement admits a call only when no address of its write set lies in the span of the text's
 * instruction bytes (the processor fetches from memory, Kraken from the directive list). Real calls keep them
 * apart (link.ld maps the written text R X in a segment of its own; every handed region is a fresh mapping); this
 * test makes it a checked fact of every run: before each call, every handed region is compared with
 * [__hand_text_start, __hand_text_end) and [__hand_ro_start, __hand_ro_end) (link.ld). [a, a+n) and [b, b+m) share
 * a byte iff (a - b) mod 2^64 < m or (b - a) mod 2^64 < n, exact under wrap. A hit prints
 * "verdict none status region-overlaps-text <region> <span>" and exits 9, with no call.
 * Built with -DH_PLANT_OVERLAP=k (TEST builds only) one handed region is moved
 * onto the written code: 1 the input pointer = the text's start, 2 the pins pointer = the read-only span's start,
 * 3 the work pointer = 4096 below the text's start, 4 the stack top = 64 above the text's end. */
extern const u8 __hand_text_start[], __hand_text_end[], __hand_ro_start[], __hand_ro_end[];
#ifndef H_PLANT_OVERLAP
#define H_PLANT_OVERLAP 0
#endif
static int spans_meet(u64 a, u64 n, u64 b, u64 m) { return n && m && (a - b < m || b - a < n); }
static void regions_apart(const u8 *in, u64 in_len, const u8 *pins, u64 pins_len, const u8 *work, u64 wbytes,
                          u64 sp_top, u64 stack_bytes) {
  const char *rname[4] = {"input", "pins", "work", "stack"};
  u64 ra[4] = {(u64)in, (u64)pins, (u64)work, sp_top - stack_bytes};
  u64 rn[4] = {in_len, pins_len, wbytes, stack_bytes};
  const char *sname[2] = {"text", "rodata"};
  u64 sa[2] = {(u64)__hand_text_start, (u64)__hand_ro_start};
  u64 sn[2] = {(u64)(__hand_text_end - __hand_text_start), (u64)(__hand_ro_end - __hand_ro_start)};
  for (int r = 0; r < 4; r++)
    for (int t = 0; t < 2; t++)
      if (spans_meet(ra[r], rn[r], sa[t], sn[t])) {
        h_puts(1, "verdict none status region-overlaps-text ");
        h_puts(1, rname[r]);
        h_puts(1, " ");
        h_puts(1, sname[t]);
        h_puts(1, "\n");
        h_exit(9);
      }
}

/* ---- the call ---- */

struct opts {
  const char *input, *pins;
  u64 work_bytes, stack_bytes, reps, timeout_s;
  int in_how, thp; /* thp: 0 off, 1 work, 2 all */
  int release, release_report; /* --release: REL_* (-1 = the default for the input mode) */
  u64 release_us;
  int idmaps, idmaps_report; /* --idmaps: IDM_* */
  int nguard;
  u64 guard_at[H_MAX_GUARDS];
  int steps; /* F2: 0 = one call of cl_check (every earlier mode); 2 = --steps two */
  int steps_neg; /* F2 TEST AID --steps-neg K (the second entry's guards): STEPS_NEG_* */
  int steps_hwm; /* F2 TEST AID --steps-hwm: the parse step's and the fold step's own peaks (stderr) */
  int release_given, idmaps_given;
};

/* One call of the entry; returns 0 when it returned with everything kept, 6 otherwise. Exits 9 before the call
 * when a handed region meets the written code (regions_apart). */
static int one_call(struct hctx *c, const u8 *in, u64 in_len, const u8 *pins, u64 pins_len, u8 *work,
                    u64 wbytes, u64 sp_top, u64 stack_bytes, u64 *ns) {
#if H_PLANT_OVERLAP == 1
  in = __hand_text_start;
#elif H_PLANT_OVERLAP == 2
  pins = __hand_ro_start;
#elif H_PLANT_OVERLAP == 3
  work = (u8 *)__hand_text_start - 4096;
#elif H_PLANT_OVERLAP == 4
  sp_top = (u64)__hand_text_end + 64;
#endif
  regions_apart(in, in_len, pins, pins_len, work, wbytes, sp_top, stack_bytes);
  memset(c, 0, sizeof *c);
  c->fn = (u64)cl_check;
  c->arg[0] = (u64)in;
  c->arg[1] = in_len;
  c->arg[2] = (u64)pins;
  c->arg[3] = pins_len;
  c->arg[4] = (u64)work;
  c->arg[5] = wbytes;
  for (int r = 0; r < 6; r++) c->kin[r] = 0x6b6570740000a000ul + ((u64)r << 4) + (u64)r; /* "kept" marks */
  c->sp_in = sp_top;
  u64 t0 = h_now_ns();
  hcall(c);
  u64 t1 = h_now_ns();
  *ns = t1 - t0;
  int kept = c->sp_out == c->sp_in && !(c->rflags_out & (1ul << 10)) /* DF */ &&
             (c->mxcsr_out & ~0x3ful) == (c->mxcsr_in & ~0x3ful) /* control bits; flags 0..5 are not kept */ &&
             c->fpucw_out == c->fpucw_in;
  for (int r = 0; r < 6; r++) kept = kept && c->kout[r] == c->kin[r];
  return kept ? 0 : 6;
}

/* ---- F2: the two-step call, --steps two ----
 * The text's two entries (cl_check.s, F2): cl_parse(in, in_len, pins, pins_len, work, work_len) runs the parse and
 * answers 4 (ANS_PARSED: "the region holds a finished parse") or 1/2/3 as cl_check would; cl_fold(the same six)
 * runs the check on that region and answers 0..3, or 3 (NO_CLAIM) at once when the region does not hold a finished
 * parse of this region and these pins (its guards). This mode: ONE call of cl_parse; when it answers 4, ONE
 * madvise(MADV_DONTNEED) on the input's span (a private read-only FILE mapping, --in mmap only: a later
 * read would fault the same bytes in again; the text does not read the input after the parse) and ONE call of
 * cl_fold with the same work region at the same address and the same pins and arguments; otherwise the first
 * answer is the answer and cl_fold is not called. NO timer, no SIGPROF handler (--release and --idmaps are off
 * and refused), nothing done to the work region between the calls. The verdict line is the one-call mode's,
 * from the call that answered; 4 is never printed as a verdict. Both calls' kept registers are checked.
 * TEST AIDS --steps-neg K (the second entry's guards; each must answer 3): fold-only (cl_fold on a fresh zero
 * region, no parse), cleared (parse, then the harness writes 0 to S_PARSE_DONE), twice (parse, fold, fold again:
 * the second answers), other-region (parse in A; S's first S_SIZE bytes copied to a fresh region B; fold on B),
 * smaller (fold with work_len - 2 MiB), other-pins (fold with a copy of the pins at another address), other-in
 * (fold with a copy of the input at another address), other-len (fold with in_len - 1). */
enum { STEPS_NEG_NONE, STEPS_NEG_FOLD_ONLY, STEPS_NEG_CLEARED, STEPS_NEG_TWICE, STEPS_NEG_OTHER_REGION,
       STEPS_NEG_SMALLER, STEPS_NEG_OTHER_PINS, STEPS_NEG_OTHER_IN, STEPS_NEG_OTHER_LEN };
#define H_F2_S_PARSE_DONE 4088 /* R0.tsv row S_PARSE_DONE; used by the TEST AID 'cleared' only */
#define H_F2_S_SIZE 4096
static int step_call(struct hctx *c, u64 fn, const u8 *in, u64 in_len, const u8 *pins, u64 pins_len, u8 *work,
                     u64 wbytes, u64 sp_top, u64 stack_bytes, u64 *ns) {
  regions_apart(in, in_len, pins, pins_len, work, wbytes, sp_top, stack_bytes);
  memset(c, 0, sizeof *c);
  c->fn = fn;
  c->arg[0] = (u64)in;
  c->arg[1] = in_len;
  c->arg[2] = (u64)pins;
  c->arg[3] = pins_len;
  c->arg[4] = (u64)work;
  c->arg[5] = wbytes;
  for (int r = 0; r < 6; r++) c->kin[r] = 0x6b6570740000a000ul + ((u64)r << 4) + (u64)r; /* "kept" marks */
  c->sp_in = sp_top;
  u64 t0 = h_now_ns();
  hcall(c);
  *ns += h_now_ns() - t0;
  int kept = c->sp_out == c->sp_in && !(c->rflags_out & (1ul << 10)) /* DF */ &&
             (c->mxcsr_out & ~0x3ful) == (c->mxcsr_in & ~0x3ful) && c->fpucw_out == c->fpucw_in;
  for (int r = 0; r < 6; r++) kept = kept && c->kout[r] == c->kin[r];
  return kept ? 0 : 6;
}
static u8 *map_work(u64 bytes);
static void say(const struct hctx *c, int bad);
static void neg_say(const char *what, const struct hctx *c) {
  h_puts(2, "harness: steps-neg ");
  h_puts(2, what);
  h_puts(2, " answer ");
  h_putu(2, c->rax_out);
  h_puts(2, c->rax_out == 3 ? " (gave up)\n" : " (DID NOT GIVE UP)\n");
}
/* TEST AID --steps-hwm (F2; measurement only, changes nothing the checker sees): when cl_parse has answered 4,
 * BEFORE the madvise read /proc/self/status (VmHWM = the parse step's own peak resident set, the input still
 * resident; VmRSS, RssAnon, RssFile) and the run's cgroup memory.peak through an fd opened before the first call;
 * after the madvise read VmRSS again and reset memory.peak FOR THAT FD ONLY (cgroup v2: a write resets the value
 * seen through the same fd; another reader of the file still sees the whole run's peak); after cl_fold read both again
 * (memory.peak through the fd = the fold step's own peak; VmHWM the whole run's, not reset). Printed on stderr. */
#define H_SYS_pread64 17
static i64 shwm_cg_fd = -1;
static char shwm_buf[8192];
static u64 shwm_num_after(const char *b, i64 n, const char *key) {
  u64 kl = 0;
  while (key[kl]) kl++;
  for (i64 i = 0; i + (i64)kl < n; i++) {
    if ((i == 0 || b[i - 1] == '\n') && !memcmp(b + i, key, kl)) {
      i64 j = i + (i64)kl;
      while (j < n && (b[j] == ' ' || b[j] == '\t')) j++;
      u64 v = 0;
      while (j < n && b[j] >= '0' && b[j] <= '9') v = v * 10 + (u64)(b[j++] - '0');
      return v;
    }
  }
  return ~0ul;
}
static void shwm_status(u64 out[4]) { /* kB: VmHWM VmRSS RssAnon RssFile; ~0 when unreadable */
  out[0] = out[1] = out[2] = out[3] = ~0ul;
  i64 fd = h_open("/proc/self/status", O_RDONLY);
  if (fd < 0) return;
  i64 n = 0, r;
  while (n < (i64)sizeof shwm_buf && (r = h_read((int)fd, shwm_buf + n, sizeof shwm_buf - (u64)n)) > 0) n += r;
  h_close((int)fd);
  out[0] = shwm_num_after(shwm_buf, n, "VmHWM:");
  out[1] = shwm_num_after(shwm_buf, n, "VmRSS:");
  out[2] = shwm_num_after(shwm_buf, n, "RssAnon:");
  out[3] = shwm_num_after(shwm_buf, n, "RssFile:");
}
static u64 shwm_cg_peak(void) {
  if (shwm_cg_fd < 0) return ~0ul;
  i64 r = hsys6(H_SYS_pread64, shwm_cg_fd, (i64)shwm_buf, 64, 0, 0, 0);
  if (r <= 0) return ~0ul;
  return shwm_num_after(shwm_buf, r, "");
}
static void shwm_open_cg(void) {
  shwm_cg_fd = -1;
  i64 fd = h_open("/proc/self/cgroup", O_RDONLY);
  if (fd < 0) return;
  i64 n = h_read((int)fd, shwm_buf, 4000);
  h_close((int)fd);
  if (n < 4 || shwm_buf[0] != '0' || shwm_buf[1] != ':' || shwm_buf[2] != ':') return; /* cgroup v2: "0::/path" */
  static char path[4200];
  i64 k = 0;
  for (const char *q = "/sys/fs/cgroup"; *q; q++) path[k++] = *q;
  for (i64 i = 3; i < n && shwm_buf[i] != '\n'; i++) path[k++] = shwm_buf[i];
  for (const char *q = "/memory.peak"; *q; q++) path[k++] = *q;
  path[k] = 0;
  shwm_cg_fd = h_open(path, 2 /* O_RDWR */);
}
static void shwm_say(const char *what, u64 v) {
  h_puts(2, what);
  h_putu(2, v);
}
/* returns the exit code; prints the verdict line */
static int two_steps(struct opts *o, const u8 *in, u64 in_len, const u8 *pins, u64 pins_len, u64 sp_top) {
  static struct hctx c1, c2;
  u64 ns = 0;
  u8 *work = map_work(o->work_bytes);
  if (o->thp && h_madvise(work, o->work_bytes, MADV_HUGEPAGE) < 0)
    h_puts(2, "harness: MADV_HUGEPAGE refused on the work region\n");
  put_guards(work, o->work_bytes, o->guard_at, o->nguard);
  u64 hp[4] = {~0ul, ~0ul, ~0ul, ~0ul}, hp_cg = ~0ul, hr_after[4] = {~0ul, ~0ul, ~0ul, ~0ul}, he[4] = {~0ul, ~0ul, ~0ul, ~0ul}, he_cg = ~0ul;
  if (o->steps_hwm) shwm_open_cg(); /* TEST AID --steps-hwm */
  if (o->steps_neg == STEPS_NEG_FOLD_ONLY) {
    int bad = step_call(&c2, (u64)cl_fold, in, in_len, pins, pins_len, work, o->work_bytes, sp_top, o->stack_bytes, &ns);
    neg_say("fold-only", &c2);
    say(&c2, bad);
    return bad ? bad : c2.rax_out <= 3 ? (int)c2.rax_out : 6;
  }
  int bad = step_call(&c1, (u64)cl_parse, in, in_len, pins, pins_len, work, o->work_bytes, sp_top, o->stack_bytes, &ns);
  if (bad || c1.rax_out != 4) { /* an answer of the parse step (1, 2, 3), or registers not kept: it is the answer */
    say(&c1, bad);
    if (bad) return bad;
    return c1.rax_out <= 3 ? (int)c1.rax_out : 6;
  }
  if (o->steps_hwm) { shwm_status(hp); hp_cg = shwm_cg_peak(); } /* TEST AID --steps-hwm */
  if (h_madvise((u8 *)in, (in_len + 4095) & ~4095ul, MADV_DONTNEED) < 0) h_die("madvise on the input failed");
  if (o->steps_hwm) { shwm_status(hr_after); if (shwm_cg_fd >= 0) h_write((int)shwm_cg_fd, "reset\n", 6); }
  u8 *fwork = work;
  u64 fbytes = o->work_bytes;
  const u8 *fpins = pins;
  const u8 *fin = in;
  u64 fin_len = in_len;
  if (o->steps_neg == STEPS_NEG_CLEARED) {
    u64 wb = ((u64)work + (1ul << 21) - 1) & ~((1ul << 21) - 1);
    *(volatile u64 *)(wb + H_F2_S_PARSE_DONE) = 0;
  } else if (o->steps_neg == STEPS_NEG_OTHER_REGION) {
    fwork = map_work(o->work_bytes);
    u64 wa = ((u64)work + (1ul << 21) - 1) & ~((1ul << 21) - 1), wb = ((u64)fwork + (1ul << 21) - 1) & ~((1ul << 21) - 1);
    memcpy((void *)wb, (const void *)wa, H_F2_S_SIZE);
  } else if (o->steps_neg == STEPS_NEG_SMALLER) {
    fbytes = o->work_bytes - (2ul << 20);
  } else if (o->steps_neg == STEPS_NEG_OTHER_PINS) {
    u8 *cp = map_work((pins_len + 4095) & ~4095ul);
    memcpy(cp, pins, pins_len);
    fpins = cp;
  } else if (o->steps_neg == STEPS_NEG_OTHER_IN) {
    u8 *cp = map_work((in_len + 4095) & ~4095ul);
    memcpy(cp, in, in_len); /* faults the input's pages in again: a test run only */
    fin = cp;
  } else if (o->steps_neg == STEPS_NEG_OTHER_LEN) {
    fin_len = in_len - 1;
  }
  bad = step_call(&c2, (u64)cl_fold, fin, fin_len, fpins, pins_len, fwork, fbytes, sp_top, o->stack_bytes, &ns);
  if (o->steps_neg == STEPS_NEG_CLEARED) neg_say("cleared", &c2);
  else if (o->steps_neg == STEPS_NEG_OTHER_REGION) neg_say("other-region", &c2);
  else if (o->steps_neg == STEPS_NEG_SMALLER) neg_say("smaller", &c2);
  else if (o->steps_neg == STEPS_NEG_OTHER_PINS) neg_say("other-pins", &c2);
  else if (o->steps_neg == STEPS_NEG_OTHER_IN) neg_say("other-in", &c2);
  else if (o->steps_neg == STEPS_NEG_OTHER_LEN) neg_say("other-len", &c2);
  else if (o->steps_neg == STEPS_NEG_TWICE && !bad) {
    static struct hctx c3;
    int bad3 = step_call(&c3, (u64)cl_fold, in, in_len, pins, pins_len, work, o->work_bytes, sp_top, o->stack_bytes, &ns);
    h_puts(2, "harness: steps-neg twice first fold answer ");
    h_putu(2, c2.rax_out);
    h_puts(2, bad3 ? " second fold registers NOT kept\n" : "\n");
    neg_say("twice (second fold)", &c3);
  }
  if (o->steps_hwm) { /* TEST AID --steps-hwm: kB from /proc/self/status, bytes from memory.peak */
    shwm_status(he);
    he_cg = shwm_cg_peak();
    shwm_say("harness: steps-hwm after-parse VmHWM_kB ", hp[0]);
    shwm_say(" VmRSS_kB ", hp[1]);
    shwm_say(" RssAnon_kB ", hp[2]);
    shwm_say(" RssFile_kB ", hp[3]);
    shwm_say(" cg_peak_B ", hp_cg);
    shwm_say("; after-madvise VmRSS_kB ", hr_after[1]);
    shwm_say(" RssFile_kB ", hr_after[3]);
    shwm_say("; after-fold VmHWM_kB ", he[0]);
    shwm_say(" VmRSS_kB ", he[1]);
    shwm_say(" cg_peak_since_madvise_B ", he_cg);
    h_puts(2, shwm_cg_fd >= 0 ? " cg fd ok\n" : " cg fd none\n");
  }
  say(&c2, bad);
  if (bad) return bad;
  return c2.rax_out <= 3 ? (int)c2.rax_out : 6;
}

static void say(const struct hctx *c, int bad) {
  h_puts(1, "verdict ");
  h_putu(1, c->rax_out);
  h_puts(1, " detail ");
  h_puthex(1, c->rdx_out);
  h_puts(1, " kept ");
  h_putu(1, bad ? 0 : 1);
  h_puts(1, " status returned");
  if (bad) {
    for (int r = 0; r < 6; r++)
      if (c->kout[r] != c->kin[r]) {
        h_puts(1, " changed ");
        h_puts(1, kept_name[r]);
      }
    if (c->sp_out != c->sp_in) h_puts(1, " changed rsp");
    if (c->rflags_out & (1ul << 10)) h_puts(1, " changed df");
    if ((c->mxcsr_out & ~0x3ful) != (c->mxcsr_in & ~0x3ful)) h_puts(1, " changed mxcsr");
    if (c->fpucw_out != c->fpucw_in) h_puts(1, " changed fpucw");
  }
  h_puts(1, "\n");
}

static void usage(void) {
  h_die("usage: <binary> FILE | check FILE [--pins F] [--work-gib N] [--stack-mib N] [--thp off|work|all]"
        " [--in mmap|populate|read] [--release behind|end|off|protect] [--release-ms N] [--release-report]"
        " [--idmaps give|trace|off] [--idmaps-report]"
        " [--timeout-s S] [--guard-at OFF]... | time FILE [--reps R] [same options] | info | rig ...");
}

static void parse_opts(int argc, char **argv, int first, struct opts *o) {
  int ok;
  for (int i = first; i < argc; i++) {
    const char *a = argv[i];
    if (h_streq(a, "--pins") && i + 1 < argc) o->pins = argv[++i];
    else if (h_streq(a, "--work-gib") && i + 1 < argc) {
      u64 g = h_parse_u64(argv[++i], &ok);
      if (!ok || g == 0 || g > (1ul << 16)) h_die("bad --work-gib (1 .. 65536)");
      o->work_bytes = g << 30;
    } else if (h_streq(a, "--stack-mib") && i + 1 < argc) {
      u64 m = h_parse_u64(argv[++i], &ok);
      if (!ok || m == 0 || m > (1ul << 20)) h_die("bad --stack-mib (1 .. 1048576)");
      o->stack_bytes = m << 20;
    } else if (h_streq(a, "--guard-at") && i + 1 < argc) {
      u64 g = h_parse_u64(argv[++i], &ok);
      if (!ok || o->nguard == H_MAX_GUARDS) h_die("bad --guard-at (a byte offset from W', at most 8 of them)");
      o->guard_at[o->nguard++] = g;
    } else if (h_streq(a, "--reps") && i + 1 < argc) {
      o->reps = h_parse_u64(argv[++i], &ok);
      if (!ok || o->reps == 0) h_die("bad --reps");
    } else if (h_streq(a, "--timeout-s") && i + 1 < argc) {
      o->timeout_s = h_parse_u64(argv[++i], &ok);
      if (!ok) h_die("bad --timeout-s");
    } else if (h_streq(a, "--thp") && i + 1 < argc) {
      i++;
      if (h_streq(argv[i], "off")) o->thp = 0;
      else if (h_streq(argv[i], "work")) o->thp = 1;
      else if (h_streq(argv[i], "all")) o->thp = 2;
      else h_die("--thp takes off, work or all");
    } else if (h_streq(a, "--steps") && i + 1 < argc) {
      i++;
      if (h_streq(argv[i], "one")) o->steps = 0;
      else if (h_streq(argv[i], "two")) o->steps = 2;
      else h_die("--steps takes one or two");
    } else if (h_streq(a, "--steps-hwm")) { /* TEST AID (F2): the two steps' own peaks */
      o->steps_hwm = 1;
    } else if (h_streq(a, "--steps-neg") && i + 1 < argc) { /* TEST AID (F2): a guard of cl_fold */
      i++;
      if (h_streq(argv[i], "fold-only")) o->steps_neg = STEPS_NEG_FOLD_ONLY;
      else if (h_streq(argv[i], "cleared")) o->steps_neg = STEPS_NEG_CLEARED;
      else if (h_streq(argv[i], "twice")) o->steps_neg = STEPS_NEG_TWICE;
      else if (h_streq(argv[i], "other-region")) o->steps_neg = STEPS_NEG_OTHER_REGION;
      else if (h_streq(argv[i], "smaller")) o->steps_neg = STEPS_NEG_SMALLER;
      else if (h_streq(argv[i], "other-pins")) o->steps_neg = STEPS_NEG_OTHER_PINS;
      else if (h_streq(argv[i], "other-in")) o->steps_neg = STEPS_NEG_OTHER_IN;
      else if (h_streq(argv[i], "other-len")) o->steps_neg = STEPS_NEG_OTHER_LEN;
      else h_die("--steps-neg takes fold-only, cleared, twice, other-region, smaller, other-pins, other-in or other-len");
    } else if (h_streq(a, "--release") && i + 1 < argc) {
      o->release_given = 1;
      i++;
      if (h_streq(argv[i], "off")) o->release = REL_OFF;
      else if (h_streq(argv[i], "behind")) o->release = REL_BEHIND;
      else if (h_streq(argv[i], "end")) o->release = REL_END;
      else if (h_streq(argv[i], "protect")) o->release = REL_PROTECT;
      else h_die("--release takes off, behind, end or protect");
    } else if (h_streq(a, "--release-ms") && i + 1 < argc) {
      u64 m = h_parse_u64(argv[++i], &ok);
      if (!ok || m == 0 || m > 60000) h_die("bad --release-ms (1 .. 60000)");
      o->release_us = m * 1000;
    } else if (h_streq(a, "--release-report")) {
      o->release_report = 1;
    } else if (h_streq(a, "--idmaps") && i + 1 < argc) {
      o->idmaps_given = 1;
      i++;
      if (h_streq(argv[i], "off")) o->idmaps = IDM_OFF;
      else if (h_streq(argv[i], "give")) o->idmaps = IDM_GIVE;
      else if (h_streq(argv[i], "trace")) o->idmaps = IDM_TRACE;
      else h_die("--idmaps takes off, give or trace");
    } else if (h_streq(a, "--idmaps-report")) {
      o->idmaps_report = 1;
    } else if (h_streq(a, "--in") && i + 1 < argc) {
      i++;
      if (h_streq(argv[i], "mmap")) o->in_how = IN_MMAP;
      else if (h_streq(argv[i], "populate")) o->in_how = IN_POPULATE;
      else if (h_streq(argv[i], "read")) o->in_how = IN_READ;
      else h_die("--in takes mmap, populate or read");
    } else usage();
  }
}

/* ---- processor features the harness asks for; exit 7 if one is missing ---- */
#ifndef H_CPU_PRETEND_MISSING
#define H_CPU_PRETEND_MISSING 0
#endif
struct cpu_req { const char *name; u32 leaf, reg, bit; };  /* reg: 1 ebx, 2 ecx; leaf 0xD = XCR0 (xgetbv 0) */
static const struct cpu_req cpu_req[] = {
  {"POPCNT", 1, 2, 23}, {"XSAVE", 1, 2, 26}, {"OSXSAVE", 1, 2, 27}, {"AVX", 1, 2, 28},
  {"BMI1", 7, 1, 3}, {"AVX2", 7, 1, 5}, {"BMI2", 7, 1, 8}, {"ADX", 7, 1, 19},
  {"XCR0.SSE", 0xD, 0, 1}, {"XCR0.AVX", 0xD, 0, 2},
};
static void cpuid2(u32 leaf, u32 sub, u32 r[4]) {
  __asm__ volatile("cpuid" : "=a"(r[0]), "=b"(r[1]), "=c"(r[2]), "=d"(r[3]) : "a"(leaf), "c"(sub));
}
static void cpu_ok(void) {
  u32 l0[4], l1[4] = {0, 0, 0, 0}, l7[4] = {0, 0, 0, 0};
  u64 xcr0 = 0;
  cpuid2(0, 0, l0);
  if (l0[0] >= 1) cpuid2(1, 0, l1);
  if (l0[0] >= 7) cpuid2(7, 0, l7);
  if (l1[2] >> 27 & 1) {
    u32 lo, hi;
    __asm__ volatile("xgetbv" : "=a"(lo), "=d"(hi) : "c"(0));
    xcr0 = (u64)hi << 32 | lo;
  }
  int missing = 0;
  for (unsigned k = 0; k < sizeof cpu_req / sizeof cpu_req[0]; k++) {
    const struct cpu_req *q = &cpu_req[k];
    u64 word = q->leaf == 1 ? l1[q->reg] : q->leaf == 7 ? l7[q->reg] : xcr0;
    int have = (int)(word >> q->bit & 1) && !((u64)(H_CPU_PRETEND_MISSING) >> k & 1);
    if (!have) {
      if (!missing) h_puts(1, "verdict none status cpu-missing");
      h_puts(1, " ");
      h_puts(1, q->name);
      missing = 1;
    }
  }
  if (missing) {
    h_puts(1, "\n");
    h_exit(7);
  }
}

static int run(int timed, struct opts *o) {
  if (!cl_check) h_die("this binary has no entry cl_check");
  cpu_ok();
  arm_signals();
  if (o->steps == 2) { /* F2: --steps two (see two_steps) */
    if (!cl_parse || !cl_fold) h_die("--steps two: this binary has no entries cl_parse and cl_fold");
    if (timed) h_die("--steps two: check only");
    if (o->in_how != IN_MMAP) h_die("--steps two needs --in mmap (the input, a private read-only file mapping, is given back between the steps)");
    if ((o->release_given && o->release != REL_OFF) || (o->idmaps_given && o->idmaps != IDM_OFF))
      h_die("--steps two: no timer and nothing done to the id maps (--release and --idmaps must be off or absent)");
    rel.mode = REL_OFF;
    idm.mode = IDM_OFF;
    u64 in_len, pins_len;
    const u8 *in = map_input(o->input, &in_len, o->in_how, o->thp == 2);
    const u8 *pins = map_pins(o->pins, &pins_len);
    u64 sp_top = map_stack(o->stack_bytes, o->thp == 2);
    if (o->timeout_s) set_timeout(o->timeout_s);
    return two_steps(o, in, in_len, pins, pins_len, sp_top);
  }
  if (o->steps_neg || o->steps_hwm) h_die("--steps-neg and --steps-hwm need --steps two");
  if (o->release < 0) o->release = o->in_how == IN_READ ? REL_OFF : REL_BEHIND;
  if (o->release != REL_OFF && o->in_how == IN_READ)
    h_die("--release needs --in mmap or populate (the pages of --in read are anonymous: giving them back loses them)");
  rel.mode = o->release;
  idm.mode = o->idmaps;
  if (rel.mode != REL_OFF || idm.mode != IDM_OFF) rel_arm_signal();
  u64 in_len, pins_len;
  const u8 *in = map_input(o->input, &in_len, o->in_how, o->thp == 2);
  const u8 *pins = map_pins(o->pins, &pins_len);
  u64 sp_top = map_stack(o->stack_bytes, o->thp == 2);
  static struct hctx c;
  u64 ns;
  if (o->timeout_s) set_timeout(o->timeout_s);
  if (!timed) {
    u8 *work = map_work(o->work_bytes);
    if (o->thp && h_madvise(work, o->work_bytes, MADV_HUGEPAGE) < 0)
      h_puts(2, "harness: MADV_HUGEPAGE refused on the work region\n");
    put_guards(work, o->work_bytes, o->guard_at, o->nguard);
    rel_start(in, in_len, work, o->release_us);
    idm_start(work, o->release_us);
    int bad = one_call(&c, in, in_len, pins, pins_len, work, o->work_bytes, sp_top, o->stack_bytes, &ns);
    rel_stop(o->release_report);
    idm_stop(o->idmaps_report);
    say(&c, bad);
    if (bad) return bad;
    return c.rax_out <= 3 ? (int)c.rax_out : 4;
  }
  u64 best = ~0ul, v0 = 0;
  for (u64 k = 0; k < o->reps; k++) {
    u8 *work = map_work(o->work_bytes);
    if (o->thp) h_madvise(work, o->work_bytes, MADV_HUGEPAGE);
    put_guards(work, o->work_bytes, o->guard_at, o->nguard);
    rel_start(in, in_len, work, o->release_us);
    idm_start(work, o->release_us);
    int bad = one_call(&c, in, in_len, pins, pins_len, work, o->work_bytes, sp_top, o->stack_bytes, &ns);
    rel_stop(o->release_report);
    idm_stop(o->idmaps_report);
    if (rel.mode == REL_PROTECT) h_mprotect((u8 *)in, (in_len + 4095) & ~4095ul, PROT_READ);
    h_munmap(work - 4096, o->work_bytes + 8192);
    if (bad) {
      say(&c, bad);
      return bad;
    }
    if (k == 0) v0 = c.rax_out;
    else if (c.rax_out != v0) h_die("the answer changed between repetitions");
    h_puts(1, "call ");
    h_putu(1, k);
    h_puts(1, " verdict ");
    h_putu(1, c.rax_out);
    h_puts(1, " ns ");
    h_putu(1, ns);
    h_puts(1, "\n");
    if (ns < best) best = ns;
  }
  h_puts(1, "min_ns ");
  h_putu(1, best);
  h_puts(1, "\n");
  return v0 <= 3 ? (int)v0 : 4;
}

__attribute__((noreturn)) void hstart(u64 *sp) {
  int argc = (int)sp[0];
  char **argv = (char **)(sp + 1);
  /* defaults: --in read --thp all, the cheapest in instructions (measured with a function that reads one byte
     per 4 KiB page of an input of 347,772,063 bytes, perf stat -e instructions, user and kernel: mmap 48.8 M,
     populate 92.5 M, read 356.3 M, read with huge pages 33.9 M instructions) */
  struct opts o = {0, 0, 4096ul << 30, 1024ul << 20, 1, 0, IN_READ, 2, -1, 0, 10000, IDM_GIVE, 0, 0, {0}};
  int rc;
  if (argc >= 2 && h_streq(argv[1], "info")) {
    h_puts(1, "cl_check ");
    h_puthex(1, (u64)cl_check);
    h_puts(1, "\n");
    rc = 8; /* not 0: a FILE named 'info' must never look like an ACCEPT */
  } else if (argc >= 2 && h_streq(argv[1], "rig")) {
    if (!rig_main) h_die("this binary has no rig (rig.c not linked)");
    rc = rig_main(argc, argv);
  } else if (argc >= 3 && (h_streq(argv[1], "check") || h_streq(argv[1], "time"))) {
    o.input = argv[2];
    parse_opts(argc, argv, 3, &o);
    rc = run(h_streq(argv[1], "time"), &o);
  } else if (argc == 2 && argv[1][0] != '-') {
    o.input = argv[1];
    rc = run(0, &o);
  } else {
    usage();
    rc = 125;
  }
  h_exit(rc);
}
