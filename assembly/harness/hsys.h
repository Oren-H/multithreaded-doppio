/* hsys.h: the harness's own system calls, types and helpers (x86-64 Linux, no libc).
 *
 * Part of the harness: outside the theorems; holds no logic of any operation of the checker.
 *
 * System call numbers: those of x86-64 Linux (arch/x86/entry/syscalls/syscall_64.tbl in the kernel source).
 * The `syscall` instruction as the System V AMD64 ABI describes it:
 *   rax                      the number; the result on return
 *   rdi rsi rdx r10 r8 r9    the arguments
 *   rcx r11                  clobbered
 */
#ifndef HSYS_H
#define HSYS_H

typedef unsigned long u64;
typedef long i64;
typedef unsigned int u32;
typedef int i32;
typedef unsigned short u16;
typedef unsigned char u8;

#define SYS_read 0
#define SYS_write 1
#define SYS_close 3
#define SYS_fstat 5
#define SYS_mmap 9
#define SYS_mprotect 10
#define SYS_munmap 11
#define SYS_rt_sigaction 13
#define SYS_rt_sigreturn 15
#define SYS_madvise 28
#define SYS_setitimer 38
#define SYS_sigaltstack 131
#define SYS_clock_gettime 228
#define SYS_exit_group 231
#define SYS_openat 257

static inline i64 hsys6(i64 n, i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) {
  register i64 r10 __asm__("r10") = d;
  register i64 r8 __asm__("r8") = e;
  register i64 r9 __asm__("r9") = f;
  i64 ret;
  __asm__ volatile("syscall"
                   : "=a"(ret)
                   : "a"(n), "D"(a), "S"(b), "d"(c), "r"(r10), "r"(r8), "r"(r9)
                   : "rcx", "r11", "memory");
  return ret;
}
#define hsys3(n, a, b, c) hsys6((n), (i64)(a), (i64)(b), (i64)(c), 0, 0, 0)

#define PROT_NONE 0
#define PROT_READ 1
#define PROT_WRITE 2
#define MAP_SHARED 0x01
#define MAP_PRIVATE 0x02
#define MAP_FIXED 0x10
#define MAP_ANONYMOUS 0x20
#define MAP_NORESERVE 0x4000
#define MAP_POPULATE 0x8000
#define MADV_HUGEPAGE 14
#define AT_FDCWD (-100)
#define O_RDONLY 0
#define O_NONBLOCK 0x800

static inline int h_mmap_failed(void *p) { return (i64)p < 0 && (i64)p > -4096; }
static inline void *h_mmap(u64 addr, u64 len, int prot, int flags, int fd, u64 off) {
  return (void *)hsys6(SYS_mmap, (i64)addr, (i64)len, prot, flags, fd, (i64)off);
}
static inline i64 h_munmap(void *p, u64 len) { return hsys3(SYS_munmap, p, len, 0); }
static inline i64 h_mprotect(void *p, u64 len, int prot) { return hsys3(SYS_mprotect, p, len, prot); }
static inline i64 h_madvise(void *p, u64 len, int advice) { return hsys3(SYS_madvise, p, len, advice); }
static inline i64 h_write(int fd, const void *b, u64 n) { return hsys3(SYS_write, fd, b, n); }
static inline i64 h_read(int fd, void *b, u64 n) { return hsys3(SYS_read, fd, b, n); }
static inline i64 h_open(const char *path, int flags) { return hsys6(SYS_openat, AT_FDCWD, (i64)path, flags, 0, 0, 0); }
static inline i64 h_close(int fd) { return hsys3(SYS_close, fd, 0, 0); }
static inline __attribute__((noreturn)) void h_exit(int code) {
  hsys3(SYS_exit_group, code, 0, 0);
  for (;;) {
  }
}
struct h_timespec { i64 sec, nsec; };
static inline u64 h_now_ns(void) {
  struct h_timespec t;
  hsys3(SYS_clock_gettime, 1 /* CLOCK_MONOTONIC */, &t, 0);
  return (u64)t.sec * 1000000000ul + (u64)t.nsec;
}

/* struct stat of x86-64 Linux: st_mode is the u32 at byte 24, st_size the i64 at byte 48 */
struct h_stat {
  u64 dev, ino, nlink;
  u32 mode, uid, gid, pad0;
  u64 rdev;
  i64 size, blksize, blocks;
  u64 t[6];
  i64 unused[3];
};

void *memcpy(void *d, const void *s, u64 n);
void *memset(void *d, int c, u64 n);
int memcmp(const void *a, const void *b, u64 n);

void h_write_all(int fd, const void *b, u64 n);
void h_puts(int fd, const char *s);
void h_putu(int fd, u64 v);
void h_puthex(int fd, u64 v);
__attribute__((noreturn)) void h_die(const char *msg);
int h_streq(const char *a, const char *b);
u64 h_parse_u64(const char *s, int *ok);

#endif
