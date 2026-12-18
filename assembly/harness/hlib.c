/* hlib.c: byte helpers and printing of the harness (no libc).
 *
 * Part of the harness: outside the theorems; holds no logic of any operation of the checker.
 *
 * memcpy, memset and memcmp exist because gcc may emit calls to them for struct copies; the written code
 * never calls them.
 * System calls and types: hsys.h.
 */
#include "hsys.h"

void *memcpy(void *d, const void *s, u64 n) {
  u8 *dd = d;
  const u8 *ss = s;
  while (n--) *dd++ = *ss++;
  return d;
}
void *memset(void *d, int c, u64 n) {
  u8 *dd = d;
  while (n--) *dd++ = (u8)c;
  return d;
}
int memcmp(const void *a, const void *b, u64 n) {
  const u8 *x = a, *y = b;
  for (; n; n--, x++, y++)
    if (*x != *y) return *x < *y ? -1 : 1;
  return 0;
}

static u64 h_strlen(const char *s) {
  u64 n = 0;
  while (s[n]) n++;
  return n;
}
void h_write_all(int fd, const void *b, u64 n) {
  const u8 *p = b;
  while (n) {
    i64 r = h_write(fd, p, n);
    if (r <= 0) h_exit(124);
    p += r;
    n -= (u64)r;
  }
}
void h_puts(int fd, const char *s) { h_write_all(fd, s, h_strlen(s)); }
void h_putu(int fd, u64 v) {
  char b[24];
  int i = 23;
  b[i] = 0;
  do {
    b[--i] = (char)('0' + v % 10);
    v /= 10;
  } while (v);
  h_puts(fd, b + i);
}
void h_puthex(int fd, u64 v) {
  char b[19];
  b[0] = '0';
  b[1] = 'x';
  for (int i = 0; i < 16; i++) b[2 + i] = "0123456789abcdef"[(v >> (60 - 4 * i)) & 15];
  b[18] = 0;
  h_puts(fd, b);
}
/* A failure of the harness itself: a message on stderr, exit status 125, no verdict line. Never an accept. */
__attribute__((noreturn)) void h_die(const char *msg) {
  h_puts(2, "harness: ");
  h_puts(2, msg);
  h_puts(2, "\n");
  h_exit(125);
}
int h_streq(const char *a, const char *b) {
  while (*a && *a == *b) a++, b++;
  return *a == *b;
}
u64 h_parse_u64(const char *s, int *ok) {
  u64 v = 0;
  int base = 10;
  *ok = 0;
  if (s[0] == '0' && (s[1] == 'x' || s[1] == 'X')) base = 16, s += 2;
  if (!*s) return 0;
  for (; *s; s++) {
    int d;
    if (*s >= '0' && *s <= '9') d = *s - '0';
    else if (base == 16 && *s >= 'a' && *s <= 'f') d = *s - 'a' + 10;
    else if (base == 16 && *s >= 'A' && *s <= 'F') d = *s - 'A' + 10;
    else return 0;
    if (v > (~0ul - (u64)d) / (u64)base) return 0;
    v = v * (u64)base + (u64)d;
  }
  *ok = 1;
  return v;
}
