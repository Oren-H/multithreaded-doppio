import ConLecheX86Text.Version14
import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Store.GenVar

/-- `st_gen_var:` (11 instructions). -/
def b0 : Program := ⸨prog|
st_gen_var:
  addq %rsi, %rdi
  movq 72(%r14), %r9
  leaq (%r15,%r9,4), %r9
  movabsq $11400714819323198485, %r10
  movzbl 0(%r9,%rsi,8), %eax
  imulq %r10, %rax
  xorq 8(%r9,%rsi,8), %rax
  imulq %r10, %rax
  leaq 2(%rsi), %rcx
  cmpq %rdi, %rcx
  jae st_gen_var__hashed⸩

/-- `st_gen_var__hash:` (5 instructions). -/
def b1 : Program := ⸨prog|
st_gen_var__hash:
  xorq (%r9,%rcx,8), %rax
  imulq %r10, %rax
  addq $1, %rcx
  cmpq %rdi, %rcx
  jb st_gen_var__hash⸩

/-- `st_gen_var__hashed:` (7 instructions). -/
def b2 : Program := ⸨prog|
st_gen_var__hashed:
  movq %rax, %r10
  shrq $32, %r10
  orl $-2147483648, %r10d
  movzbl 336(%r14), %ecx
  shrq %cl, %rax
  andq $-8, %rax
  movq 320(%r14), %r8⸩

/-- `st_gen_var__probe:` (3 instructions). -/
def b3 : Program := ⸨prog|
st_gen_var__probe:
  movq (%r8,%rax), %r11
  cmpl %r10d, %r11d
  je st_gen_var__tag⸩

/-- `st_gen_var__chk:` (2 instructions). -/
def b4 : Program := ⸨prog|
st_gen_var__chk:
  testq %r11, %r11
  je st_gen_var__miss⸩

/-- `st_gen_var__next:` (5 instructions). -/
def b5 : Program := ⸨prog|
st_gen_var__next:
  addq $8, %rax
  andq 328(%r14), %rax
  movq (%r8,%rax), %r11
  cmpl %r10d, %r11d
  jne st_gen_var__chk⸩

/-- `st_gen_var__tag:` (11 instructions). -/
def b6 : Program := ⸨prog|
st_gen_var__tag:
  shrq $32, %r11
  movzbl 0(%r9), %ecx
  cmpb %cl, 0(%r15,%r11,4)
  jne st_gen_var__next
  leaq (%r15,%r11,4), %r11
  movq 8(%r11,%rsi,8), %rdx
  cmpq %rdx, 8(%r9,%rsi,8)
  jne st_gen_var__next
  leaq 2(%rsi), %rcx
  cmpq %rdi, %rcx
  jae st_gen_var__hit⸩

/-- `st_gen_var__cmp:` (6 instructions). -/
def b7 : Program := ⸨prog|
st_gen_var__cmp:
  movq (%r11,%rcx,8), %rdx
  cmpq %rdx, (%r9,%rcx,8)
  jne st_gen_var__next
  addq $1, %rcx
  cmpq %rdi, %rcx
  jb st_gen_var__cmp⸩

/-- `st_gen_var__hit:` (2 instructions). -/
def b8 : Program := ⸨prog|
st_gen_var__hit:
  movl 4(%r8,%rax), %eax
  retq⸩

/-- `st_gen_var__miss:` (15 instructions). -/
def b9 : Program := ⸨prog|
st_gen_var__miss:
  movq 344(%r14), %rcx
  cmpq 352(%r14), %rcx
  jae cl_exhausted
  addq $1, %rcx
  movq %rcx, 344(%r14)
  movl %r10d, 4(%r9)
  movq 72(%r14), %rdx
  movq %rdx, %rcx
  shlq $32, %rcx
  orq %r10, %rcx
  movq %rcx, (%r8,%rax)
  leaq (%rdx,%rdi,2), %rcx
  movq %rcx, 72(%r14)
  movl %edx, %eax
  retq⸩

/-- `st_gen_var`'s blocks. -/
def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9

end ConLecheX86.F2.Prove.Store.GenVar
