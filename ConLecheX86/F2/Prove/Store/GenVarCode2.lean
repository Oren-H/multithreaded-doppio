import Kraken.X64.Parser
import X86WP.Core
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Store.GenVar

/-- `st_gen_var:` (13 instructions). -/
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
  jae st_gen_var__hashed
  cmpq $16, %rdi
  jae st_gen_var__long⸩

/-- `st_gen_var__hash:` (5 instructions). -/
def b1 : Program := ⸨prog|
st_gen_var__hash:
  xorq (%r9,%rcx,8), %rax
  imulq %r10, %rax
  addq $1, %rcx
  cmpq %rdi, %rcx
  jb st_gen_var__hash⸩

/-- `st_gen_var__hashed:` (8 instructions). -/
def b2 : Program := ⸨prog|
st_gen_var__hashed:
  movq %rax, %r10
  shrq $32, %r10
  orl $-2147483648, %r10d
  movzbl 3704(%r14), %ecx
  shrq %cl, %rax
  andq $-8, %rax
  movq 320(%r14), %r8
  movl $520, 4(%r9)⸩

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

/-- `st_gen_var__next:` (3 instructions). -/
def b5 : Program := ⸨prog|
st_gen_var__next:
  subl $1, 4(%r9)
  testb $7, 4(%r9)
  je st_gen_var__far⸩

/-- `st_gen_var__on:` (2 instructions). -/
def b6 : Program := ⸨prog|
st_gen_var__on:
  addq $8, %rax
  andq 328(%r14), %rax⸩

/-- `st_gen_var__look:` (3 instructions). -/
def b7 : Program := ⸨prog|
st_gen_var__look:
  movq (%r8,%rax), %r11
  cmpl %r10d, %r11d
  jne st_gen_var__chk⸩

/-- `st_gen_var__tag:` (13 instructions). -/
def b8 : Program := ⸨prog|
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
  jae st_gen_var__hit
  cmpq $16, %rdi
  jae st_gen_var__clong⸩

/-- `st_gen_var__cmp:` (6 instructions). -/
def b9 : Program := ⸨prog|
st_gen_var__cmp:
  movq (%r11,%rcx,8), %rdx
  cmpq %rdx, (%r9,%rcx,8)
  jne st_gen_var__next
  addq $1, %rcx
  cmpq %rdi, %rcx
  jb st_gen_var__cmp⸩

/-- `st_gen_var__hit:` (2 instructions). -/
def b10 : Program := ⸨prog|
st_gen_var__hit:
  movl 4(%r8,%rax), %eax
  retq⸩

/-- `st_gen_var__miss:` (15 instructions). -/
def b11 : Program := ⸨prog|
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

/-- `st_gen_var__far:` (6 instructions). -/
def b12 : Program := ⸨prog|
st_gen_var__far:
  cmpl $512, 4(%r9)
  ja st_gen_var__on
  movl $520, %eax
  subl 4(%r9), %eax
  shrl $3, %eax
  leaq 1(%rsi), %rcx⸩

/-- `st_gen_var__two:` (14 instructions). -/
def b13 : Program := ⸨prog|
st_gen_var__two:
  addq (%r9,%rcx,8), %rax
  imulq $-1640531535, %rax, %rax
  movq %rax, %rdx
  shrq $32, %rdx
  xorq %rdx, %rax
  addq $1, %rcx
  cmpq %rdi, %rcx
  jb st_gen_var__two
  movabsq $11400714819323198485, %rdx
  imulq %rdx, %rax
  movzbl 336(%r14), %ecx
  shrq %cl, %rax
  andq $-8, %rax
  jmp st_gen_var__look⸩

/-- `st_gen_var__long:` (4 instructions). -/
def b14 : Program := ⸨prog|
st_gen_var__long:
  movq %r10, %rdx
  movq %r10, %r8
  movq %r10, %r11
  subq $4, %rdi⸩

/-- `st_gen_var__hash4:` (21 instructions). -/
def b15 : Program := ⸨prog|
st_gen_var__hash4:
  xorq (%r9,%rcx,8), %rax
  imulq %r10, %rax
  xorq 8(%r9,%rcx,8), %rdx
  imulq %r10, %rdx
  xorq 16(%r9,%rcx,8), %r8
  imulq %r10, %r8
  xorq 24(%r9,%rcx,8), %r11
  imulq %r10, %r11
  addq $4, %rcx
  cmpq %rdi, %rcx
  jbe st_gen_var__hash4
  addq $4, %rdi
  xorq %rdx, %rax
  imulq %r10, %rax
  xorq %r8, %rax
  imulq %r10, %rax
  xorq %r11, %rax
  imulq %r10, %rax
  cmpq %rdi, %rcx
  jb st_gen_var__hash
  jmp st_gen_var__hashed⸩

/-- `st_gen_var__clong:` (19 instructions). -/
def b16 : Program := ⸨prog|
st_gen_var__clong:
  movq (%r11,%rcx,8), %rdx
  cmpq %rdx, (%r9,%rcx,8)
  jne st_gen_var__next
  movq 8(%r11,%rcx,8), %rdx
  cmpq %rdx, 8(%r9,%rcx,8)
  jne st_gen_var__next
  movq 16(%r11,%rcx,8), %rdx
  cmpq %rdx, 16(%r9,%rcx,8)
  jne st_gen_var__next
  movq 24(%r11,%rcx,8), %rdx
  cmpq %rdx, 24(%r9,%rcx,8)
  jne st_gen_var__next
  addq $4, %rcx
  leaq 4(%rcx), %rdx
  cmpq %rdi, %rdx
  jbe st_gen_var__clong
  cmpq %rdi, %rcx
  jb st_gen_var__cmp
  jmp st_gen_var__hit⸩

/-- `st_gen_var`'s blocks. -/
def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++
  b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16

end ConLecheX86.F2.Prove.Store.GenVar
