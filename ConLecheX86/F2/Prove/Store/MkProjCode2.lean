import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Store.MkProj
open_if_ns ConLecheX86.Prove.Store.MkProj ConLecheX86.Prove.Store ConLecheX86.Prove

/-- `st_mk_proj:` (18 instructions). -/
def b0 : Program := ⸨prog|
st_mk_proj:
  movq %rdx, %r8
  shlq $32, %r8
  orq %rdi, %r8
  movq %rsi, %rdx
  movabsq $11400714819323198485, %r11
  movq %rdx, %rax
  imulq %r11, %rax
  xorq %r8, %rax
  xorq $11, %rax
  imulq %r11, %rax
  movq %rax, %r10
  shrq $32, %r10
  andl $2147483647, %r10d
  movzbl 3704(%r14), %ecx
  shrq %cl, %rax
  andq $-8, %rax
  movq 320(%r14), %r9
  xorl %esi, %esi⸩

/-- `st_mk_proj__probe:` (14 instructions). -/
def b1 : Program := ⸨prog|
st_mk_proj__probe:
  movq (%r9,%rax), %rcx
  testq %rcx, %rcx
  je st_mk_proj__miss
  cmpl %r10d, %ecx
  jne st_mk_proj__next
  shrq $32, %rcx
  cmpb $11, 0(%r15,%rcx,4)
  jne st_mk_proj__next
  cmpq %r8, 8(%r15,%rcx,4)
  jne st_mk_proj__next
  cmpq %rdx, 24(%r15,%rcx,4)
  jne st_mk_proj__next
  movl %ecx, %eax
  retq⸩

/-- `st_mk_proj__next:` (2 instructions). -/
def b2 : Program := ⸨prog|
st_mk_proj__next:
  addl $536870912, %esi
  jb st_mk_proj__far⸩

/-- `st_mk_proj__on:` (3 instructions). -/
def b3 : Program := ⸨prog|
st_mk_proj__on:
  addq $8, %rax
  andq 328(%r14), %rax
  jmp st_mk_proj__probe⸩

/-- `st_mk_proj__miss:` (45 instructions). -/
def b4 : Program := ⸨prog|
st_mk_proj__miss:
  leaq (%r9,%rax), %r9
  movq %r8, %rsi
  shrq $32, %rsi
  movl 0(%r15,%rsi,4), %esi
  movl %esi, %r11d
  andl $4294905600, %r11d
  cmpl $0, 16(%r15,%rdi,4)
  sete %al
  movzbl %al, %eax
  shll $10, %eax
  orl %eax, %r11d
  andl $61440, %esi
  addl $4096, %esi
  movl $61440, %eax
  cmpl %eax, %esi
  cmoval %eax, %esi
  orl %esi, %r11d
  orl $11, %r11d
  movq 344(%r14), %rax
  cmpq 352(%r14), %rax
  jae cl_exhausted
  movq 72(%r14), %rcx
  leaq 8(%rcx), %rsi
  addq $1, %rsi
  andq $-2, %rsi
  cmpq 80(%r14), %rsi
  ja cl_exhausted
  movl $0, (%r15,%rcx,4)
  addq $1, %rcx
  andq $-2, %rcx
  addq $1, %rax
  movq %rax, 344(%r14)
  movq %rsi, 72(%r14)
  movq %rcx, %rdi
  shlq $32, %rdi
  orq %r10, %rdi
  movq %rdi, (%r9)
  shlq $32, %r10
  orq %r10, %r11
  movq %r11, 0(%r15,%rcx,4)
  movq %r8, 8(%r15,%rcx,4)
  movq $0, 16(%r15,%rcx,4)
  movq %rdx, 24(%r15,%rcx,4)
  movl %ecx, %eax
  retq⸩

/-- `st_mk_proj__far:` (21 instructions). -/
def b5 : Program := ⸨prog|
st_mk_proj__far:
  cmpl $1040, %esi
  jae st_mk_proj__on
  addl $16, %esi
  movl %esi, %eax
  shrl $4, %eax
  addq %rdx, %rax
  imulq $-1640531535, %rax, %rax
  movq %rax, %r11
  shrq $32, %r11
  xorq %r11, %rax
  addq %r8, %rax
  imulq $-1640531535, %rax, %rax
  movq %rax, %r11
  shrq $32, %r11
  xorq %r11, %rax
  movabsq $11400714819323198485, %r11
  imulq %r11, %rax
  movzbl 336(%r14), %ecx
  shrq %cl, %rax
  andq $-8, %rax
  jmp st_mk_proj__probe⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5

end ConLecheX86.F2.Prove.Store.MkProj
