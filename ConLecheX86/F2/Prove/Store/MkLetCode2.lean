import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Store.MkLet
open_if_ns ConLecheX86.Prove.Store.MkLet ConLecheX86.Prove.Store ConLecheX86.Prove

/-- `st_mk_let:` (23 instructions). -/
def b0 : Program := ⸨prog|
st_mk_let:
  movq %rsi, %r8
  shlq $32, %r8
  orq %rdi, %r8
  movl %edi, %ecx
  cmpl %esi, %ecx
  cmovbl %esi, %ecx
  cmpl %edx, %ecx
  cmovbl %edx, %ecx
  movzbl 0(%r15,%rcx,4), %eax
  cmpl $8, %eax
  je st_mk_let__b8
  subl $5, %eax
  cmpl $2, %eax
  ja st_mk_let__tab
  addq $3, %rcx
  testl $1, %ecx
  je st_mk_let__chk
  cmpq 72(%r14), %rcx
  je st_mk_let__new
  cmpl $0, (%r15,%rcx,4)
  jne st_mk_let__tab
  addq $1, %rcx
  jmp st_mk_let__chk⸩

/-- `st_mk_let__b8:` (1 instruction). -/
def b1 : Program := ⸨prog|
st_mk_let__b8:
  addq $8, %rcx⸩

/-- `st_mk_let__chk:` (10 instructions). -/
def b2 : Program := ⸨prog|
st_mk_let__chk:
  cmpq 72(%r14), %rcx
  jae st_mk_let__new
  cmpb $8, 0(%r15,%rcx,4)
  jne st_mk_let__tab
  cmpq %r8, 8(%r15,%rcx,4)
  jne st_mk_let__tab
  cmpq %rdx, 24(%r15,%rcx,4)
  jne st_mk_let__tab
  movl %ecx, %eax
  retq⸩

/-- `st_mk_let__tab:` (14 instructions). -/
def b3 : Program := ⸨prog|
st_mk_let__tab:
  movabsq $11400714819323198485, %r11
  movq %rdx, %rax
  imulq %r11, %rax
  xorq %r8, %rax
  xorq $8, %rax
  imulq %r11, %rax
  movq %rax, %r10
  shrq $32, %r10
  andl $2147483647, %r10d
  movzbl 3704(%r14), %ecx
  shrq %cl, %rax
  andq $-8, %rax
  movq 320(%r14), %r9
  xorl %r11d, %r11d⸩

/-- `st_mk_let__probe:` (14 instructions). -/
def b4 : Program := ⸨prog|
st_mk_let__probe:
  movq (%r9,%rax), %rcx
  testq %rcx, %rcx
  je st_mk_let__miss
  cmpl %r10d, %ecx
  jne st_mk_let__next
  shrq $32, %rcx
  cmpb $8, 0(%r15,%rcx,4)
  jne st_mk_let__next
  cmpq %r8, 8(%r15,%rcx,4)
  jne st_mk_let__next
  cmpq %rdx, 24(%r15,%rcx,4)
  jne st_mk_let__next
  movl %ecx, %eax
  retq⸩

/-- `st_mk_let__next:` (2 instructions). -/
def b5 : Program := ⸨prog|
st_mk_let__next:
  addl $536870912, %r11d
  jb st_mk_let__far⸩

/-- `st_mk_let__on:` (3 instructions). -/
def b6 : Program := ⸨prog|
st_mk_let__on:
  addq $8, %rax
  andq 328(%r14), %rax
  jmp st_mk_let__probe⸩

/-- `st_mk_let__miss:` (21 instructions). -/
def b7 : Program := ⸨prog|
st_mk_let__miss:
  leaq (%r9,%rax), %r9
  movq 344(%r14), %rax
  cmpq 352(%r14), %rax
  jae cl_exhausted
  movq 72(%r14), %rcx
  leaq 8(%rcx), %r11
  addq $1, %r11
  andq $-2, %r11
  cmpq 80(%r14), %r11
  ja cl_exhausted
  movl $0, (%r15,%rcx,4)
  addq $1, %rcx
  andq $-2, %rcx
  addq $1, %rax
  movq %rax, 344(%r14)
  movq %r11, 72(%r14)
  movq %rcx, %rax
  shlq $32, %rax
  orq %r10, %rax
  movq %rax, (%r9)
  movq %rcx, %r9⸩

/-- `st_mk_let__node:` (44 instructions). -/
def b8 : Program := ⸨prog|
st_mk_let__node:
  movl 0(%r15,%rdi,4), %edi
  movl 0(%r15,%rsi,4), %esi
  movl %edi, %r11d
  orl %esi, %r11d
  movl %edi, %eax
  andl $4294901760, %eax
  movl %esi, %ecx
  andl $4294901760, %ecx
  cmpl %ecx, %eax
  cmovbl %ecx, %eax
  andl $61440, %edi
  andl $61440, %esi
  cmpl %esi, %edi
  cmovbl %esi, %edi
  movl 0(%r15,%rdx,4), %esi
  orl %esi, %r11d
  andl $3840, %r11d
  movl %esi, %ecx
  andl $61440, %ecx
  cmpl %ecx, %edi
  cmovbl %ecx, %edi
  andl $4294901760, %esi
  movl %esi, %ecx
  subl $65536, %ecx
  cmovbl %esi, %ecx
  cmpl $4294901760, %esi
  cmovel %esi, %ecx
  cmpl %ecx, %eax
  cmovbl %ecx, %eax
  orl %eax, %r11d
  addl $8192, %edi
  movl $61440, %eax
  cmpl %eax, %edi
  cmoval %eax, %edi
  orl %edi, %r11d
  orl $8, %r11d
  shlq $32, %r10
  orq %r10, %r11
  movq %r11, 0(%r15,%r9,4)
  movq %r8, 8(%r15,%r9,4)
  movq $0, 16(%r15,%r9,4)
  movq %rdx, 24(%r15,%r9,4)
  movl %r9d, %eax
  retq⸩

/-- `st_mk_let__new:` (20 instructions). -/
def b9 : Program := ⸨prog|
st_mk_let__new:
  movabsq $11400714819323198485, %r11
  movq %rdx, %rax
  imulq %r11, %rax
  xorq %r8, %rax
  xorq $8, %rax
  imulq %r11, %rax
  movq %rax, %r10
  shrq $32, %r10
  andl $2147483647, %r10d
  movq 72(%r14), %r9
  leaq 8(%r9), %r11
  addq $1, %r11
  andq $-2, %r11
  cmpq 80(%r14), %r11
  ja cl_exhausted
  movl $0, (%r15,%r9,4)
  addq $1, %r9
  andq $-2, %r9
  movq %r11, 72(%r14)
  jmp st_mk_let__node⸩

/-- `st_mk_let__far:` (22 instructions). -/
def b10 : Program := ⸨prog|
st_mk_let__far:
  cmpl $1040, %r11d
  jae st_mk_let__on
  addl $16, %r11d
  movl %r11d, %eax
  shrl $4, %eax
  addq %rdx, %rax
  imulq $-1640531535, %rax, %rax
  movq %rax, %r9
  shrq $32, %r9
  xorq %r9, %rax
  addq %r8, %rax
  imulq $-1640531535, %rax, %rax
  movq %rax, %r9
  shrq $32, %r9
  xorq %r9, %rax
  movabsq $11400714819323198485, %r9
  imulq %r9, %rax
  movzbl 336(%r14), %ecx
  shrq %cl, %rax
  andq $-8, %rax
  movq 320(%r14), %r9
  jmp st_mk_let__probe⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10

end ConLecheX86.F2.Prove.Store.MkLet
