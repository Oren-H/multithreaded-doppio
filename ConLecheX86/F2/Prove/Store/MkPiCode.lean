import Kraken.X64.Parser
import X86WP.Core

/-! The miss block's flags mask is `andl $3840, %ecx`. -/

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Store.MkPi

/-- `st_mk_pi:` (6 instructions). -/
def b0 : Program := ⸨prog|
st_mk_pi:
  shlq $32, %rsi
  leaq (%rsi,%rdi), %r9
  movabsq $11400714819323198485, %rax
  imulq %r9, %rax
  mulq 2352(%r14)
  movq 256(%r14), %r8⸩

/-- `st_mk_pi__probe:` (5 instructions). -/
def b1 : Program := ⸨prog|
st_mk_pi__probe:
  movl (%r8,%rdx,4), %eax
  testl %eax, %eax
  je st_mk_pi__miss
  cmpq %r9, 4(%r15,%rax,4)
  je st_mk_pi__hit⸩

/-- `st_mk_pi__pn:` (7 instructions). -/
def b2 : Program := ⸨prog|
st_mk_pi__pn:
  addq $1, %rdx
  andq 2344(%r14), %rdx
  movl (%r8,%rdx,4), %eax
  testl %eax, %eax
  je st_mk_pi__miss
  cmpq %r9, 4(%r15,%rax,4)
  jne st_mk_pi__pn⸩

/-- `st_mk_pi__hit:` (1 instruction). -/
def b3 : Program := ⸨prog|
st_mk_pi__hit:
  retq⸩

/-- `st_mk_pi__miss:` (28 instructions). -/
def b4 : Program := ⸨prog|
st_mk_pi__miss:
  movl 0(%r15,%rdi,4), %edi
  shrq $32, %rsi
  movl 0(%r15,%rsi,4), %r10d
  movl %edi, %ecx
  orl %r10d, %ecx
  andl $3840, %ecx
  leal -65536(%r10), %r11d
  cmpl $4294836224, %r11d
  cmovael %r10d, %r11d
  cmpl %edi, %r11d
  cmovbl %edi, %r11d
  cmpw %r10w, %di
  cmovbl %r10d, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 7(%rcx,%rdi), %ecx
  movw %cx, %r11w
  subq $1, 280(%r14)
  jb cl_exhausted
  movq 72(%r14), %rax
  cmpq 88(%r14), %rax
  ja cl_exhausted
  addq $3, 72(%r14)
  movl %eax, (%r8,%rdx,4)
  movl %r11d, 0(%r15,%rax,4)
  movq %r9, 4(%r15,%rax,4)
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

end ConLecheX86.F2.Prove.Store.MkPi
