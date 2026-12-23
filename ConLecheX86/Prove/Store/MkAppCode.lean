import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.Store.MkApp

/-- `st_mk_app:` (9 instructions). -/
def b0 : Program := ⸨prog|
st_mk_app:
  movq %rsi, %rdx
  shlq $32, %rdx
  orq %rdi, %rdx
  movabsq $11400714819323198485, %rax
  imulq %rdx, %rax
  movzbl 144(%r14), %ecx
  shrq %cl, %rax
  andq $-4, %rax
  movq 128(%r14), %r8⸩

/-- `st_mk_app__probe:` (8 instructions). -/
def b1 : Program := ⸨prog|
st_mk_app__probe:
  movl (%r8,%rax), %ecx
  testl %ecx, %ecx
  je st_mk_app__miss
  cmpq %rdx, 8(%r15,%rcx,8)
  je st_mk_app__hit
  addq $4, %rax
  andq 136(%r14), %rax
  jmp st_mk_app__probe⸩

/-- `st_mk_app__hit:` (2 instructions). -/
def b2 : Program := ⸨prog|
st_mk_app__hit:
  movl %ecx, %eax
  retq⸩

/-- `st_mk_app__miss:` (38 instructions). -/
def b3 : Program := ⸨prog|
st_mk_app__miss:
  movq 0(%r15,%rdi,8), %rdi
  movq 0(%r15,%rsi,8), %rsi
  movl %edi, %r11d
  orl %esi, %r11d
  andl $1792, %r11d
  movl %edi, %r9d
  andl $4294901760, %r9d
  movl %esi, %r10d
  andl $4294901760, %r10d
  cmpl %r10d, %r9d
  cmovbl %r10d, %r9d
  orl %r9d, %r11d
  andl $61440, %edi
  andl $61440, %esi
  cmpl %esi, %edi
  cmovbl %esi, %edi
  addl $4096, %edi
  movl $61440, %r9d
  cmpl %r9d, %edi
  cmoval %r9d, %edi
  orl %edi, %r11d
  orl $5, %r11d
  movq 152(%r14), %r9
  cmpq 160(%r14), %r9
  jae cl_exhausted
  movq 72(%r14), %rcx
  leaq 3(%rcx), %r10
  cmpq 80(%r14), %r10
  ja cl_exhausted
  addq $1, %r9
  movq %r9, 152(%r14)
  movq %r10, 72(%r14)
  movl %ecx, (%r8,%rax)
  movq %r11, 0(%r15,%rcx,8)
  movq %rdx, 8(%r15,%rcx,8)
  movq $0, 16(%r15,%rcx,8)
  movl %ecx, %eax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3

end ConLecheX86.Prove.Store.MkApp
