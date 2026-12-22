import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Store.MkApp

/-- `st_mk_app:` (6 instructions). -/
def b0 : Program := ⸨prog|
st_mk_app:
  shlq $32, %rsi
  leaq (%rsi,%rdi), %r9
  movabsq $11400714819323198485, %rax
  imulq %r9, %rax
  mulq 2320(%r14)
  movq 128(%r14), %r8⸩

/-- `st_mk_app__probe:` (5 instructions). -/
def b1 : Program := ⸨prog|
st_mk_app__probe:
  movl (%r8,%rdx,4), %eax
  testl %eax, %eax
  je st_mk_app__miss
  cmpq %r9, 4(%r15,%rax,4)
  je st_mk_app__hit⸩

/-- `st_mk_app__step:` (3 instructions). -/
def b3 : Program := ⸨prog|
st_mk_app__step:
  addq $1, %rdx
  andq 2304(%r14), %rdx
  movl (%r8,%rdx,4), %eax⸩

/-- `st_mk_app__pe:` (4 instructions). -/
def b4 : Program := ⸨prog|
st_mk_app__pe:
  testl %eax, %eax
  je st_mk_app__miss
  cmpq %r9, 4(%r15,%rax,4)
  jne st_mk_app__step⸩

/-- `st_mk_app__hit:` (1 instructions). -/
def b6 : Program := ⸨prog|
st_mk_app__hit:
  retq⸩

/-- `st_mk_app__miss:` (26 instructions). -/
def b5 : Program := ⸨prog|
st_mk_app__miss:
  movl 0(%r15,%rdi,4), %edi
  shrq $32, %rsi
  movl 0(%r15,%rsi,4), %r10d
  movl %edi, %ecx
  orl %r10d, %ecx
  andl $3840, %ecx
  movl %edi, %r11d
  cmpl %r10d, %edi
  cmovbl %r10d, %r11d
  cmpw %r10w, %di
  cmovbl %r10d, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 5(%rcx,%rdi), %ecx
  movw %cx, %r11w
  subq $1, 152(%r14)
  jb cl_exhausted
  movq 72(%r14), %rax
  cmpq 88(%r14), %rax
  ja cl_exhausted
  addq $3, 72(%r14)
  movl %eax, (%r8,%rdx,4)
  movl %r11d, 0(%r15,%rax,4)
  movq %r9, 4(%r15,%rax,4)
  retq⸩

/-- `st_mk_app_swk:` (2 instructions). -/
def w0 : Program := ⸨prog|
st_mk_app_swk:
  testl %eax, %eax
  je st_mk_app_swk__miss⸩

/-- `st_mk_app_swk__step:` (5 instructions). -/
def w1 : Program := ⸨prog|
st_mk_app_swk__step:
  addq $1, %rdx
  andq 2304(%r14), %rdx
  movl (%r8,%rdx,4), %eax
  cmpq %r9, 4(%r15,%rax,4)
  je st_mk_app_swk__hit⸩

/-- `st_mk_app_swk__pe:` (2 instructions). -/
def w2 : Program := ⸨prog|
st_mk_app_swk__pe:
  testl %eax, %eax
  jne st_mk_app_swk__step⸩

/-- `st_mk_app_swk__miss:` (27 instructions). -/
def w3 : Program := ⸨prog|
st_mk_app_swk__miss:
  movl %r9d, %esi
  movq %r9, %rdi
  shrq $32, %rdi
  movl 0(%r15,%rsi,4), %esi
  movl 0(%r15,%rdi,4), %r10d
  movl %esi, %ecx
  orl %r10d, %ecx
  andl $3840, %ecx
  movl %esi, %r11d
  cmpl %r10d, %esi
  cmovbl %r10d, %r11d
  cmpw %r10w, %si
  cmovbl %r10d, %esi
  andl $61440, %esi
  addw $4096, %si
  cmovbl 2360(%r14), %esi
  leal 5(%rcx,%rsi), %ecx
  movw %cx, %r11w
  subq $1, 152(%r14)
  jb cl_exhausted
  movq 72(%r14), %rax
  cmpq 88(%r14), %rax
  ja cl_exhausted
  addq $3, 72(%r14)
  movl %eax, (%r8,%rdx,4)
  movl %r11d, 0(%r15,%rax,4)
  movq %r9, 4(%r15,%rax,4)⸩

/-- `st_mk_app_swk__hit:` (1 instructions). -/
def w4 : Program := ⸨prog|
st_mk_app_swk__hit:
  retq⸩

/-- `st_mk_app`'s blocks. -/
def code : Program := b0 ++ b1 ++ b3 ++ b4 ++ b6 ++ b5

/-- `st_mk_app_swk`'s blocks. -/
def code_swk : Program := w0 ++ w1 ++ w2 ++ w3 ++ w4

end ConLecheX86.F2.Prove.Store.MkApp
