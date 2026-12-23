import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Store.MkApp

/-- `st_mk_app:` (10 instructions): the younger child in `ecx`, the key in `r9`, then the place right behind the younger child. -/
def b0 : Program := ⸨prog|
st_mk_app:
  movl %edi, %ecx
  cmpl %esi, %ecx
  cmovbl %esi, %ecx
  shlq $32, %rsi
  leaq (%rsi,%rdi), %r9
  leaq 3(%rcx), %rcx
  cmpq 72(%r14), %rcx
  je st_mk_app_new
  cmpq %r9, 4(%r15,%rcx,4)
  je st_mk_app__nbeh⸩

/-- `st_mk_app__ntab:` (4 instructions). -/
def b2 : Program := ⸨prog|
st_mk_app__ntab:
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

/-- `st_mk_app__nbeh:` (2 instructions): the key matched behind the younger child; the two tags decide, an application first. -/
def b7 : Program := ⸨prog|
st_mk_app__nbeh:
  cmpb $5, -12(%r15,%rcx,4)
  jne st_mk_app__nbeho⸩

/-- `st_mk_app__nbehk:` (4 instructions): the younger child has 3 units. -/
def b8 : Program := ⸨prog|
st_mk_app__nbehk:
  cmpb $5, 0(%r15,%rcx,4)
  jne st_mk_app__ntab
  movl %ecx, %eax
  retq⸩

/-- `st_mk_app__nbeho:` (5 instructions): the younger child is no application: a lambda or an arrow? -/
def b9 : Program := ⸨prog|
st_mk_app__nbeho:
  movzbl -12(%r15,%rcx,4), %eax
  subl $6, %eax
  cmpl $1, %eax
  ja st_mk_app__ntab
  jmp st_mk_app__nbehk⸩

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

/-- `st_mk_app_new:` (26 instructions): the miss block without a slot. -/
def n0 : Program := ⸨prog|
st_mk_app_new:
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
  movq 72(%r14), %rax
  cmpq 88(%r14), %rax
  ja cl_exhausted
  addq $3, 72(%r14)
  movl %r11d, 0(%r15,%rax,4)
  movq %r9, 4(%r15,%rax,4)
  retq⸩

/-- `st_mk_app`'s blocks. -/
def code : Program := b0 ++ b2 ++ b1 ++ b3 ++ b4 ++ b6 ++ b5 ++ b7 ++ b8 ++ b9

/-- `st_mk_app_swk`'s blocks. -/
def code_swk : Program := w0 ++ w1 ++ w2 ++ w3 ++ w4

/-- `st_mk_app_new`'s block. -/
def code_new : Program := n0

end ConLecheX86.F2.Prove.Store.MkApp
