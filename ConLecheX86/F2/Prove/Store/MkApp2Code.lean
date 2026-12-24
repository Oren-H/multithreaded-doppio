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
  movabsq $21474836484, %rax
  imulq %r9, %rax
  mulq 2320(%r14)
  movq 128(%r14), %r8⸩

/-- One look of `st_mk_app`: an empty slot, the key's node, or another node. -/
def bLk : Program := ⸨prog|
  movl (%r8,%rdx,4), %eax
  testl %eax, %eax
  je st_mk_app__miss
  cmpq %r9, 4(%r15,%rax,4)
  je st_mk_app__hit⸩

/-- One slot further. -/
def bNx : Program := ⸨prog|
  addq $1, %rdx
  andq 2304(%r14), %rdx⸩

/-- `st_mk_app__probe:` (27 instructions): the looks at the first place's four slots, written out; then the search behind it. -/
def b1 : Program := ⸨prog|
st_mk_app__probe:
  movl (%r8,%rdx,4), %eax
  testl %eax, %eax
  je st_mk_app__miss
  cmpq %r9, 4(%r15,%rax,4)
  je st_mk_app__hit
  addq $1, %rdx
  andq 2304(%r14), %rdx
  movl (%r8,%rdx,4), %eax
  testl %eax, %eax
  je st_mk_app__miss
  cmpq %r9, 4(%r15,%rax,4)
  je st_mk_app__hit
  addq $1, %rdx
  andq 2304(%r14), %rdx
  movl (%r8,%rdx,4), %eax
  testl %eax, %eax
  je st_mk_app__miss
  cmpq %r9, 4(%r15,%rax,4)
  je st_mk_app__hit
  addq $1, %rdx
  andq 2304(%r14), %rdx
  movl (%r8,%rdx,4), %eax
  testl %eax, %eax
  je st_mk_app__miss
  cmpq %r9, 4(%r15,%rax,4)
  je st_mk_app__hit
  jmp st_app_far⸩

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

/-- `st_mk_app__nbeho:` (9 instructions): the younger child is no application: a lambda or an arrow? No run reaches the last four. -/
def b9 : Program := ⸨prog|
st_mk_app__nbeho:
  movzbl -12(%r15,%rcx,4), %eax
  subl $6, %eax
  cmpl $1, %eax
  ja st_mk_app__ntab
  jmp st_mk_app__nbehk
  movabsq $0, %rax
  movabsq $0, %rax
  xorl %eax, %eax
  xorl %eax, %eax⸩

/-- One slot further and the look there, the compare first. -/
def wLk : Program := ⸨prog|
  addq $1, %rdx
  andq 2304(%r14), %rdx
  movl (%r8,%rdx,4), %eax
  cmpq %r9, 4(%r15,%rax,4)
  je st_mk_app_swk__hit
  testl %eax, %eax
  je st_mk_app_swk__miss⸩

/-- `st_mk_app_swk:` (24 instructions): the caller's look, the looks at the first place's three other slots, written out; then the search behind it. -/
def w0 : Program := ⸨prog|
st_mk_app_swk:
  testl %eax, %eax
  je st_mk_app_swk__miss
  addq $1, %rdx
  andq 2304(%r14), %rdx
  movl (%r8,%rdx,4), %eax
  cmpq %r9, 4(%r15,%rax,4)
  je st_mk_app_swk__hit
  testl %eax, %eax
  je st_mk_app_swk__miss
  addq $1, %rdx
  andq 2304(%r14), %rdx
  movl (%r8,%rdx,4), %eax
  cmpq %r9, 4(%r15,%rax,4)
  je st_mk_app_swk__hit
  testl %eax, %eax
  je st_mk_app_swk__miss
  addq $1, %rdx
  andq 2304(%r14), %rdx
  movl (%r8,%rdx,4), %eax
  cmpq %r9, 4(%r15,%rax,4)
  je st_mk_app_swk__hit
  testl %eax, %eax
  je st_mk_app_swk__miss
  jmp st_app_far⸩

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

/-- `st_mk_app_swk__hit:` (3 instructions): no run reaches the last two. -/
def w4 : Program := ⸨prog|
st_mk_app_swk__hit:
  retq
  movabsq $0, %rax
  xorl %eax, %eax⸩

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

/-! ## `st_app_far` -/

/-- `st_app_far:` (2 instructions): the running key and the count of the places that are left. -/
def f0 : Program := ⸨prog|
st_app_far:
  movq %r9, %r11
  movl $65, %ecx⸩

/-- `st_app_far__place:` (7 instructions): the key's next place, one of the places 1 to 3, in the near range. -/
def fPlace : Program := ⸨prog|
st_app_far__place:
  movabsq $11400714819323198485, %rax
  imulq %rax, %r11
  movq %r11, %rax
  cmpl $63, %ecx
  jb st_app_far__whole
  mulq 144(%r14)
  jmp st_app_far__first⸩

/-- `st_app_far__whole:` (1 instruction): one of the places 4 to 65, in the whole range. -/
def fWhole : Program := ⸨prog|
st_app_far__whole:
  mulq 2320(%r14)⸩

/-- `st_app_far__first:` (6 instructions): the look at the place's first slot. -/
def fFirst : Program := ⸨prog|
st_app_far__first:
  movl $3, %r10d
  movl (%r8,%rdx,4), %eax
  testl %eax, %eax
  je st_app_far__empty
  cmpq %r9, 4(%r15,%rax,4)
  je st_app_far__hit⸩

/-- `st_app_far__near:` (11 instructions): one slot further and the look there, three times; then the next place, 65 of them. -/
def fNear : Program := ⸨prog|
st_app_far__near:
  addq $1, %rdx
  andq 2304(%r14), %rdx
  movl (%r8,%rdx,4), %eax
  testl %eax, %eax
  je st_app_far__empty
  cmpq %r9, 4(%r15,%rax,4)
  je st_app_far__hit
  subl $1, %r10d
  jne st_app_far__near
  subl $1, %ecx
  jne st_app_far__place⸩

/-- `st_app_far__ring:` (7 instructions): behind the last place, slot after slot. -/
def fRing : Program := ⸨prog|
st_app_far__ring:
  addq $1, %rdx
  andq 2304(%r14), %rdx
  movl (%r8,%rdx,4), %eax
  testl %eax, %eax
  je st_app_far__empty
  cmpq %r9, 4(%r15,%rax,4)
  jne st_app_far__ring⸩

/-- `st_app_far__hit:` (1 instruction). -/
def fHit : Program := ⸨prog|
st_app_far__hit:
  retq⸩

/-- `st_app_far__empty:` (1 instruction): the key is not in the table; `st_mk_app_swk` makes the node. -/
def fEmpty : Program := ⸨prog|
st_app_far__empty:
  jmp st_mk_app_swk⸩

/-- `st_mk_app`'s blocks. -/
def code : Program := b0 ++ b2 ++ b1 ++ b6 ++ b5 ++ b7 ++ b8 ++ b9

/-- `st_mk_app_swk`'s blocks. -/
def code_swk : Program := w0 ++ w3 ++ w4

/-- `st_app_far`'s blocks. -/
def code_far : Program := f0 ++ fPlace ++ fWhole ++ fFirst ++ fNear ++ fRing ++ fHit ++ fEmpty

/-- `st_mk_app_new`'s block. -/
def code_new : Program := n0

end ConLecheX86.F2.Prove.Store.MkApp
