import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Store.MkLam

/-- `st_mk_lam:` (10 instructions): the younger child in `ecx`, the key in `r9`, then the place right behind the younger child. -/
def b0 : Program := ⸨prog|
st_mk_lam:
  movl %edi, %ecx
  cmpl %esi, %ecx
  cmovbl %esi, %ecx
  shlq $32, %rsi
  leaq (%rsi,%rdi), %r9
  leaq 3(%rcx), %rcx
  cmpq 72(%r14), %rcx
  je st_mk_lam__new
  cmpq %r9, 4(%r15,%rcx,4)
  je st_mk_lam__beh⸩

/-- `st_mk_lam__tab:` (4 instructions): the home slot of the key and the table's base. -/
def btab : Program := ⸨prog|
st_mk_lam__tab:
  movabsq $11400714819323198485, %rax
  imulq %r9, %rax
  mulq 2336(%r14)
  movq 192(%r14), %r8⸩

/-- `st_mk_lam__probe:` (5 instructions): the first slot. -/
def bprobe : Program := ⸨prog|
st_mk_lam__probe:
  movl (%r8,%rdx,4), %eax
  testl %eax, %eax
  je st_mk_lam__miss
  cmpq %r9, 4(%r15,%rax,4)
  je st_mk_lam__hit⸩

/-- `st_mk_lam__pn:` (7 instructions): the next slots. -/
def bpn : Program := ⸨prog|
st_mk_lam__pn:
  addq $1, %rdx
  andq 2328(%r14), %rdx
  movl (%r8,%rdx,4), %eax
  testl %eax, %eax
  je st_mk_lam__miss
  cmpq %r9, 4(%r15,%rax,4)
  jne st_mk_lam__pn⸩

/-- `st_mk_lam__hit:` (1 instruction): the slot's handle is in `eax`. -/
def bhit : Program := ⸨prog|
st_mk_lam__hit:
  retq⸩

/-- `st_mk_lam__miss:` (28 instructions): a new node, entered at the empty slot. -/
def bmiss : Program := ⸨prog|
st_mk_lam__miss:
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
  leal 6(%rcx,%rdi), %ecx
  movw %cx, %r11w
  subq $1, 216(%r14)
  jb cl_exhausted
  movq 72(%r14), %rax
  cmpq 88(%r14), %rax
  ja cl_exhausted
  addq $3, 72(%r14)
  movl %eax, (%r8,%rdx,4)
  movl %r11d, 0(%r15,%rax,4)
  movq %r9, 4(%r15,%rax,4)
  retq⸩

/-- `st_mk_lam__beh:` (8 instructions): the tags of the younger child and of the unit behind it. -/
def bbeh : Program := ⸨prog|
st_mk_lam__beh:
  movzbl -12(%r15,%rcx,4), %eax
  subl $5, %eax
  cmpl $2, %eax
  ja st_mk_lam__tab
  cmpb $6, 0(%r15,%rcx,4)
  jne st_mk_lam__tab
  movl %ecx, %eax
  retq⸩

/-- `st_mk_lam__new:` (27 instructions): a new node right behind its younger child, not entered in the table. -/
def bnew : Program := ⸨prog|
st_mk_lam__new:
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
  leal 6(%rcx,%rdi), %ecx
  movw %cx, %r11w
  movq 72(%r14), %rax
  cmpq 88(%r14), %rax
  ja cl_exhausted
  addq $3, 72(%r14)
  movl %r11d, 0(%r15,%rax,4)
  movq %r9, 4(%r15,%rax,4)
  retq⸩

def code : Program := b0 ++ btab ++ bprobe ++ bpn ++ bhit ++ bmiss ++ bbeh ++ bnew

end ConLecheX86.F2.Prove.Store.MkLam
