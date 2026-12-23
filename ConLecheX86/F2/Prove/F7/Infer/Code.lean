import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.InferE
open_if_ns ConLecheX86.Prove.F7.InferE ConLecheX86.Prove.F7 ConLecheX86.Prove

/-- `infer:` (13 instructions). -/
def b0 : Program := ⸨prog|
infer:
  subq $1, 64(%r14)
  jb cl_exhausted
  movzbl 1240(%r14), %eax
  orl %esi, %eax
  jne infer__gslow
  movzbl 0(%r15,%rdi,4), %eax
  subl $5, %eax
  cmpl $2, %eax
  jbe infer__t1m
  movl 16(%r15,%rdi,4), %eax
  testl %eax, %eax
  je infer__gmiss
  retq⸩

/-- `infer__t1m:` (6 instructions). -/
def b1 : Program := ⸨prog|
infer__t1m:
  movabsq $11400714819323198485, %rax
  imulq %rdi, %rax
  movzbl 1552(%r14), %ecx
  shrq %cl, %rax
  andq $-8, %rax
  movq 1536(%r14), %rcx⸩

/-- `infer__probe:` (8 instructions). -/
def b2 : Program := ⸨prog|
infer__probe:
  movq (%rcx,%rax), %r8
  testq %r8, %r8
  je infer__gmiss
  cmpl %edi, %r8d
  je infer__t1hit
  addq $8, %rax
  andq 1544(%r14), %rax
  jmp infer__probe⸩

/-- `infer__t1hit:` (4 instructions). -/
def b3 : Program := ⸨prog|
infer__t1hit:
  movq %r8, %rax
  shrq $32, %rax
  je infer__gmiss
  retq⸩

/-- `infer__gmiss:` (2 instructions). -/
def b3g : Program := ⸨prog|
infer__gmiss:
  cmpq 56(%r14), %rsp
  jb cl_exhausted⸩

/-- `infer__miss:` (16 instructions). -/
def b4 : Program := ⸨prog|
infer__miss:
  cmpq $0, 536(%r14)
  jne infer__slow
  pushq %rbx
  movl %edi, %ebx
  callq infer_body
  cmpb $0, 1240(%r14)
  jne infer__putc
  testl $1024, 0(%r15,%rbx,4)
  jne infer__putc
  movzbl 0(%r15,%rbx,4), %ecx
  subl $5, %ecx
  cmpl $2, %ecx
  jbe infer__pt1m
  movl %eax, 16(%r15,%rbx,4)
  popq %rbx
  retq⸩

/-- `infer__pt1m:` (6 instructions). -/
def b4p0 : Program := ⸨prog|
infer__pt1m:
  movabsq $11400714819323198485, %rdx
  imulq %rbx, %rdx
  movzbl 1552(%r14), %ecx
  shrq %cl, %rdx
  andq $-8, %rdx
  movq 1536(%r14), %r8⸩

/-- `infer__pprobe:` (8 instructions). -/
def b4p1 : Program := ⸨prog|
infer__pprobe:
  movq (%r8,%rdx), %rcx
  testq %rcx, %rcx
  je infer__pnew
  cmpl %ebx, %ecx
  je infer__pstore
  addq $8, %rdx
  andq 1544(%r14), %rdx
  jmp infer__pprobe⸩

/-- `infer__pnew:` (5 instructions). -/
def b4p2 : Program := ⸨prog|
infer__pnew:
  movq 1560(%r14), %rcx
  cmpq 1568(%r14), %rcx
  jae infer__pdone
  addq $1, %rcx
  movq %rcx, 1560(%r14)⸩

/-- `infer__pstore:` (4 instructions). -/
def b4p3 : Program := ⸨prog|
infer__pstore:
  movl %eax, %ecx
  shlq $32, %rcx
  orq %rbx, %rcx
  movq %rcx, (%r8,%rdx)⸩

/-- `infer__pdone:` (2 instructions). -/
def b4p4 : Program := ⸨prog|
infer__pdone:
  popq %rbx
  retq⸩

/-- `infer__putc:` (7 instructions). -/
def b4c : Program := ⸨prog|
infer__putc:
  movl %ebx, %edi
  movl %eax, %esi
  movl %eax, %ebx
  callq kr_type_put
  movl %ebx, %eax
  popq %rbx
  retq⸩

/-- `infer__bcall:` (6 instructions). -/
def b5 : Program := ⸨prog|
infer__bcall:
  callq infer_body
  movl %eax, %ebp
  movl %ebx, %edi
  movl %eax, %esi
  callq kr_type_put
  movl %ebp, %eax⸩

/-- `infer__out:` (4 instructions). -/
def b6 : Program := ⸨prog|
infer__out:
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `infer__gslow:` (2 instructions). -/
def b6g : Program := ⸨prog|
infer__gslow:
  cmpq 56(%r14), %rsp
  jb cl_exhausted⸩

/-- `infer__slow:` (14 instructions). -/
def b7 : Program := ⸨prog|
infer__slow:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movl %edi, %ebx
  movq %rdx, %r12
  testl %esi, %esi
  jne infer__io
  callq kr_type_get
  testl %eax, %eax
  jne infer__out
  movl %ebx, %edi
  xorl %esi, %esi
  movq %r12, %rdx
  jmp infer__bcall⸩

/-- `infer__io:` (15 instructions). -/
def b8 : Program := ⸨prog|
infer__io:
  movl $1, %esi
  callq kr_x_get
  testl %eax, %eax
  jne infer__out
  movl %ebx, %edi
  movl $1, %esi
  movq %r12, %rdx
  callq infer_body
  movl %eax, %ebp
  movl %ebx, %edi
  movl $1, %esi
  movl %eax, %edx
  callq kr_x_put
  movl %ebp, %eax
  jmp infer__out⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b3g ++ b4 ++ b4p0 ++ b4p1 ++ b4p2 ++ b4p3 ++ b4p4 ++ b4c ++ b5 ++ b6 ++
  b6g ++ b7 ++ b8

end ConLecheX86.F2.Prove.F7.InferE

namespace ConLecheX86.F2.Prove.F7.InferNio

/-- `infer_nio:` (12 instructions). -/
def b0 : Program := ⸨prog|
infer_nio:
  subq $1, 64(%r14)
  jb cl_exhausted
  cmpb $0, 1240(%r14)
  jne infer_nio__slow
  movzbl 0(%r15,%rdi,4), %eax
  subl $5, %eax
  cmpl $2, %eax
  jbe infer_nio__t1m
  movl 16(%r15,%rdi,4), %eax
  testl %eax, %eax
  je infer_nio__miss
  retq⸩

/-- `infer_nio__t1m:` (6 instructions). -/
def b1 : Program := ⸨prog|
infer_nio__t1m:
  movabsq $11400714819323198485, %rax
  imulq %rdi, %rax
  movzbl 1552(%r14), %ecx
  shrq %cl, %rax
  andq $-8, %rax
  movq 1536(%r14), %rcx⸩

/-- `infer_nio__probe:` (8 instructions). -/
def b2 : Program := ⸨prog|
infer_nio__probe:
  movq (%rcx,%rax), %r8
  cmpl %edi, %r8d
  je infer_nio__t1hit
  testq %r8, %r8
  je infer_nio__miss
  addq $8, %rax
  andq 1544(%r14), %rax
  jmp infer_nio__probe⸩

/-- `infer_nio__t1hit:` (4 instructions). -/
def b3 : Program := ⸨prog|
infer_nio__t1hit:
  movq %r8, %rax
  shrq $32, %rax
  je infer_nio__miss
  retq⸩

/-- `infer_nio__miss:` (4 instructions). -/
def b4 : Program := ⸨prog|
infer_nio__miss:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  xorl %esi, %esi
  jmp infer__miss⸩

/-- `infer_nio__slow:` (4 instructions). -/
def b5 : Program := ⸨prog|
infer_nio__slow:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  xorl %esi, %esi
  jmp infer__slow⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5

end ConLecheX86.F2.Prove.F7.InferNio

namespace ConLecheX86.F2.Prove.F7.InferNioM

/-- `infer_nio_m:` (4 instructions): `infer_nio__miss`'s code as a function of its own. -/
def b0 : Program := ⸨prog|
infer_nio_m:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  xorl %esi, %esi
  jmp infer__miss⸩

def code : Program := b0

end ConLecheX86.F2.Prove.F7.InferNioM

namespace ConLecheX86.F2.Prove.F7.InferBody
open_if_ns ConLecheX86.Prove.F7.InferBody ConLecheX86.Prove.F7 ConLecheX86.Prove

/-- `infer_body:` (34 instructions). -/
def b0 : Program := ⸨prog|
infer_body:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $56, %rsp
  movl %edi, %ebx
  movq %rdx, %r12
  movl %esi, %r13d
  movzbl 0(%r15,%rbx,4), %eax
  cmpl $5, %eax
  je infer_body__app
  cmpl $4, %eax
  je infer_body__const
  cmpl $3, %eax
  je infer_body__sort
  cmpl $2, %eax
  je infer_body__fvar
  cmpl $7, %eax
  je infer_body__pi
  cmpl $6, %eax
  je infer_body__lam
  cmpl $8, %eax
  je infer_body__let
  cmpl $11, %eax
  je infer_body__proj
  cmpl $9, %eax
  je infer_body__natlit
  cmpl $10, %eax
  je infer_body__strlit
  cmpl $1, %eax
  je cl_decline
  jmp cl_exhausted⸩

/-- `infer_body__ret:` (6 instructions). -/
def b1 : Program := ⸨prog|
infer_body__ret:
  addq $56, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `infer_body__sort:` (5 instructions). -/
def b2 : Program := ⸨prog|
infer_body__sort:
  movl 8(%r15,%rbx,4), %edi
  callq st_mk_lsucc
  movl %eax, %edi
  callq st_mk_sort
  jmp infer_body__ret⸩

/-- `infer_body__fvar:` (5 instructions). -/
def b3 : Program := ⸨prog|
infer_body__fvar:
  movl 8(%r15,%rbx,4), %eax
  cmpq %r12, %rax
  jae cl_reject
  movl 12(%r15,%rbx,4), %eax
  jmp infer_body__ret⸩

/-- `infer_body__const:` (12 instructions). -/
def b4 : Program := ⸨prog|
infer_body__const:
  movl 8(%r15,%rbx,4), %edi
  callq env_find
  testq %rax, %rax
  je infer_body__unknown
  movl 12(%rax), %ecx
  movl (%rdx,%rcx,8), %ecx
  movl 12(%r15,%rbx,4), %esi
  cmpq 8(%r15,%rsi,4), %rcx
  jne cl_reject
  movl %ebx, %edi
  callq const_ty_at
  jmp infer_body__ret⸩

/-- `infer_body__unknown:` (4 instructions). -/
def b5 : Program := ⸨prog|
infer_body__unknown:
  movl 8(%r15,%rbx,4), %edi
  cmpl 8288(%r14), %edi
  je cl_decline
  jmp cl_reject⸩

/-- `infer_body__natlit:` (10 instructions). -/
def b6 : Program := ⸨prog|
infer_body__natlit:
  movl $1, %edi
  callq lit_ok
  testl %eax, %eax
  je cl_reject
  testl $2048, 0(%r15,%rbx,4)
  je infer_body__natres
  movq 32(%r15,%rbx,4), %rax
  shlq $3, %rax
  cmpq $134217728, %rax
  ja cl_reject⸩

/-- `infer_body__natres:` (2 instructions). -/
def b7 : Program := ⸨prog|
infer_body__natres:
  movl 8468(%r14), %eax
  jmp infer_body__ret⸩

/-- `infer_body__strlit:` (3 instructions). -/
def b8 : Program := ⸨prog|
infer_body__strlit:
  movq %rbx, %rdi
  callq lit_type
  jmp infer_body__ret⸩

/-- `infer_body__let:` (25 instructions). -/
def b9 : Program := ⸨prog|
infer_body__let:
  testl %r13d, %r13d
  jne infer_body__let_io
  movl 8(%r15,%rbx,4), %edi
  xorl %esi, %esi
  movq %r12, %rdx
  callq infer
  movl %eax, %edi
  movq %r12, %rsi
  callq whnf
  movzbl 0(%r15,%rax,4), %eax
  cmpl $3, %eax
  jne cl_reject
  movl 12(%r15,%rbx,4), %edi
  xorl %esi, %esi
  movq %r12, %rdx
  callq infer
  movl %eax, %edi
  movl 8(%r15,%rbx,4), %esi
  movq %r12, %rdx
  callq defeq
  testl %eax, %eax
  je cl_reject
  movl 24(%r15,%rbx,4), %ecx
  cmpb $8, 0(%r15,%rcx,4)
  je infer_body__lets⸩

/-- `infer_body__let_io:` (9 instructions). -/
def b10 : Program := ⸨prog|
infer_body__let_io:
  movl 24(%r15,%rbx,4), %edi
  movl 12(%r15,%rbx,4), %esi
  xorl %edx, %edx
  callq inst1_m
  movl %eax, %edi
  movl %r13d, %esi
  movq %r12, %rdx
  callq infer
  jmp infer_body__ret⸩

/-- `infer_body__lets:` (1 instructions). -/
def b10n : Program := ⸨prog|
infer_body__lets:
  movl $1, %eax⸩

/-- `infer_body__lets_count:` (7 instructions). -/
def b10c : Program := ⸨prog|
infer_body__lets_count:
  cmpq $16777216, %rax
  ja infer_body__lets_counted
  cmpb $8, 0(%r15,%rcx,4)
  jne infer_body__lets_counted
  movl 24(%r15,%rcx,4), %ecx
  addq $1, %rax
  jmp infer_body__lets_count⸩

/-- `infer_body__lets_counted:` (15 instructions). -/
def b10d : Program := ⸨prog|
infer_body__lets_counted:
  leaq 47(,%rax,4), %rcx
  andq $-16, %rcx
  movq %rsp, %rdx
  subq 56(%r14), %rdx
  jb cl_exhausted
  cmpq %rcx, %rdx
  jb cl_exhausted
  subq %rcx, %rsp
  leaq 32(%rsp), %rbp
  movq %rcx, -32(%rbp)
  movq %rax, -24(%rbp)
  movl 12(%r15,%rbx,4), %eax
  movl %eax, 0(%rbp)
  movl 24(%r15,%rbx,4), %ebx
  movl $1, %r13d⸩

/-- `infer_body__lets_loop:` (37 instructions). -/
def b10l : Program := ⸨prog|
infer_body__lets_loop:
  cmpq -24(%rbp), %r13
  jae infer_body__lets_leaf
  movl 8(%r15,%rbx,4), %edi
  leaq (%rbp,%r13,4), %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_m
  movq %rax, -16(%rbp)
  movl %eax, %edi
  xorl %esi, %esi
  movq %r12, %rdx
  callq infer
  movl %eax, %edi
  movq %r12, %rsi
  callq whnf
  movzbl 0(%r15,%rax,4), %eax
  cmpl $3, %eax
  jne cl_reject
  movl 12(%r15,%rbx,4), %edi
  leaq (%rbp,%r13,4), %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_m
  movl %eax, (%rbp,%r13,4)
  movl %eax, %edi
  xorl %esi, %esi
  movq %r12, %rdx
  callq infer
  movl %eax, %edi
  movq -16(%rbp), %rsi
  movq %r12, %rdx
  callq defeq
  testl %eax, %eax
  je cl_reject
  movl 24(%r15,%rbx,4), %ebx
  addq $1, %r13
  jmp infer_body__lets_loop⸩

/-- `infer_body__lets_leaf:` (12 instructions). -/
def b10f : Program := ⸨prog|
infer_body__lets_leaf:
  movl %ebx, %edi
  leaq (%rbp,%r13,4), %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_m
  movl %eax, %edi
  xorl %esi, %esi
  movq %r12, %rdx
  callq infer
  movq -32(%rbp), %rcx
  addq %rcx, %rsp
  jmp infer_body__ret⸩

/-- `infer_body__pi:` (3 instructions). -/
def b11 : Program := ⸨prog|
infer_body__pi:
  testl %r13d, %r13d
  jne infer_body__pi_io
  jmp infer_body__binders⸩

/-- `infer_body__lam:` (5 instructions): the wanted type `P` (the upper half of `rsi`, `0` for none) is kept at `24(%rsp)`. -/
def b12 : Program := ⸨prog|
infer_body__lam:
  testl %r13d, %r13d
  jne infer_body__lam_io
  shrq $32, %rsi
  movq %rsi, 24(%rsp)
  jmp infer_body__binders⸩

/-- `infer_body__pi_io:` (35 instructions). -/
def b13 : Program := ⸨prog|
infer_body__pi_io:
  movl 4(%r15,%rbx,4), %edi
  movl $1, %esi
  movq %r12, %rdx
  callq infer
  movl %eax, %edi
  movq %r12, %rsi
  callq whnf
  movzbl 0(%r15,%rax,4), %ecx
  cmpl $3, %ecx
  jne cl_reject
  movl 8(%r15,%rax,4), %eax
  movq %rax, 0(%rsp)
  movq %r12, %rdi
  movl 4(%r15,%rbx,4), %esi
  callq st_mk_fvar
  movl 8(%r15,%rbx,4), %edi
  movl %eax, %esi
  xorl %edx, %edx
  callq inst1_m
  movl %eax, %edi
  movl $1, %esi
  leaq 1(%r12), %rdx
  callq infer
  movl %eax, %edi
  leaq 1(%r12), %rsi
  callq whnf
  movzbl 0(%r15,%rax,4), %ecx
  cmpl $3, %ecx
  jne cl_reject
  movq 0(%rsp), %rdi
  movl 8(%r15,%rax,4), %esi
  callq st_mk_limax
  movl %eax, %edi
  callq st_mk_sort
  jmp infer_body__ret⸩

/-- `infer_body__lam_io:` (19 instructions). -/
def b14 : Program := ⸨prog|
infer_body__lam_io:
  movq %r12, %rdi
  movl 4(%r15,%rbx,4), %esi
  callq st_mk_fvar
  movl 8(%r15,%rbx,4), %edi
  movl %eax, %esi
  xorl %edx, %edx
  callq inst1_m
  movl %eax, %edi
  movl $1, %esi
  leaq 1(%r12), %rdx
  callq infer
  movl %eax, %edi
  movq %r12, %rsi
  xorl %edx, %edx
  callq abs1
  movl 4(%r15,%rbx,4), %edi
  movl %eax, %esi
  callq st_mk_pi
  jmp infer_body__ret⸩

/-- `infer_body__binders:` (20 instructions). -/
def b15 : Program := ⸨prog|
infer_body__binders:
  movq %rax, 0(%rsp)
  movl 4(%r15,%rbx,4), %edi
  xorl %esi, %esi
  movq %r12, %rdx
  callq infer
  movl %eax, %edi
  movq %r12, %rsi
  callq whnf
  movzbl 0(%r15,%rax,4), %ecx
  cmpl $3, %ecx
  jne cl_reject
  movl 8(%r15,%rax,4), %eax
  movq %rax, 8(%rsp)
  movq %r12, %rdi
  movl 4(%r15,%rbx,4), %esi
  callq st_mk_fvar
  movq %rax, 16(%rsp)
  movq 0(%rsp), %rdx
  movl $1, %eax
  movl 8(%r15,%rbx,4), %ecx⸩

/-- `infer_body__bcount:` (8 instructions). -/
def b16 : Program := ⸨prog|
infer_body__bcount:
  cmpq $16777216, %rax
  ja infer_body__bcounted
  movzbl 0(%r15,%rcx,4), %r8d
  cmpl %edx, %r8d
  jne infer_body__bcounted
  movl 8(%r15,%rcx,4), %ecx
  addq $1, %rax
  jmp infer_body__bcount⸩

/-- `infer_body__bcounted:` (25 instructions). -/
def b17 : Program := ⸨prog|
infer_body__bcounted:
  leaq 63(,%rax,8), %rcx
  andq $-16, %rcx
  movq %rax, %r11
  movq 8(%rsp), %r9
  movq 16(%rsp), %r10
  movq 24(%rsp), %rdi
  movq %rsp, %rax
  subq 56(%r14), %rax
  jb cl_exhausted
  cmpq %rcx, %rax
  jb cl_exhausted
  subq %rcx, %rsp
  leaq 48(%rsp), %rbp
  movq %rdi, -8(%rbp)
  movq %rcx, -48(%rbp)
  movq %r11, -40(%rbp)
  movq %rdx, -32(%rbp)
  movl %r10d, 0(%rbp)
  leaq (%rbp,%r11,4), %r11
  movl 4(%r15,%rbx,4), %r8d
  cmpl $7, %edx
  cmovel %r9d, %r8d
  movl %r8d, (%r11)
  movl 8(%r15,%rbx,4), %ebx
  movl $1, %r13d⸩

/-- `infer_body__bloop:` (33 instructions). -/
def b18 : Program := ⸨prog|
infer_body__bloop:
  cmpq -40(%rbp), %r13
  jae infer_body__bleaf
  movl 4(%r15,%rbx,4), %edi
  leaq (%rbp,%r13,4), %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_m
  movq %rax, -24(%rbp)
  movl %eax, %edi
  xorl %esi, %esi
  leaq (%r12,%r13), %rdx
  callq infer
  movl %eax, %edi
  leaq (%r12,%r13), %rsi
  callq whnf
  movzbl 0(%r15,%rax,4), %ecx
  cmpl $3, %ecx
  jne cl_reject
  movl 8(%r15,%rax,4), %eax
  movq %rax, -16(%rbp)
  leaq (%r12,%r13), %rdi
  movq -24(%rbp), %rsi
  callq st_mk_fvar
  movl %eax, (%rbp,%r13,4)
  movq -40(%rbp), %rcx
  leaq (%rbp,%rcx,4), %rcx
  movl 4(%r15,%rbx,4), %edx
  cmpq $7, -32(%rbp)
  cmoveq -16(%rbp), %rdx
  movl %edx, (%rcx,%r13,4)
  movl 8(%r15,%rbx,4), %ebx
  addq $1, %r13
  jmp infer_body__bloop⸩

/-- `infer_body__bleaf:` (14 instructions). -/
def b19 : Program := ⸨prog|
infer_body__bleaf:
  movl %ebx, %edi
  leaq (%rbp,%r13,4), %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_m
  movl %eax, %edi
  xorl %esi, %esi
  leaq (%r12,%r13), %rdx
  callq infer
  cmpq $7, -32(%rbp)
  je infer_body__pileaf
  movq -8(%rbp), %rdi
  testq %rdi, %rdi
  jne infer_body__lwant⸩

/-- `infer_body__lclose:` (6 instructions). -/
def b19c : Program := ⸨prog|
infer_body__lclose:
  movl %eax, %edi
  movq %r12, %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq abs_range
  movl %eax, %ebx⸩

/-- `infer_body__lout:` (12 instructions). -/
def b20 : Program := ⸨prog|
infer_body__lout:
  subq $1, %r13
  jb infer_body__bdone
  movq -40(%rbp), %rcx
  leaq (%rbp,%rcx,4), %rcx
  movl (%rcx,%r13,4), %edi
  testl $256, 0(%r15,%rdi,4)
  jne infer_body__lslow
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  je infer_body__lslow
  cmpq %r13, %rax
  jbe infer_body__lmk⸩

/-- `infer_body__lslow:` (7 instructions). -/
def b21 : Program := ⸨prog|
infer_body__lslow:
  movl (%rbp,%r13,4), %edi
  movl 12(%r15,%rdi,4), %edi
  movq %r12, %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq abs_range
  movl %eax, %edi⸩

/-- `infer_body__lmk:` (4 instructions). -/
def b22 : Program := ⸨prog|
infer_body__lmk:
  movl %ebx, %esi
  callq st_mk_pi
  movl %eax, %ebx
  jmp infer_body__lout⸩

/-- `infer_body__lwant:` (7 instructions): the wanted type `P` in `rdi` and the body's type in `rax` are closed, else the
old way; the binders' types at `rcx`. -/
def b22w : Program := ⸨prog|
infer_body__lwant:
  cmpw $0, 2(%r15,%rdi,4)
  jne infer_body__lclose
  cmpw $0, 2(%r15,%rax,4)
  jne infer_body__lclose
  movq -40(%rbp), %rcx
  leaq (%rbp,%rcx,4), %rcx
  xorl %edx, %edx⸩

/-- `infer_body__lwl:` (20 instructions): the walk over `P`'s arrows, then the body's type against the arrow's. -/
def b22l : Program := ⸨prog|
infer_body__lwl:
  cmpb $7, 0(%r15,%rdi,4)
  jne infer_body__lclose
  movl 4(%r15,%rdi,4), %r8d
  cmpl %r8d, (%rcx,%rdx,4)
  jne infer_body__lclose
  movl 8(%r15,%rdi,4), %edi
  addq $1, %rdx
  cmpq %r13, %rdx
  jb infer_body__lwl
  movq %rax, -24(%rbp)
  movq %rdi, -16(%rbp)
  cmpb $240, 1(%r15,%rdi,4)
  jae infer_body__lwbuild
  leaq (%rbp,%r13,4), %r10
  movq %r13, %r11
  movl %eax, %esi
  xorl %edx, %edx
  callq dom_match_go0
  testl %eax, %eax
  je infer_body__lwbuild⸩

/-- `infer_body__lwsame:` (2 instructions): the lambda's type is `P`. -/
def b22s : Program := ⸨prog|
infer_body__lwsame:
  movq -8(%rbp), %rbx
  jmp infer_body__bdone⸩

/-- `infer_body__lwyes:` (4 instructions): the lambda's type is accepted as `P` (bit 32 of the answer). -/
def b22y : Program := ⸨prog|
infer_body__lwyes:
  movl $1, %ebx
  shlq $32, %rbx
  orq -8(%rbp), %rbx
  jmp infer_body__bdone⸩

/-- `infer_body__lwbuild:` (15 instructions): the arrow's body under the variables is built and compared. -/
def b22b : Program := ⸨prog|
infer_body__lwbuild:
  movq -16(%rbp), %rdi
  leaq (%rbp,%r13,4), %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_m
  movl %eax, %esi
  movq -24(%rbp), %rdi
  cmpl %esi, %edi
  je infer_body__lwsame
  leaq (%r12,%r13), %rdx
  callq defeq
  testl %eax, %eax
  jne infer_body__lwyes
  movq -24(%rbp), %rax
  jmp infer_body__lclose⸩

/-- `infer_body__pileaf:` (7 instructions). -/
def b23 : Program := ⸨prog|
infer_body__pileaf:
  movl %eax, %edi
  leaq (%r12,%r13), %rsi
  callq whnf
  movzbl 0(%r15,%rax,4), %ecx
  cmpl $3, %ecx
  jne cl_reject
  movl 8(%r15,%rax,4), %ebx⸩

/-- `infer_body__pout:` (9 instructions). -/
def b24 : Program := ⸨prog|
infer_body__pout:
  subq $1, %r13
  jb infer_body__psort
  movq -40(%rbp), %rcx
  leaq (%rbp,%rcx,4), %rcx
  movl (%rcx,%r13,4), %edi
  movl %ebx, %esi
  callq st_mk_limax
  movl %eax, %ebx
  jmp infer_body__pout⸩

/-- `infer_body__psort:` (3 instructions). -/
def b25 : Program := ⸨prog|
infer_body__psort:
  movl %ebx, %edi
  callq st_mk_sort
  movl %eax, %ebx⸩

/-- `infer_body__bdone:` (4 instructions). -/
def b26 : Program := ⸨prog|
infer_body__bdone:
  movq %rbx, %rax
  movq -48(%rbp), %rcx
  addq %rcx, %rsp
  jmp infer_body__ret⸩

/-- `infer_body__app:` (2 instructions). -/
def b27 : Program := ⸨prog|
infer_body__app:
  movq %rsp, %r9
  movl %ebx, %edi⸩

/-- `infer_body__sp:` (26 instructions). -/
def b27s : Program := ⸨prog|
infer_body__sp:
  leaq -16(%rsp), %rax
  cmpq 56(%r14), %rax
  jb cl_exhausted
  subq $16, %rsp
  movl 8(%r15,%rdi,4), %eax
  movl 4(%r15,%rdi,4), %edi
  movl %eax, 12(%rsp)
  cmpb $5, 0(%r15,%rdi,4)
  jne infer_body__sp1
  movl 8(%r15,%rdi,4), %eax
  movl 4(%r15,%rdi,4), %edi
  movl %eax, 8(%rsp)
  cmpb $5, 0(%r15,%rdi,4)
  jne infer_body__sp2
  movl 8(%r15,%rdi,4), %eax
  movl 4(%r15,%rdi,4), %edi
  movl %eax, 4(%rsp)
  cmpb $5, 0(%r15,%rdi,4)
  jne infer_body__sp3
  movl 8(%r15,%rdi,4), %eax
  movl 4(%r15,%rdi,4), %edi
  movl %eax, 0(%rsp)
  cmpb $5, 0(%r15,%rdi,4)
  je infer_body__sp
  movq %rsp, %rsi
  jmp infer_body__spd⸩

/-- `infer_body__sp3:` (2 instructions). -/
def b27t3 : Program := ⸨prog|
infer_body__sp3:
  leaq 4(%rsp), %rsi
  jmp infer_body__spd⸩

/-- `infer_body__sp2:` (2 instructions). -/
def b27t2 : Program := ⸨prog|
infer_body__sp2:
  leaq 8(%rsp), %rsi
  jmp infer_body__spd⸩

/-- `infer_body__sp1:` (1 instruction). -/
def b27t1 : Program := ⸨prog|
infer_body__sp1:
  leaq 12(%rsp), %rsi⸩

/-- `infer_body__spd:` (25 instructions). -/
def b27k : Program := ⸨prog|
infer_body__spd:
  leaq -48(%rsp), %rax
  cmpq 56(%r14), %rax
  jb cl_exhausted
  subq $48, %rsp
  movq %r9, %rcx
  subq %rsp, %rcx
  subq %rsi, %r9
  movq %r9, %rax
  andq $4, %rax
  subq %rax, %rsi
  addq %rax, %r9
  shrq $2, %r9
  shrq $2, %rax
  movq %rsi, %rbp
  movq %rcx, -48(%rbp)
  movq %rax, -40(%rbp)
  movq %r9, -32(%rbp)
  movq %rdi, -8(%rbp)
  movl %r13d, %esi
  movq %r12, %rdx
  callq infer
  movl %eax, %ebx
  testl %r13d, %r13d
  movq -40(%rbp), %r13
  jne infer_body__sio⸩

/-- `infer_body__sloop:` (2 instructions). -/
def b28 : Program := ⸨prog|
infer_body__sloop:
  cmpq -32(%rbp), %r13
  jae infer_body__send⸩

/-- `infer_body__sstep:` (17 instructions). -/
def b28s : Program := ⸨prog|
infer_body__sstep:
  movl (%rbp,%r13,4), %edi
  cmpb $7, 0(%r15,%rbx,4)
  jne infer_body__swhnf
  cmpb $0, 1240(%r14)
  jne infer_body__ni_slow
  subq $1, 64(%r14)
  jb cl_exhausted
  movzbl 0(%r15,%rdi,4), %eax
  subl $5, %eax
  cmpl $2, %eax
  ja infer_body__ni_w2
  movabsq $11400714819323198485, %rax
  imulq %rdi, %rax
  movzbl 1552(%r14), %ecx
  shrq %cl, %rax
  andq $-8, %rax
  movq 1536(%r14), %rcx⸩

/-- `infer_body__ni_probe:` (6 instructions). -/
def b28p : Program := ⸨prog|
infer_body__ni_probe:
  movq (%rcx,%rax), %r8
  cmpl %edi, %r8d
  jne infer_body__ni_next
  movq %r8, %rax
  shrq $32, %rax
  je infer_body__ni_miss⸩

/-- `infer_body__ni_got:` (19 instructions). -/
def b28g : Program := ⸨prog|
infer_body__ni_got:
  movl 4(%r15,%rbx,4), %edi
  movq %r13, %rdx
  subq -40(%rbp), %rdx
  je infer_body__scmp
  cmpw $0, 2(%r15,%rdi,4)
  je infer_body__scmp
  cmpb $1, 0(%r15,%rdi,4)
  je infer_body__sbvar
  cmpb $240, 1(%r15,%rdi,4)
  jae infer_body__smiss
  leaq (%rbp,%r13,4), %r10
  movq %rdx, %r11
  movl %eax, %esi
  movq %rax, -16(%rbp)
  xorl %edx, %edx
  callq dom_match_go0
  testl %eax, %eax
  jne infer_body__snext
  jmp infer_body__ni_sm⸩

/-- `infer_body__sbvar:` (7 instructions). -/
def b28a : Program := ⸨prog|
infer_body__sbvar:
  movq 8(%r15,%rdi,4), %rcx
  cmpq %rdx, %rcx
  jae infer_body__smiss
  leaq (%rbp,%r13,4), %rsi
  movq %rcx, %r8
  negq %r8
  movl -4(%rsi,%r8,4), %edi⸩

/-- `infer_body__scmp:` (2 instructions). -/
def b28b : Program := ⸨prog|
infer_body__scmp:
  cmpl %eax, %edi
  je infer_body__snext⸩

/-- `infer_body__smiss:` (1 instruction). -/
def b28c : Program := ⸨prog|
infer_body__smiss:
  movq %rax, -16(%rbp)⸩

/-- `infer_body__ni_sm:` (13 instructions). -/
def b28m : Program := ⸨prog|
infer_body__ni_sm:
  movl 4(%r15,%rbx,4), %edi
  leaq (%rbp,%r13,4), %rsi
  movq %r13, %rdx
  subq -40(%rbp), %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_m
  movq %rax, %rsi
  movq -16(%rbp), %rdi
  movq %r12, %rdx
  movl (%rbp,%r13,4), %ecx
  callq infer_darg
  testl %eax, %eax
  je cl_reject⸩

/-- `infer_body__snext:` (4 instructions). -/
def b28d : Program := ⸨prog|
infer_body__snext:
  movl 8(%r15,%rbx,4), %ebx
  addq $1, %r13
  cmpq -32(%rbp), %r13
  jb infer_body__sstep⸩

/-- `infer_body__send:` (9 instructions). -/
def b32 : Program := ⸨prog|
infer_body__send:
  movl %ebx, %edi
  leaq (%rbp,%r13,4), %rsi
  movq %r13, %rdx
  subq -40(%rbp), %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_m
  movq -48(%rbp), %rcx
  addq %rcx, %rsp
  jmp infer_body__ret⸩

/-- `infer_body__ni_next:` (5 instructions). -/
def b32n : Program := ⸨prog|
infer_body__ni_next:
  testq %r8, %r8
  je infer_body__ni_miss
  addq $8, %rax
  andq 1544(%r14), %rax
  jmp infer_body__ni_probe⸩

/-- `infer_body__ni_w2:` (3 instructions). -/
def b32w : Program := ⸨prog|
infer_body__ni_w2:
  movl 16(%r15,%rdi,4), %eax
  testl %eax, %eax
  jne infer_body__ni_got⸩

/-- `infer_body__ni_miss:` (3 instructions). -/
def b32m : Program := ⸨prog|
infer_body__ni_miss:
  movq %r12, %rdx
  cmpb $6, 0(%r15,%rdi,4)
  je infer_body__ni_lam⸩

/-- `infer_body__ni_call:` (2 instructions). -/
def b32c : Program := ⸨prog|
infer_body__ni_call:
  callq infer_nio_m
  jmp infer_body__ni_got⸩

/-- `infer_body__ni_lam:` (23 instructions): an argument that is a lambda against its domain, an arrow. -/
def b32l : Program := ⸨prog|
infer_body__ni_lam:
  movl 4(%r15,%rbx,4), %ecx
  cmpb $7, 0(%r15,%rcx,4)
  jne infer_body__ni_call
  movl %ecx, %edi
  leaq (%rbp,%r13,4), %rsi
  movq %r13, %rdx
  subq -40(%rbp), %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_m
  movq %rax, -24(%rbp)
  movq %rax, %rsi
  shlq $32, %rsi
  movl (%rbp,%r13,4), %edi
  movq %r12, %rdx
  callq infer_body
  cmpl -24(%rbp), %eax
  jne infer_body__ni_lno
  movq %rax, %rsi
  shrq $32, %rax
  jne infer_body__snext
  movl (%rbp,%r13,4), %edi
  callq kr_type_put
  jmp infer_body__snext⸩

/-- `infer_body__ni_lno:` (12 instructions): the lambda's type is not the domain's handle: it is put and compared. -/
def b32o : Program := ⸨prog|
infer_body__ni_lno:
  movq %rax, -16(%rbp)
  movl (%rbp,%r13,4), %edi
  movl %eax, %esi
  callq kr_type_put
  movq -16(%rbp), %rdi
  movq -24(%rbp), %rsi
  movq %r12, %rdx
  movl (%rbp,%r13,4), %ecx
  callq infer_darg
  testl %eax, %eax
  je cl_reject
  jmp infer_body__snext⸩

/-- `infer_body__ni_slow:` (3 instructions). -/
def b32s : Program := ⸨prog|
infer_body__ni_slow:
  movq %r12, %rdx
  callq infer_nio
  jmp infer_body__ni_got⸩

/-- `infer_body__swhnf:` (27 instructions). -/
def b29 : Program := ⸨prog|
infer_body__swhnf:
  movl %ebx, %edi
  leaq (%rbp,%r13,4), %rsi
  movq %r13, %rdx
  subq -40(%rbp), %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_m
  movl %eax, %edi
  movq %r12, %rsi
  callq whnf
  movzbl 0(%r15,%rax,4), %ecx
  cmpl $7, %ecx
  jne cl_reject
  movl %eax, %ebx
  movl (%rbp,%r13,4), %edi
  movq %r12, %rdx
  callq infer_nio
  movl %eax, %edi
  movl 4(%r15,%rbx,4), %esi
  movq %r12, %rdx
  movl (%rbp,%r13,4), %ecx
  callq infer_darg
  testl %eax, %eax
  je cl_reject
  movl 8(%r15,%rbx,4), %ebx
  movq %r13, -40(%rbp)
  addq $1, %r13
  jmp infer_body__sloop⸩

/-- `infer_body__sio:` (8 instructions). -/
def b30 : Program := ⸨prog|
infer_body__sio:
  cmpq -32(%rbp), %r13
  jae infer_body__send
  movzbl 0(%r15,%rbx,4), %ecx
  cmpl $7, %ecx
  jne infer_body__siow
  movl 8(%r15,%rbx,4), %ebx
  addq $1, %r13
  jmp infer_body__sio⸩

/-- `infer_body__siow:` (16 instructions). -/
def b31 : Program := ⸨prog|
infer_body__siow:
  movl %ebx, %edi
  leaq (%rbp,%r13,4), %rsi
  movq %r13, %rdx
  subq -40(%rbp), %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_m
  movl %eax, %edi
  movq %r12, %rsi
  callq whnf
  movzbl 0(%r15,%rax,4), %ecx
  cmpl $7, %ecx
  jne cl_reject
  movl 8(%r15,%rax,4), %ebx
  movq %r13, -40(%rbp)
  addq $1, %r13
  jmp infer_body__sio⸩

/-- `infer_body__proj:` (55 instructions). -/
def b33 : Program := ⸨prog|
infer_body__proj:
  movl 12(%r15,%rbx,4), %edi
  movl %r13d, %esi
  movq %r12, %rdx
  callq infer
  movl %eax, %edi
  movq %r12, %rsi
  callq whnf
  movl %eax, %ebp
  movl %eax, %edi
  callq spine_len
  movq %rax, 0(%rsp)
  movzbl 0(%r15,%rdx,4), %ecx
  cmpl $4, %ecx
  jne cl_reject
  movl 12(%r15,%rdx,4), %ecx
  movq %rcx, 8(%rsp)
  movl 8(%r15,%rdx,4), %edi
  movq %rdi, 16(%rsp)
  movq 24(%r15,%rbx,4), %rsi
  callq env_find_proj
  testq %rax, %rax
  je infer_body__pmiss
  movq %rax, 24(%rsp)
  movq %rdx, 32(%rsp)
  movq 16(%rsp), %rcx
  cmpl 8(%r15,%rbx,4), %ecx
  jne cl_reject
  movl 8(%rax), %ecx
  cmpq 0(%rsp), %rcx
  jne cl_reject
  movq 1248(%r14), %rcx
  movl 12(%rdx), %eax
  movl (%rcx,%rax,8), %eax
  movq 8(%rsp), %rcx
  cmpq 8(%r15,%rcx,4), %rax
  jne cl_decline
  movq 24(%rsp), %rdi
  movq 8(%rsp), %rsi
  movq 32(%rsp), %rdx
  movq 24(%r15,%rbx,4), %rcx
  callq infer_guard
  movq 32(%rsp), %rdx
  movq 1248(%r14), %rdi
  movl 12(%rdx), %eax
  leaq (%rdi,%rax,8), %rdi
  movl (%rdi), %edx
  addq $4, %rdi
  movq 8(%rsp), %rax
  leaq 16(%r15,%rax,4), %rsi
  movq 24(%rsp), %rax
  movq 24(%r15,%rbx,4), %rcx
  movl 16(%rax,%rcx,4), %ecx
  callq inst_lparams
  movl %eax, %r13d
  movq 0(%rsp), %r9⸩

/-- `infer_body__ptype:` (23 instructions). -/
def b34 : Program := ⸨prog|
infer_body__ptype:
  leaq 19(,%r9,4), %rcx
  andq $-16, %rcx
  movq %rsp, %rax
  subq 56(%r14), %rax
  jb cl_exhausted
  cmpq %rcx, %rax
  jb cl_exhausted
  subq %rcx, %rsp
  movq %rcx, %r12
  movl %ebp, %edi
  movq %r9, %rbp
  movq %rsp, %rsi
  movq %r9, %rdx
  callq spine_fill
  movl 12(%r15,%rbx,4), %eax
  movl %eax, (%rsp,%rbp,4)
  movl %r13d, %edi
  leaq 4(%rsp,%rbp,4), %rsi
  leaq 1(%rbp), %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_m
  addq %r12, %rsp
  jmp infer_body__ret⸩

/-- `infer_body__pmiss:` (29 instructions). -/
def b35 : Program := ⸨prog|
infer_body__pmiss:
  movq 16(%rsp), %rdi
  callq env_find_table
  testq %rax, %rax
  jne cl_reject
  movq 16(%rsp), %rdi
  cmpl 8(%r15,%rbx,4), %edi
  jne cl_reject
  callq env_find
  testq %rax, %rax
  je cl_reject
  cmpb $4, 0(%rax)
  jne cl_reject
  movl 36(%rax), %ecx
  leaq (%rdx,%rcx,8), %rcx
  cmpl $1, (%rcx)
  jne cl_reject
  movl 24(%rax), %r8d
  cmpq 0(%rsp), %r8
  jae cl_reject
  movl 4(%rcx), %edi
  callq env_find
  testq %rax, %rax
  je cl_reject
  cmpb $5, 0(%rax)
  jne cl_reject
  movl 28(%rax), %ecx
  cmpq %rcx, 24(%r15,%rbx,4)
  jb cl_decline
  jmp cl_reject⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b10n ++ b10c ++ b10d ++ b10l ++ b10f ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b19c ++ b20 ++ b21 ++ b22 ++ b22w ++ b22l ++ b22s ++ b22y ++ b22b ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b27s ++ b27t3 ++ b27t2 ++ b27t1 ++ b27k ++ b28 ++ b28s ++ b28p ++ b28g ++ b28a ++ b28b ++ b28c ++ b28m ++ b28d ++ b32 ++ b32n ++ b32w ++ b32m ++ b32c ++ b32l ++ b32o ++ b32s ++ b29 ++ b30 ++ b31 ++ b33 ++ b34 ++ b35

end ConLecheX86.F2.Prove.F7.InferBody

namespace ConLecheX86.F2.Prove.F7.InferDarg
open_if_ns ConLecheX86.Prove.F7.InferDarg ConLecheX86.Prove.F7 ConLecheX86.Prove

/-- `infer_darg:` (12 instructions). -/
def b0 : Program := ⸨prog|
infer_darg:
  cmpb $5, 0(%r15,%rcx,4)
  jne defeq
  movl 4(%r15,%rcx,4), %ecx
  cmpb $5, 0(%r15,%rcx,4)
  jne defeq
  movl 4(%r15,%rcx,4), %ecx
  cmpb $4, 0(%r15,%rcx,4)
  jne defeq
  movl 8(%r15,%rcx,4), %ecx
  cmpl 8372(%r14), %ecx
  jne defeq
  jmp defeq_e⸩

def code : Program := b0

end ConLecheX86.F2.Prove.F7.InferDarg

namespace ConLecheX86.F2.Prove.F7.InferGuard
open_if_ns ConLecheX86.Prove.F7.InferGuard ConLecheX86.Prove.F7 ConLecheX86.Prove

/-- `infer_guard:` (12 instructions). -/
def b0 : Program := ⸨prog|
infer_guard:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $56, %rsp
  movq %rdi, 0(%rsp)
  movq %rsi, 8(%rsp)
  movq %rdx, 16(%rsp)
  movq %rcx, 24(%rsp)
  movl 16(%rdx), %eax⸩

/-- `infer_guard__gres:` (5 instructions). -/
def b1 : Program := ⸨prog|
infer_guard__gres:
  movzbl 0(%r15,%rax,4), %ecx
  cmpl $7, %ecx
  jne infer_guard__gresend
  movl 8(%r15,%rax,4), %eax
  jmp infer_guard__gres⸩

/-- `infer_guard__gresend:` (9 instructions). -/
def b2 : Program := ⸨prog|
infer_guard__gresend:
  cmpl $3, %ecx
  jne infer_guard__gformer
  movl 8(%r15,%rax,4), %edi
  callq lvl_zeroness
  cmpl $1, %eax
  jne infer_guard__gok
  movl 8456(%r14), %eax
  movq %rax, 32(%rsp)
  jmp infer_guard__grows⸩

/-- `infer_guard__gformer:` (28 instructions). -/
def b3 : Program := ⸨prog|
infer_guard__gformer:
  movq 16(%rsp), %rdx
  movq 1248(%r14), %rdi
  movl 12(%rdx), %eax
  leaq (%rdi,%rax,8), %rdi
  movl (%rdi), %r8d
  addq $4, %rdi
  movq 8(%rsp), %r9
  leaq 16(%r15,%r9,4), %rsi
  movq 8(%r15,%r9,4), %rax
  cmpq %r8, %rax
  cmovaq %r8, %rax
  movl 16(%rdx), %ecx
  movq %rax, %rdx
  callq inst_lparams
  movq 16(%rsp), %rdx
  movl 24(%rdx), %esi
  movl 28(%rdx), %ecx
  addq %rcx, %rsi
  movl %eax, %edi
  xorl %edx, %edx
  callq former_sort_loop
  testl %eax, %eax
  je cl_reject
  movq %rax, 32(%rsp)
  movl %eax, %edi
  callq lvl_zeroness
  testl %eax, %eax
  je infer_guard__gok⸩

/-- `infer_guard__grows:` (41 instructions). -/
def b4 : Program := ⸨prog|
infer_guard__grows:
  movq 0(%rsp), %rax
  movl 0(%rax), %edi
  callq env_find
  testq %rax, %rax
  je cl_reject
  movl 12(%rax), %ecx
  leaq (%rdx,%rcx,8), %rdi
  movl (%rdi), %r8d
  addq $4, %rdi
  movl 16(%rax), %ecx
  movq 8(%rsp), %r9
  leaq 16(%r15,%r9,4), %rsi
  movq 8(%r15,%r9,4), %rdx
  cmpq %r8, %rdx
  cmovaq %r8, %rdx
  callq inst_lparams
  movl %eax, %ebx
  movq 0(%rsp), %rdx
  movl 8(%rdx), %r9d
  movq 24(%rsp), %r8
  leaq 15(,%r9,4), %rcx
  andq $-16, %rcx
  movq %r8, %rdx
  shlq $4, %rdx
  addq %rdx, %rcx
  addq $80, %rcx
  movq 32(%rsp), %r10
  movq %rsp, %rax
  subq 56(%r14), %rax
  jb cl_exhausted
  cmpq %rcx, %rax
  jb cl_exhausted
  subq %rcx, %rsp
  movq %rsp, %rbp
  movq %rcx, 0(%rbp)
  movq $0, 8(%rbp)
  movq $0, 16(%rbp)
  movq %r8, 24(%rbp)
  movq %r9, 32(%rbp)
  movq %r10, 40(%rbp)
  leaq 80(%rbp,%rdx), %r13⸩

/-- `infer_guard__gopen:` (20 instructions). -/
def b5 : Program := ⸨prog|
infer_guard__gopen:
  movq 8(%rbp), %rax
  cmpq 32(%rbp), %rax
  jae infer_guard__gopened
  movzbl 0(%r15,%rbx,4), %ecx
  cmpl $7, %ecx
  jne cl_reject
  movl 4(%r15,%rbx,4), %edi
  leaq (%r13,%rax,4), %rsi
  movq %rax, %rdx
  xorl %ecx, %ecx
  callq inst_list
  movq 8(%rbp), %rdi
  movl %eax, %esi
  callq st_mk_fvar
  movq 8(%rbp), %rcx
  movl %eax, (%r13,%rcx,4)
  movl 8(%r15,%rbx,4), %ebx
  addq $1, %rcx
  movq %rcx, 8(%rbp)
  jmp infer_guard__gopen⸩

/-- `infer_guard__gopened:` (2 instructions). -/
def b6 : Program := ⸨prog|
infer_guard__gopened:
  movq %rbx, 56(%rbp)
  movq $0, 8(%rbp)⸩

/-- `infer_guard__gfast:` (15 instructions). -/
def b7 : Program := ⸨prog|
infer_guard__gfast:
  movzbl 0(%r15,%rbx,4), %ecx
  cmpl $7, %ecx
  jne infer_guard__gslow
  movq 8(%rbp), %rax
  cmpq 24(%rbp), %rax
  je infer_guard__gfastlast
  xorl %edi, %edi
  movq %rax, %rsi
  movl 4(%r15,%rbx,4), %edx
  callq has_loose_bvar_in
  testl %eax, %eax
  jne infer_guard__gslow
  movl 8(%r15,%rbx,4), %ebx
  addq $1, 8(%rbp)
  jmp infer_guard__gfast⸩

/-- `infer_guard__gfastlast:` (17 instructions). -/
def b8 : Program := ⸨prog|
infer_guard__gfastlast:
  xorl %edi, %edi
  movq %rax, %rsi
  movl %ebx, %edx
  callq has_loose_bvar_in
  testl %eax, %eax
  jne infer_guard__gslow
  movl 4(%r15,%rbx,4), %edi
  movq 32(%rbp), %rdx
  leaq (%r13,%rdx,4), %rsi
  movq 24(%rbp), %rcx
  callq inst_list
  movl %eax, 72(%rbp)
  movq 32(%rbp), %rax
  addq 24(%rbp), %rax
  movq %rax, 64(%rbp)
  movq $1, 16(%rbp)
  jmp infer_guard__gcheck⸩

/-- `infer_guard__gslow:` (7 instructions). -/
def b9 : Program := ⸨prog|
infer_guard__gslow:
  movq 56(%rbp), %rdi
  movq 32(%rbp), %rdx
  leaq (%r13,%rdx,4), %rsi
  xorl %ecx, %ecx
  callq inst_list
  movl %eax, %ebx
  movq $0, 8(%rbp)⸩

/-- `infer_guard__ggo:` (29 instructions). -/
def b10 : Program := ⸨prog|
infer_guard__ggo:
  movzbl 0(%r15,%rbx,4), %ecx
  cmpl $7, %ecx
  jne cl_reject
  movq 8(%rbp), %rax
  cmpq 24(%rbp), %rax
  je infer_guard__glast
  xorl %edi, %edi
  movl 8(%r15,%rbx,4), %esi
  callq has_loose_bvar
  testl %eax, %eax
  je infer_guard__gskip
  movq 16(%rbp), %rcx
  shlq $4, %rcx
  movq 8(%rbp), %rax
  addq 32(%rbp), %rax
  movq %rax, 64(%rbp,%rcx)
  movl 4(%r15,%rbx,4), %edx
  movl %edx, 72(%rbp,%rcx)
  addq $1, 16(%rbp)
  movq %rax, %rdi
  movl %edx, %esi
  callq st_mk_fvar
  movl 8(%r15,%rbx,4), %edi
  movl %eax, %esi
  xorl %edx, %edx
  callq inst1_m
  movl %eax, %ebx
  addq $1, 8(%rbp)
  jmp infer_guard__ggo⸩

/-- `infer_guard__gskip:` (3 instructions). -/
def b11 : Program := ⸨prog|
infer_guard__gskip:
  movl 8(%r15,%rbx,4), %ebx
  addq $1, 8(%rbp)
  jmp infer_guard__ggo⸩

/-- `infer_guard__glast:` (7 instructions). -/
def b12 : Program := ⸨prog|
infer_guard__glast:
  movq 16(%rbp), %rcx
  shlq $4, %rcx
  addq 32(%rbp), %rax
  movq %rax, 64(%rbp,%rcx)
  movl 4(%r15,%rbx,4), %edx
  movl %edx, 72(%rbp,%rcx)
  addq $1, 16(%rbp)⸩

/-- `infer_guard__gcheck:` (1 instructions). -/
def b13 : Program := ⸨prog|
infer_guard__gcheck:
  movq $0, 8(%rbp)⸩

/-- `infer_guard__gcloop:` (23 instructions). -/
def b14 : Program := ⸨prog|
infer_guard__gcloop:
  movq 8(%rbp), %rax
  cmpq 16(%rbp), %rax
  jae infer_guard__gfree
  shlq $4, %rax
  movl 72(%rbp,%rax), %edi
  movl $1, %esi
  movq 64(%rbp,%rax), %rdx
  callq infer
  movq 8(%rbp), %rcx
  shlq $4, %rcx
  movl %eax, %edi
  movq 64(%rbp,%rcx), %rsi
  callq whnf
  movzbl 0(%r15,%rax,4), %ecx
  cmpl $3, %ecx
  jne cl_reject
  movl 8(%r15,%rax,4), %esi
  movl 40(%rbp), %edi
  callq lvl_zero_where_zero
  testl %eax, %eax
  je cl_reject
  addq $1, 8(%rbp)
  jmp infer_guard__gcloop⸩

/-- `infer_guard__gfree:` (2 instructions). -/
def b15 : Program := ⸨prog|
infer_guard__gfree:
  movq 0(%rbp), %rcx
  addq %rcx, %rsp⸩

/-- `infer_guard__gok:` (6 instructions). -/
def b16 : Program := ⸨prog|
infer_guard__gok:
  addq $56, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16

end ConLecheX86.F2.Prove.F7.InferGuard
