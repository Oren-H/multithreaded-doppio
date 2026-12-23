import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F7.InferE

end ConLecheX86.Prove.F7.InferE

namespace ConLecheX86.Prove.F7.InferBody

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
  movzbl 0(%r15,%rbx,8), %eax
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
  movl 8(%r15,%rbx,8), %edi
  callq st_mk_lsucc
  movl %eax, %edi
  callq st_mk_sort
  jmp infer_body__ret⸩

/-- `infer_body__fvar:` (5 instructions). -/
def b3 : Program := ⸨prog|
infer_body__fvar:
  movl 8(%r15,%rbx,8), %eax
  cmpq %r12, %rax
  jae cl_reject
  movl 12(%r15,%rbx,8), %eax
  jmp infer_body__ret⸩

/-- `infer_body__const:` (12 instructions). -/
def b4 : Program := ⸨prog|
infer_body__const:
  movl 8(%r15,%rbx,8), %edi
  callq env_find
  testq %rax, %rax
  je infer_body__unknown
  movl 12(%rax), %ecx
  movl (%rdx,%rcx,8), %ecx
  movl 12(%r15,%rbx,8), %esi
  cmpq 8(%r15,%rsi,8), %rcx
  jne cl_reject
  movl %ebx, %edi
  callq const_ty_at
  jmp infer_body__ret⸩

/-- `infer_body__unknown:` (4 instructions). -/
def b5 : Program := ⸨prog|
infer_body__unknown:
  movl 8(%r15,%rbx,8), %edi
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
  testl $2048, 0(%r15,%rbx,8)
  je infer_body__natres
  movq 32(%r15,%rbx,8), %rax
  shlq $3, %rax
  cmpq $134217728, %rax
  ja cl_reject⸩

/-- `infer_body__natres:` (2 instructions). -/
def b7 : Program := ⸨prog|
infer_body__natres:
  movl 8468(%r14), %eax
  jmp infer_body__ret⸩

/-- `infer_body__strlit:` (6 instructions). -/
def b8 : Program := ⸨prog|
infer_body__strlit:
  movl $2, %edi
  callq lit_ok
  testl %eax, %eax
  je cl_decline
  movl 8520(%r14), %eax
  jmp infer_body__ret⸩

/-- `infer_body__let:` (22 instructions). -/
def b9 : Program := ⸨prog|
infer_body__let:
  testl %r13d, %r13d
  jne infer_body__let_io
  movl 8(%r15,%rbx,8), %edi
  xorl %esi, %esi
  movq %r12, %rdx
  callq infer
  movl %eax, %edi
  movq %r12, %rsi
  callq whnf
  movzbl 0(%r15,%rax,8), %eax
  cmpl $3, %eax
  jne cl_reject
  movl 12(%r15,%rbx,8), %edi
  xorl %esi, %esi
  movq %r12, %rdx
  callq infer
  movl %eax, %edi
  movl 8(%r15,%rbx,8), %esi
  movq %r12, %rdx
  callq defeq
  testl %eax, %eax
  je cl_reject⸩

/-- `infer_body__let_io:` (9 instructions). -/
def b10 : Program := ⸨prog|
infer_body__let_io:
  movl 24(%r15,%rbx,8), %edi
  movl 12(%r15,%rbx,8), %esi
  xorl %edx, %edx
  callq inst1_m
  movl %eax, %edi
  movl %r13d, %esi
  movq %r12, %rdx
  callq infer
  jmp infer_body__ret⸩

/-- `infer_body__pi:` (3 instructions). -/
def b11 : Program := ⸨prog|
infer_body__pi:
  testl %r13d, %r13d
  jne infer_body__pi_io
  jmp infer_body__binders⸩

/-- `infer_body__lam:` (3 instructions). -/
def b12 : Program := ⸨prog|
infer_body__lam:
  testl %r13d, %r13d
  jne infer_body__lam_io
  jmp infer_body__binders⸩

/-- `infer_body__pi_io:` (35 instructions). -/
def b13 : Program := ⸨prog|
infer_body__pi_io:
  movl 8(%r15,%rbx,8), %edi
  movl $1, %esi
  movq %r12, %rdx
  callq infer
  movl %eax, %edi
  movq %r12, %rsi
  callq whnf
  movzbl 0(%r15,%rax,8), %ecx
  cmpl $3, %ecx
  jne cl_reject
  movl 8(%r15,%rax,8), %eax
  movq %rax, 0(%rsp)
  movq %r12, %rdi
  movl 8(%r15,%rbx,8), %esi
  callq st_mk_fvar
  movl 12(%r15,%rbx,8), %edi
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
  movzbl 0(%r15,%rax,8), %ecx
  cmpl $3, %ecx
  jne cl_reject
  movq 0(%rsp), %rdi
  movl 8(%r15,%rax,8), %esi
  callq st_mk_limax
  movl %eax, %edi
  callq st_mk_sort
  jmp infer_body__ret⸩

/-- `infer_body__lam_io:` (19 instructions). -/
def b14 : Program := ⸨prog|
infer_body__lam_io:
  movq %r12, %rdi
  movl 8(%r15,%rbx,8), %esi
  callq st_mk_fvar
  movl 12(%r15,%rbx,8), %edi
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
  movl 8(%r15,%rbx,8), %edi
  movl %eax, %esi
  callq st_mk_pi
  jmp infer_body__ret⸩

/-- `infer_body__binders:` (20 instructions). -/
def b15 : Program := ⸨prog|
infer_body__binders:
  movq %rax, 0(%rsp)
  movl 8(%r15,%rbx,8), %edi
  xorl %esi, %esi
  movq %r12, %rdx
  callq infer
  movl %eax, %edi
  movq %r12, %rsi
  callq whnf
  movzbl 0(%r15,%rax,8), %ecx
  cmpl $3, %ecx
  jne cl_reject
  movl 8(%r15,%rax,8), %eax
  movq %rax, 8(%rsp)
  movq %r12, %rdi
  movl 8(%r15,%rbx,8), %esi
  callq st_mk_fvar
  movq %rax, 16(%rsp)
  movq 0(%rsp), %rdx
  movl $1, %eax
  movl 12(%r15,%rbx,8), %ecx⸩

/-- `infer_body__bcount:` (8 instructions). -/
def b16 : Program := ⸨prog|
infer_body__bcount:
  cmpq $16777216, %rax
  ja infer_body__bcounted
  movzbl 0(%r15,%rcx,8), %r8d
  cmpl %edx, %r8d
  jne infer_body__bcounted
  movl 12(%r15,%rcx,8), %ecx
  addq $1, %rax
  jmp infer_body__bcount⸩

/-- `infer_body__bcounted:` (23 instructions). -/
def b17 : Program := ⸨prog|
infer_body__bcounted:
  leaq 63(,%rax,8), %rcx
  andq $-16, %rcx
  movq %rax, %r11
  movq 8(%rsp), %r9
  movq 16(%rsp), %r10
  movq %rsp, %rax
  subq 56(%r14), %rax
  jb cl_exhausted
  cmpq %rcx, %rax
  jb cl_exhausted
  subq %rcx, %rsp
  leaq 48(%rsp), %rbp
  movq %rcx, -48(%rbp)
  movq %r11, -40(%rbp)
  movq %rdx, -32(%rbp)
  movl %r10d, 0(%rbp)
  leaq (%rbp,%r11,4), %r11
  movl 8(%r15,%rbx,8), %r8d
  cmpl $7, %edx
  cmovel %r9d, %r8d
  movl %r8d, (%r11)
  movl 12(%r15,%rbx,8), %ebx
  movl $1, %r13d⸩

/-- `infer_body__bloop:` (33 instructions). -/
def b18 : Program := ⸨prog|
infer_body__bloop:
  cmpq -40(%rbp), %r13
  jae infer_body__bleaf
  movl 8(%r15,%rbx,8), %edi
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
  movzbl 0(%r15,%rax,8), %ecx
  cmpl $3, %ecx
  jne cl_reject
  movl 8(%r15,%rax,8), %eax
  movq %rax, -16(%rbp)
  leaq (%r12,%r13), %rdi
  movq -24(%rbp), %rsi
  callq st_mk_fvar
  movl %eax, (%rbp,%r13,4)
  movq -40(%rbp), %rcx
  leaq (%rbp,%rcx,4), %rcx
  movq -24(%rbp), %rdx
  cmpq $7, -32(%rbp)
  cmoveq -16(%rbp), %rdx
  movl %edx, (%rcx,%r13,4)
  movl 12(%r15,%rbx,8), %ebx
  addq $1, %r13
  jmp infer_body__bloop⸩

/-- `infer_body__bleaf:` (17 instructions). -/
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
  movl %eax, %edi
  movq %r12, %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq abs_range
  movl %eax, %ebx⸩

/-- `infer_body__lout:` (14 instructions). -/
def b20 : Program := ⸨prog|
infer_body__lout:
  subq $1, %r13
  jb infer_body__bdone
  movq -40(%rbp), %rcx
  leaq (%rbp,%rcx,4), %rcx
  movl (%rcx,%r13,4), %edi
  movq %r12, %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq abs_range
  movl %eax, %edi
  movl %ebx, %esi
  callq st_mk_pi
  movl %eax, %ebx
  jmp infer_body__lout⸩

/-- `infer_body__pileaf:` (7 instructions). -/
def b21 : Program := ⸨prog|
infer_body__pileaf:
  movl %eax, %edi
  leaq (%r12,%r13), %rsi
  callq whnf
  movzbl 0(%r15,%rax,8), %ecx
  cmpl $3, %ecx
  jne cl_reject
  movl 8(%r15,%rax,8), %ebx⸩

/-- `infer_body__pout:` (9 instructions). -/
def b22 : Program := ⸨prog|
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
def b23 : Program := ⸨prog|
infer_body__psort:
  movl %ebx, %edi
  callq st_mk_sort
  movl %eax, %ebx⸩

/-- `infer_body__bdone:` (4 instructions). -/
def b24 : Program := ⸨prog|
infer_body__bdone:
  movl %ebx, %eax
  movq -48(%rbp), %rcx
  addq %rcx, %rsp
  jmp infer_body__ret⸩

/-- `infer_body__app:` (28 instructions). -/
def b25 : Program := ⸨prog|
infer_body__app:
  movl %ebx, %edi
  callq spine_len
  leaq 63(,%rax,4), %rcx
  andq $-16, %rcx
  movq %rax, %r9
  movq %rsp, %rax
  subq 56(%r14), %rax
  jb cl_exhausted
  cmpq %rcx, %rax
  jb cl_exhausted
  subq %rcx, %rsp
  leaq 48(%rsp), %rbp
  movq %rcx, -48(%rbp)
  movq $0, -40(%rbp)
  movq %r9, -32(%rbp)
  movq %rdx, -8(%rbp)
  movl %ebx, %edi
  movq %rbp, %rsi
  movq %r9, %rdx
  callq spine_fill
  movq -8(%rbp), %rdi
  movl %r13d, %esi
  movq %r12, %rdx
  callq infer
  movl %eax, %ebx
  testl %r13d, %r13d
  movl $0, %r13d
  jne infer_body__sio⸩

/-- `infer_body__sloop:` (28 instructions). -/
def b26 : Program := ⸨prog|
infer_body__sloop:
  cmpq -32(%rbp), %r13
  jae infer_body__send
  movl (%rbp,%r13,4), %eax
  movq %rax, -24(%rbp)
  movzbl 0(%r15,%rbx,8), %ecx
  cmpl $7, %ecx
  jne infer_body__swhnf
  movl 8(%r15,%rbx,8), %edi
  leaq (%rbp,%r13,4), %rsi
  movq %r13, %rdx
  subq -40(%rbp), %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_m
  movq %rax, -16(%rbp)
  movq -24(%rbp), %rdi
  xorl %esi, %esi
  movq %r12, %rdx
  callq infer
  movq -24(%rbp), %rdi
  movl %eax, %esi
  movq -16(%rbp), %rdx
  movq %r12, %rcx
  callq infer_darg
  testl %eax, %eax
  je cl_reject
  movl 12(%r15,%rbx,8), %ebx
  addq $1, %r13
  jmp infer_body__sloop⸩

/-- `infer_body__swhnf:` (28 instructions). -/
def b27 : Program := ⸨prog|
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
  movzbl 0(%r15,%rax,8), %ecx
  cmpl $7, %ecx
  jne cl_reject
  movl %eax, %ebx
  movq -24(%rbp), %rdi
  xorl %esi, %esi
  movq %r12, %rdx
  callq infer
  movq -24(%rbp), %rdi
  movl %eax, %esi
  movl 8(%r15,%rbx,8), %edx
  movq %r12, %rcx
  callq infer_darg
  testl %eax, %eax
  je cl_reject
  movl 12(%r15,%rbx,8), %ebx
  movq %r13, -40(%rbp)
  addq $1, %r13
  jmp infer_body__sloop⸩

/-- `infer_body__sio:` (8 instructions). -/
def b28 : Program := ⸨prog|
infer_body__sio:
  cmpq -32(%rbp), %r13
  jae infer_body__send
  movzbl 0(%r15,%rbx,8), %ecx
  cmpl $7, %ecx
  jne infer_body__siow
  movl 12(%r15,%rbx,8), %ebx
  addq $1, %r13
  jmp infer_body__sio⸩

/-- `infer_body__siow:` (16 instructions). -/
def b29 : Program := ⸨prog|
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
  movzbl 0(%r15,%rax,8), %ecx
  cmpl $7, %ecx
  jne cl_reject
  movl 12(%r15,%rax,8), %ebx
  movq %r13, -40(%rbp)
  addq $1, %r13
  jmp infer_body__sio⸩

/-- `infer_body__send:` (9 instructions). -/
def b30 : Program := ⸨prog|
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

/-- `infer_body__proj:` (55 instructions). -/
def b31 : Program := ⸨prog|
infer_body__proj:
  movl 12(%r15,%rbx,8), %edi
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
  movzbl 0(%r15,%rdx,8), %ecx
  cmpl $4, %ecx
  jne cl_reject
  movl 12(%r15,%rdx,8), %ecx
  movq %rcx, 8(%rsp)
  movl 8(%r15,%rdx,8), %edi
  movq %rdi, 16(%rsp)
  movq 24(%r15,%rbx,8), %rsi
  callq env_find_proj
  testq %rax, %rax
  je infer_body__pmiss
  movq %rax, 24(%rsp)
  movq %rdx, 32(%rsp)
  movq 16(%rsp), %rcx
  cmpl 8(%r15,%rbx,8), %ecx
  jne cl_reject
  movl 8(%rax), %ecx
  cmpq 0(%rsp), %rcx
  jne cl_reject
  movq 1248(%r14), %rcx
  movl 12(%rdx), %eax
  movl (%rcx,%rax,8), %eax
  movq 8(%rsp), %rcx
  cmpq 8(%r15,%rcx,8), %rax
  jne cl_decline
  movq 24(%rsp), %rdi
  movq 8(%rsp), %rsi
  movq 32(%rsp), %rdx
  movq 24(%r15,%rbx,8), %rcx
  callq infer_guard
  movq 32(%rsp), %rdx
  movq 1248(%r14), %rdi
  movl 12(%rdx), %eax
  leaq (%rdi,%rax,8), %rdi
  movl (%rdi), %edx
  addq $4, %rdi
  movq 8(%rsp), %rax
  leaq 16(%r15,%rax,8), %rsi
  movq 24(%rsp), %rax
  movq 24(%r15,%rbx,8), %rcx
  movl 16(%rax,%rcx,4), %ecx
  callq inst_lparams
  movl %eax, %r13d
  movq 0(%rsp), %r9⸩

/-- `infer_body__ptype:` (23 instructions). -/
def b32 : Program := ⸨prog|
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
  movl 12(%r15,%rbx,8), %eax
  movl %eax, (%rsp,%rbp,4)
  movl %r13d, %edi
  leaq 4(%rsp,%rbp,4), %rsi
  leaq 1(%rbp), %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_m
  addq %r12, %rsp
  jmp infer_body__ret⸩

/-- `infer_body__pmiss:` (29 instructions). -/
def b33 : Program := ⸨prog|
infer_body__pmiss:
  movq 16(%rsp), %rdi
  callq env_find_table
  testq %rax, %rax
  jne cl_reject
  movq 16(%rsp), %rdi
  cmpl 8(%r15,%rbx,8), %edi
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
  cmpq %rcx, 24(%r15,%rbx,8)
  jb cl_decline
  jmp cl_reject⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33

end ConLecheX86.Prove.F7.InferBody

namespace ConLecheX86.Prove.F7.InferDarg

end ConLecheX86.Prove.F7.InferDarg

namespace ConLecheX86.Prove.F7.InferGuard

end ConLecheX86.Prove.F7.InferGuard
