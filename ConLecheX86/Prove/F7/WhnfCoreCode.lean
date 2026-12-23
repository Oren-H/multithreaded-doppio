import Kraken.X64.Parser
import ConLecheX86Text.G7c1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F7.WhnfCore

def c0 : Program := ⸨prog|
whnf_core:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  subq $1, 64(%r14)
  jb cl_exhausted
  movzbl (%r15,%rdi,8), %eax
  cmpl $5, %eax
  je whnf_core__slow
  cmpl $11, %eax
  je whnf_core__slow
  cmpl $8, %eax
  je whnf_core__slow
  cmpl $1, %eax
  je whnf_core__slow
  subq $1, 64(%r14)
  jb cl_exhausted
  movl %edi, %eax
  retq⸩

def c1 : Program := ⸨prog|
whnf_core__slow:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $88, %rsp
  movq %rsp, %rbp
  movq %rdx, 0(%rbp)
  movl %esi, %esi
  movq %rsi, 8(%rbp)
  movl %edi, %ebx
  xorl %r12d, %r12d⸩

def c2 : Program := ⸨prog|
whnf_core__loop:
  subq $1, 64(%r14)
  jb cl_exhausted
  movzbl (%r15,%rbx,8), %eax
  cmpl $5, %eax
  je whnf_core__app
  cmpl $11, %eax
  je whnf_core__proj
  cmpl $8, %eax
  je whnf_core__let
  cmpl $1, %eax
  je cl_decline
  movl %ebx, %r13d
  jmp whnf_core__finish⸩

def c3 : Program := ⸨prog|
whnf_core__app:
  movl %ebx, %edi
  callq spine_len
  movq %rax, 16(%rbp)
  movq %rdx, 32(%rbp)
  movzbl (%r15,%rdx,8), %ecx
  cmpl $6, %ecx
  je whnf_core__ns
  cmpl $11, %ecx
  je whnf_core__ns
  cmpl $8, %ecx
  je whnf_core__ns
  cmpl $1, %ecx
  je whnf_core__ns
  cmpl $4, %ecx
  jne whnf_core__done_e
  movl 8(%r15,%rdx,8), %edi
  callq env_find
  testq %rax, %rax
  je whnf_core__done_e
  cmpb $6, 0(%rax)
  jne whnf_core__done_e
  movq 32(%rbp), %rcx
  movl 12(%r15,%rcx,8), %ecx
  movl 12(%rax), %esi
  movl (%rdx,%rsi,8), %esi
  cmpq %rsi, 8(%r15,%rcx,8)
  jne whnf_core__done_e
  movl 24(%rax), %esi
  addq $1, %rsi
  cmpq 16(%rbp), %rsi
  ja whnf_core__done_e
  movq %rax, 40(%rbp)
  movq %rdx, 48(%rbp)
  movq %rsi, 56(%rbp)
  movq %rcx, 64(%rbp)
  movq 16(%rbp), %rax
  leaq 15(,%rax,4), %rcx
  andq $-16, %rcx
  movq %rsp, %r8
  subq 56(%r14), %r8
  jb cl_exhausted
  cmpq %r8, %rcx
  ja cl_exhausted⸩

def c4 : Program := ⸨prog|
whnf_core__buf_stuck:
  subq %rcx, %rsp
  movq %rcx, 24(%rbp)
  movq %rsp, %r13
  movl %ebx, %edi
  movq %r13, %rsi
  movq 16(%rbp), %rdx
  callq spine_fill
  movq 40(%rbp), %rdi
  movq 48(%rbp), %rsi
  movq 64(%rbp), %rdx
  movq %r13, %rcx
  movq 16(%rbp), %r8
  movq 0(%rbp), %r9
  callq iota_rec
  testq %rax, %rax
  je whnf_core__stuck_none
  movl %eax, %edi
  movq %r13, %rsi
  movq 56(%rbp), %rdx
  movq 16(%rbp), %rcx
  callq mk_app_n
  addq 24(%rbp), %rsp
  movl %eax, %ebx
  jmp whnf_core__loop⸩

def c5 : Program := ⸨prog|
whnf_core__stuck_none:
  addq 24(%rbp), %rsp⸩

def c6 : Program := ⸨prog|
whnf_core__done_e:
  movl %ebx, %r13d
  jmp whnf_core__finish⸩

def c7 : Program := ⸨prog|
whnf_core__ns:
  cmpl $0, 8(%rbp)
  jne whnf_core__ns_go
  movl %ebx, %edi
  callq kr_wcore_get
  testl %eax, %eax
  je whnf_core__ns_go
  movl %eax, %r13d
  jmp whnf_core__finish⸩

def c8 : Program := ⸨prog|
whnf_core__ns_go:
  movq 16(%rbp), %rax
  leaq 15(,%rax,4), %rcx
  andq $-16, %rcx
  movq %rsp, %r8
  subq 56(%r14), %r8
  jb cl_exhausted
  cmpq %r8, %rcx
  ja cl_exhausted⸩

def c9 : Program := ⸨prog|
whnf_core__buf_ns:
  subq %rcx, %rsp
  movq %rcx, 24(%rbp)
  movq %rsp, %r13
  movl %ebx, %edi
  movq %r13, %rsi
  movq 16(%rbp), %rdx
  callq spine_fill
  movq 32(%rbp), %rdi
  cmpb $6, (%r15,%rdi,8)
  jne whnf_core__ns_call⸩

def c10 : Program := ⸨prog|
whnf_core__ns_lam:
  subq $1, 64(%r14)
  jb cl_exhausted
  jmp whnf_core__peel0⸩

def c11 : Program := ⸨prog|
whnf_core__ns_call:
  movq 8(%rbp), %rsi
  movq 0(%rbp), %rdx
  callq whnf_core
  movl %eax, %edi
  movq %rdi, 32(%rbp)
  cmpb $6, (%r15,%rdi,8)
  jne whnf_core__nl⸩

def c12 : Program := ⸨prog|
whnf_core__peel0:
  movl 12(%r15,%rdi,8), %edi
  movl $1, %esi
  movq 16(%rbp), %rcx⸩

def c13 : Program := ⸨prog|
whnf_core__peel:
  cmpq %rcx, %rsi
  je whnf_core__peel_end
  cmpb $6, (%r15,%rdi,8)
  jne whnf_core__peel_end
  movl 12(%r15,%rdi,8), %edi
  addq $1, %rsi
  jmp whnf_core__peel⸩

def c14 : Program := ⸨prog|
whnf_core__peel_end:
  movq %rsi, 56(%rbp)
  movq %rsi, %rdx
  leaq (%r13,%rsi,4), %rsi
  xorl %ecx, %ecx
  callq inst_rev_range_m
  movq 56(%rbp), %rdx
  movq 16(%rbp), %rcx
  cmpq %rcx, %rdx
  je whnf_core__peel_done
  movl %eax, %edi
  movq %r13, %rsi
  callq mk_app_n⸩

def c15 : Program := ⸨prog|
whnf_core__peel_done:
  addq 24(%rbp), %rsp
  jmp whnf_core__cont_key⸩

def c16 : Program := ⸨prog|
whnf_core__nl:
  callq spine_len
  cmpb $4, (%r15,%rdx,8)
  jne whnf_core__acc
  movq %rax, 56(%rbp)
  movq %rdx, 64(%rbp)
  movl 8(%r15,%rdx,8), %edi
  callq env_find
  testq %rax, %rax
  je whnf_core__acc
  cmpb $6, 0(%rax)
  jne whnf_core__acc
  movq 64(%rbp), %rcx
  movl 12(%r15,%rcx,8), %ecx
  movl 12(%rax), %esi
  movl (%rdx,%rsi,8), %esi
  cmpq %rsi, 8(%r15,%rcx,8)
  jne whnf_core__acc
  movl 24(%rax), %esi
  subq 56(%rbp), %rsi
  jb whnf_core__acc
  cmpq 16(%rbp), %rsi
  jae whnf_core__acc
  movq %rax, 40(%rbp)
  movq %rdx, 48(%rbp)
  movq %rsi, 56(%rbp)
  movq %rcx, 64(%rbp)
  movl 32(%rbp), %edi
  movq %r13, %rsi
  xorl %edx, %edx
  movq 56(%rbp), %rcx
  addq $1, %rcx
  callq mk_app_n
  movq %rax, 32(%rbp)
  movq 40(%rbp), %rax
  movl 24(%rax), %eax
  addq $1, %rax
  leaq 15(,%rax,4), %rcx
  andq $-16, %rcx
  movq %rsp, %r8
  subq 56(%r14), %r8
  jb cl_exhausted
  cmpq %r8, %rcx
  ja cl_exhausted⸩

def c17 : Program := ⸨prog|
whnf_core__buf_iota:
  subq %rcx, %rsp
  movq %rcx, 72(%rbp)
  movl 32(%rbp), %edi
  movq %rsp, %rsi
  movq 40(%rbp), %rdx
  movl 24(%rdx), %edx
  addq $1, %rdx
  callq spine_fill
  movq 40(%rbp), %rdi
  movq 48(%rbp), %rsi
  movq 64(%rbp), %rdx
  movq %rsp, %rcx
  movl 24(%rdi), %r8d
  addq $1, %r8
  movq 0(%rbp), %r9
  callq iota_rec
  addq 72(%rbp), %rsp
  testq %rax, %rax
  je whnf_core__iota_none
  movl %eax, %edi
  movq %r13, %rsi
  movq 56(%rbp), %rdx
  addq $1, %rdx
  movq 16(%rbp), %rcx
  callq mk_app_n
  addq 24(%rbp), %rsp
  jmp whnf_core__cont_key⸩

def c18 : Program := ⸨prog|
whnf_core__iota_none:
  movl 32(%rbp), %edi
  movq %r13, %rsi
  movq 56(%rbp), %rdx
  addq $1, %rdx
  movq 16(%rbp), %rcx
  callq mk_app_n
  addq 24(%rbp), %rsp
  jmp whnf_core__done_key⸩

def c19 : Program := ⸨prog|
whnf_core__acc:
  movl 32(%rbp), %edi
  movq %r13, %rsi
  xorl %edx, %edx
  movq 16(%rbp), %rcx
  callq mk_app_n
  addq 24(%rbp), %rsp⸩

def c20 : Program := ⸨prog|
whnf_core__done_key:
  movl %eax, %r13d
  cmpl $0, 8(%rbp)
  jne whnf_core__finish
  cmpl %ebx, %r13d
  je whnf_core__finish⸩

def c21 : Program := ⸨prog|
whnf_core__done_push:
  movq %rsp, %r8
  subq 56(%r14), %r8
  jb cl_exhausted
  cmpq $16, %r8
  jb cl_exhausted⸩

def c22 : Program := ⸨prog|
whnf_core__push_done:
  subq $16, %rsp
  movl %ebx, (%rsp)
  addq $1, %r12
  jmp whnf_core__finish⸩

def c23 : Program := ⸨prog|
whnf_core__cont_key:
  cmpl $0, 8(%rbp)
  jne whnf_core__next
  movq %rsp, %r8
  subq 56(%r14), %r8
  jb cl_exhausted
  cmpq $16, %r8
  jb cl_exhausted⸩

def c24 : Program := ⸨prog|
whnf_core__push_cont:
  subq $16, %rsp
  movl %ebx, (%rsp)
  addq $1, %r12⸩

def c25 : Program := ⸨prog|
whnf_core__next:
  movl %eax, %ebx
  jmp whnf_core__loop⸩

def c26 : Program := ⸨prog|
whnf_core__proj:
  cmpl $0, 8(%rbp)
  jne whnf_core__proj_go
  movl %ebx, %edi
  callq kr_wcore_get
  testl %eax, %eax
  je whnf_core__proj_go
  movl %eax, %r13d
  jmp whnf_core__finish⸩

def c27 : Program := ⸨prog|
whnf_core__proj_go:
  movl 12(%r15,%rbx,8), %edi
  cmpl $0, 8(%rbp)
  jne whnf_core__proj_cheap
  movq 0(%rbp), %rsi
  callq whnf
  jmp whnf_core__proj_c⸩

def c28 : Program := ⸨prog|
whnf_core__proj_cheap:
  movl $1, %esi
  movq 0(%rbp), %rdx
  callq whnf_core⸩

def c29 : Program := ⸨prog|
whnf_core__proj_c:
  movl %eax, %edx
  movl 8(%r15,%rbx,8), %edi
  movq 24(%r15,%rbx,8), %rsi
  movq 0(%rbp), %rcx
  callq reduce_proj
  testq %rax, %rax
  jne whnf_core__cont_key
  movl %ebx, %r13d
  cmpl $0, 8(%rbp)
  jne whnf_core__finish
  jmp whnf_core__done_push⸩

def c30 : Program := ⸨prog|
whnf_core__let:
  cmpl $0, 8(%rbp)
  jne whnf_core__let_go
  movl %ebx, %edi
  callq kr_wcore_get
  testl %eax, %eax
  je whnf_core__let_go
  movl %eax, %r13d
  jmp whnf_core__finish⸩

def c31 : Program := ⸨prog|
whnf_core__let_go:
  movl 24(%r15,%rbx,8), %edi
  movl 12(%r15,%rbx,8), %esi
  xorl %edx, %edx
  callq inst1_m
  jmp whnf_core__cont_key⸩

def c32 : Program := ⸨prog|
whnf_core__finish:
  testq %r12, %r12
  je whnf_core__ret⸩

def c33 : Program := ⸨prog|
whnf_core__store:
  movl (%rsp), %edi
  movl %r13d, %esi
  callq kr_wcore_put
  addq $16, %rsp
  subq $1, %r12
  jne whnf_core__store⸩

def c34 : Program := ⸨prog|
whnf_core__ret:
  movl %r13d, %eax
  addq $88, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ c13 ++ c14 ++ c15 ++ c16 ++ c17 ++ c18 ++ c19 ++ c20 ++ c21 ++ c22 ++ c23 ++ c24 ++ c25 ++ c26 ++ c27 ++ c28 ++ c29 ++ c30 ++ c31 ++ c32 ++ c33 ++ c34

set_option maxRecDepth 20000 in
theorem code_eq_text : code = ConLecheX86.Text.G7c1.fn.whnf_core := by rfl

end ConLecheX86.Prove.F7.WhnfCore
