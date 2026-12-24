import Kraken.X64.Parser
import X86WP.Core
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.EtaCert

/-- `eta_cert:` (12 instructions). -/
def b0 : Program := ⸨prog|
eta_cert:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movl %edi, %ebx
  movl %esi, %ebp
  movl %edx, %r12d
  movq %rcx, %r13
  movl %r12d, %edx⸩

/-- `eta_cert__hd:` (5 instructions). -/
def b1 : Program := ⸨prog|
eta_cert__hd:
  movzbl 0(%r15,%rdx,4), %ecx
  cmpl $5, %ecx
  jne eta_cert__hd_end
  movl 4(%r15,%rdx,4), %edx
  jmp eta_cert__hd⸩

/-- `eta_cert__hd_end:` (57 instructions). -/
def b2 : Program := ⸨prog|
eta_cert__hd_end:
  cmpl $6, %ecx
  je eta_cert__false
  cmpl $8, %ecx
  je eta_cert__false
  cmpl $1, %ecx
  je eta_cert__false
  movl %r12d, %edi
  movl $1, %esi
  movq %r13, %rdx
  callq infer
  movl %eax, %edi
  movq %r13, %rsi
  callq whnf
  movzbl 0(%r15,%rax,4), %ecx
  cmpl $7, %ecx
  jne eta_cert__false
  movl 8(%r15,%rax,4), %ecx
  movq %rcx, 0(%rsp)
  movl 4(%r15,%rax,4), %edi
  movl %ebx, %esi
  movq %r13, %rdx
  callq defeq
  testl %eax, %eax
  je eta_cert__false
  movq %r13, %rdi
  movl %ebx, %esi
  xorl %edx, %edx
  callq ctx_open
  movq %rax, 8(%rsp)
  movl %ebp, %edi
  movl %eax, %esi
  xorl %edx, %edx
  callq inst1_m
  movl %eax, %ebp
  movl %r12d, %edi
  movq 8(%rsp), %rsi
  callq st_mk_app
  movl %ebp, %edi
  movl %eax, %esi
  leaq 1(%r13), %rdx
  callq defeq
  testl %eax, %eax
  je eta_cert__false
  movl %ebp, %edi
  xorl %esi, %esi
  leaq 1(%r13), %rdx
  callq infer
  movl %eax, %ebx
  movq 0(%rsp), %rdi
  movq 8(%rsp), %rsi
  xorl %edx, %edx
  callq inst1_m
  movl %ebx, %edi
  movl %eax, %esi
  leaq 1(%r13), %rdx
  callq defeq
  jmp eta_cert__out⸩

/-- `eta_cert__false:` (1 instructions). -/
def b3 : Program := ⸨prog|
eta_cert__false:
  xorl %eax, %eax⸩

/-- `eta_cert__out:` (6 instructions). -/
def b4 : Program := ⸨prog|
eta_cert__out:
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

end ConLecheX86.F2.Prove.F7.EtaCert

namespace ConLecheX86.F2.Prove.F7.StructEtaFull

/-- `struct_eta_full:` (71 instructions). -/
def b0 : Program := ⸨prog|
struct_eta_full:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $72, %rsp
  movq %rsp, %rbp
  movl %edi, %ebx
  movl %esi, %esi
  movq %rsi, 0(%rbp)
  movq %rdx, 8(%rbp)
  callq spine_len
  movq %rax, 16(%rbp)
  movzbl 0(%r15,%rdx,4), %ecx
  cmpl $4, %ecx
  jne struct_eta_full__false
  movl 12(%r15,%rdx,4), %r12d
  movl 8(%r15,%rdx,4), %edi
  movq %rdi, 24(%rbp)
  callq env_find
  testq %rax, %rax
  je struct_eta_full__false
  cmpb $5, 0(%rax)
  jne struct_eta_full__false
  movl 24(%rax), %ecx
  movl 28(%rax), %esi
  addq %rsi, %rcx
  cmpq %rcx, 16(%rbp)
  jne struct_eta_full__false
  movl 12(%rax), %ecx
  leaq (%rdx,%rcx,8), %r13
  movq 0(%rbp), %rdi
  movl $1, %esi
  movq 8(%rbp), %rdx
  callq infer
  movl %eax, %edi
  movq 8(%rbp), %rsi
  callq whnf
  movl %eax, %edi
  movq %rdi, 56(%rbp)
  callq spine_len
  movzbl 0(%r15,%rdx,4), %ecx
  cmpl $4, %ecx
  jne struct_eta_full__false
  movq %rax, 40(%rbp)
  movl 12(%r15,%rdx,4), %esi
  movq %rsi, 64(%rbp)
  movl 8(%r15,%rdx,4), %edi
  movq %rdi, 32(%rbp)
  callq env_find_table
  testq %rax, %rax
  je struct_eta_full__false
  testl $65536, 0(%rdx)
  je struct_eta_full__false
  movl 0(%rax), %esi
  cmpq 24(%rbp), %rsi
  jne struct_eta_full__false
  movl 8(%rax), %esi
  cmpq 40(%rbp), %rsi
  jne struct_eta_full__false
  movl 4(%rax), %esi
  movq %rsi, 48(%rbp)
  movl 12(%rdx), %esi
  leaq (%rcx,%rsi,8), %rsi
  movl (%rsi), %ecx
  movq 64(%rbp), %rdi
  cmpq 8(%r15,%rdi,4), %rcx
  jne struct_eta_full__false
  cmpl (%r13), %ecx
  jne struct_eta_full__false⸩

/-- `struct_eta_full__lps:` (7 instructions). -/
def b1 : Program := ⸨prog|
struct_eta_full__lps:
  testq %rcx, %rcx
  je struct_eta_full__lps_ok
  movl (%rsi,%rcx,4), %edx
  cmpl (%r13,%rcx,4), %edx
  jne struct_eta_full__false
  subq $1, %rcx
  jmp struct_eta_full__lps⸩

/-- `struct_eta_full__lps_ok:` (32 instructions). -/
def b2 : Program := ⸨prog|
struct_eta_full__lps_ok:
  movl %r12d, %edi
  movq 64(%rbp), %rsi
  callq lvl_equiv_list
  cmpl $2, %eax
  je cl_decline
  testl %eax, %eax
  je struct_eta_full__false
  movq 16(%rbp), %rcx
  addq 40(%rbp), %rcx
  addq 48(%rbp), %rcx
  leaq 15(,%rcx,4), %rcx
  andq $-16, %rcx
  movq %rsp, %rax
  subq 56(%r14), %rax
  jb cl_exhausted
  cmpq %rcx, %rax
  jb cl_exhausted
  subq %rcx, %rsp
  movq %rcx, %r13
  movl %ebx, %edi
  movq %rsp, %rsi
  movq 16(%rbp), %rdx
  callq spine_fill
  movq 56(%rbp), %rdi
  movq 16(%rbp), %rax
  leaq (%rsp,%rax,4), %rsi
  movq 40(%rbp), %rdx
  callq spine_fill
  movq 40(%rbp), %r12
  cmpq 16(%rbp), %r12
  jbe struct_eta_full__m
  movq 16(%rbp), %r12⸩

/-- `struct_eta_full__m:` (11 instructions). -/
def b3 : Program := ⸨prog|
struct_eta_full__m:
  movq %rsp, %rdi
  movq 16(%rbp), %rax
  leaq (%rsp,%rax,4), %rsi
  movq %r12, %rdx
  movq 8(%rbp), %rcx
  callq defeq_list
  testl %eax, %eax
  je struct_eta_full__false_buf
  cmpq 40(%rbp), %r12
  jne struct_eta_full__false_buf
  xorl %ebx, %ebx⸩

/-- `struct_eta_full__proj:` (12 instructions). -/
def b4 : Program := ⸨prog|
struct_eta_full__proj:
  cmpq 48(%rbp), %rbx
  je struct_eta_full__proj_done
  movq 32(%rbp), %rdi
  movq %rbx, %rsi
  movq 0(%rbp), %rdx
  callq st_mk_proj
  movq 16(%rbp), %rcx
  addq 40(%rbp), %rcx
  addq %rbx, %rcx
  movl %eax, (%rsp,%rcx,4)
  addq $1, %rbx
  jmp struct_eta_full__proj⸩

/-- `struct_eta_full__proj_done:` (6 instructions). -/
def b5 : Program := ⸨prog|
struct_eta_full__proj_done:
  movq 16(%rbp), %rbx
  subq %r12, %rbx
  movq %rbx, %rdx
  cmpq 48(%rbp), %rdx
  jbe struct_eta_full__n2
  movq 48(%rbp), %rdx⸩

/-- `struct_eta_full__n2:` (12 instructions). -/
def b6 : Program := ⸨prog|
struct_eta_full__n2:
  leaq (%rsp,%r12,4), %rdi
  movq 16(%rbp), %rax
  addq 40(%rbp), %rax
  leaq (%rsp,%rax,4), %rsi
  movq 8(%rbp), %rcx
  callq defeq_list
  testl %eax, %eax
  je struct_eta_full__false_buf
  cmpq 48(%rbp), %rbx
  jne struct_eta_full__false_buf
  movl $1, %eax
  jmp struct_eta_full__out_buf⸩

/-- `struct_eta_full__false_buf:` (1 instructions). -/
def b7 : Program := ⸨prog|
struct_eta_full__false_buf:
  xorl %eax, %eax⸩

/-- `struct_eta_full__out_buf:` (2 instructions). -/
def b8 : Program := ⸨prog|
struct_eta_full__out_buf:
  addq %r13, %rsp
  jmp struct_eta_full__out⸩

/-- `struct_eta_full__false:` (1 instructions). -/
def b9 : Program := ⸨prog|
struct_eta_full__false:
  xorl %eax, %eax⸩

/-- `struct_eta_full__out:` (6 instructions). -/
def b10 : Program := ⸨prog|
struct_eta_full__out:
  addq $72, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10

end ConLecheX86.F2.Prove.F7.StructEtaFull

namespace ConLecheX86.F2.Prove.F7.StructEtaExpand

/-- `struct_eta_expand:` (12 instructions). -/
def b0 : Program := ⸨prog|
struct_eta_expand:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movl %edi, %ebx
  movl %esi, %ebp
  movl %edx, %r12d
  movq %rcx, %r13
  movq %r8, 0(%rsp)⸩

/-- `struct_eta_expand__loop:` (26 instructions). -/
def b1 : Program := ⸨prog|
struct_eta_expand__loop:
  testq %r13, %r13
  je struct_eta_expand__full
  movzbl 0(%r15,%r12,4), %ecx
  cmpl $7, %ecx
  jne struct_eta_expand__false
  movq 0(%rsp), %rdi
  movl 4(%r15,%r12,4), %esi
  xorl %edx, %edx
  callq ctx_open
  movq %rax, 8(%rsp)
  movl 8(%r15,%r12,4), %edi
  movl %eax, %esi
  xorl %edx, %edx
  callq inst1_m
  movl %eax, %r12d
  movl %ebx, %edi
  movq 8(%rsp), %rsi
  callq st_mk_app
  movl %eax, %ebx
  movl %ebp, %edi
  movq 8(%rsp), %rsi
  callq st_mk_app
  movl %eax, %ebp
  addq $1, 0(%rsp)
  subq $1, %r13
  jmp struct_eta_expand__loop⸩

/-- `struct_eta_expand__full:` (5 instructions). -/
def b2 : Program := ⸨prog|
struct_eta_expand__full:
  movl %ebx, %edi
  movl %ebp, %esi
  movq 0(%rsp), %rdx
  callq struct_eta_full
  jmp struct_eta_expand__out⸩

/-- `struct_eta_expand__false:` (1 instructions). -/
def b3 : Program := ⸨prog|
struct_eta_expand__false:
  xorl %eax, %eax⸩

/-- `struct_eta_expand__out:` (6 instructions). -/
def b4 : Program := ⸨prog|
struct_eta_expand__out:
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

end ConLecheX86.F2.Prove.F7.StructEtaExpand

namespace ConLecheX86.F2.Prove.F7.StructEtaCert

/-- `struct_eta_cert:` (40 instructions). -/
def b0 : Program := ⸨prog|
struct_eta_cert:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movl %edi, %ebx
  movl %esi, %ebp
  movq %rdx, %r12
  callq spine_len
  movzbl 0(%r15,%rdx,4), %ecx
  cmpl $4, %ecx
  jne struct_eta_cert__false
  movl 8(%r15,%rdx,4), %r13d
  movq %rax, 0(%rsp)
  movl %r13d, %edi
  callq env_find
  testq %rax, %rax
  je struct_eta_cert__false
  cmpb $5, 0(%rax)
  jne struct_eta_cert__false
  movl 24(%rax), %ecx
  movl 28(%rax), %esi
  addq %rsi, %rcx
  movq 0(%rsp), %rdx
  cmpq %rcx, %rdx
  je struct_eta_cert__full
  ja struct_eta_cert__false
  subq %rdx, %rcx
  movq %rcx, 0(%rsp)
  movl 20(%rax), %edi
  callq env_find_table
  testq %rax, %rax
  je struct_eta_cert__false
  testl $65536, 0(%rdx)
  je struct_eta_cert__false
  cmpl 0(%rax), %r13d
  jne struct_eta_cert__false
  movl %ebp, %edx⸩

/-- `struct_eta_cert__hd:` (5 instructions). -/
def b1 : Program := ⸨prog|
struct_eta_cert__hd:
  movzbl 0(%r15,%rdx,4), %ecx
  cmpl $5, %ecx
  jne struct_eta_cert__hd_end
  movl 4(%r15,%rdx,4), %edx
  jmp struct_eta_cert__hd⸩

/-- `struct_eta_cert__hd_end:` (28 instructions). -/
def b2 : Program := ⸨prog|
struct_eta_cert__hd_end:
  cmpl $6, %ecx
  je struct_eta_cert__false
  cmpl $8, %ecx
  je struct_eta_cert__false
  cmpl $1, %ecx
  je struct_eta_cert__false
  movl %ebx, %edi
  movl $1, %esi
  movq %r12, %rdx
  callq infer
  movl %eax, %r13d
  movl %ebp, %edi
  movl $1, %esi
  movq %r12, %rdx
  callq infer
  movl %eax, %edi
  movl %r13d, %esi
  movq %r12, %rdx
  callq defeq
  testl %eax, %eax
  je struct_eta_cert__false
  movl %ebx, %edi
  movl %ebp, %esi
  movl %r13d, %edx
  movq 0(%rsp), %rcx
  movq %r12, %r8
  callq struct_eta_expand
  jmp struct_eta_cert__out⸩

/-- `struct_eta_cert__full:` (5 instructions). -/
def b3 : Program := ⸨prog|
struct_eta_cert__full:
  movl %ebx, %edi
  movl %ebp, %esi
  movq %r12, %rdx
  callq struct_eta_full
  jmp struct_eta_cert__out⸩

/-- `struct_eta_cert__false:` (1 instructions). -/
def b4 : Program := ⸨prog|
struct_eta_cert__false:
  xorl %eax, %eax⸩

/-- `struct_eta_cert__out:` (6 instructions). -/
def b5 : Program := ⸨prog|
struct_eta_cert__out:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5

end ConLecheX86.F2.Prove.F7.StructEtaCert
