import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Hand.Prove.F7.ProjLazy

set_option maxRecDepth 8192

/-- `proj_lazy:` (16 instructions). -/
def p0 : Program := ⸨prog|
proj_lazy:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $40, %rsp
  movq %rcx, 0(%rsp)
  movq %rsi, 8(%rsp)
  movq %rdx, 16(%rsp)
  movl %edi, %ebx
  movzbl (%r15,%rbx,4), %eax
  cmpl $5, %eax
  je proj_lazy__probe
  cmpl $4, %eax
  jne proj_lazy__none⸩

/-- `proj_lazy__probe:` (10 instructions). -/
def p0p : Program := ⸨prog|
proj_lazy__probe:
  movl %ebx, %edi
  movl $0, %esi
  callq kr_x_get
  testl %eax, %eax
  jne proj_lazy__none
  cmpb $5, (%r15,%rbx,4)
  je proj_lazy__app
  xorl %r12d, %r12d
  movl %ebx, %ebp
  jmp proj_lazy__def⸩

/-- `proj_lazy__app_sl_one:` (2 instructions). -/
def p1o : Program := ⸨prog|
proj_lazy__app_sl_one:
  addq $1, %r12
  jmp proj_lazy__app_k⸩

/-- `proj_lazy__app:` (2 instructions). -/
def p1 : Program := ⸨prog|
proj_lazy__app:
  movl %ebx, %edx
  xorl %r12d, %r12d⸩

/-- `proj_lazy__app_sl:` (7 instructions). -/
def p1w : Program := ⸨prog|
proj_lazy__app_sl:
  movl 4(%r15,%rdx,4), %edx
  cmpb $5, 0(%r15,%rdx,4)
  jne proj_lazy__app_sl_one
  movl 4(%r15,%rdx,4), %edx
  addq $2, %r12
  cmpb $5, 0(%r15,%rdx,4)
  je proj_lazy__app_sl⸩

/-- `proj_lazy__app_k:` (18 instructions). -/
def p1k : Program := ⸨prog|
proj_lazy__app_k:
  movl %edx, %ebp
  cmpb $4, (%r15,%rbp,4)
  jne proj_lazy__none
  cmpq $1, %r12
  je proj_lazy__k1
  cmpq $2, %r12
  jne proj_lazy__def
  movl 12(%r15,%rbp,4), %edx
  cmpq $0, 8(%r15,%rdx,4)
  jne proj_lazy__def
  movl 8(%r15,%rbp,4), %edx
  movzbl 20(%r15,%rdx,4), %eax
  andl $31, %eax
  subl $8, %eax
  jbe proj_lazy__def
  cmpl $16, %eax
  jbe proj_lazy__none
  jmp proj_lazy__def⸩

/-- `proj_lazy__k1:` (8 instructions). -/
def p2 : Program := ⸨prog|
proj_lazy__k1:
  movl 12(%r15,%rbp,4), %edx
  cmpq $0, 8(%r15,%rdx,4)
  jne proj_lazy__def
  movl 8(%r15,%rbp,4), %edx
  cmpl 8212(%r14), %edx
  je proj_lazy__none
  cmpl 8596(%r14), %edx
  je proj_lazy__none⸩

/-- `proj_lazy__def:` (6 instructions). -/
def p3 : Program := ⸨prog|
proj_lazy__def:
  movl 8(%r15,%rbp,4), %edi
  movl 16(%r15,%rdi,4), %eax
  testl %eax, %eax
  je proj_lazy__ef_b0
  movq 1248(%r14), %rdx
  leaq (%rdx,%rax,8), %rax⸩

/-- `proj_lazy__ef_b_k:` (11 instructions). -/
def p3k : Program := ⸨prog|
proj_lazy__ef_b_k:
  cmpb $2, 0(%rax)
  jne proj_lazy__none
  movl 12(%r15,%rbp,4), %ecx
  movl 12(%rax), %esi
  movl (%rdx,%rsi,8), %esi
  cmpq %rsi, 8(%r15,%rcx,4)
  jne proj_lazy__none
  movl 28(%r15,%rbp,4), %edi
  testl %edi, %edi
  jne proj_lazy__cv_k
  movl 20(%rax), %edi⸩

/-- `proj_lazy__cv_k:` (1 instructions). -/
def p3c : Program := ⸨prog|
proj_lazy__cv_k:
  movq %r12, %rsi⸩

/-- `proj_lazy__peel:` (2 instructions). -/
def p4 : Program := ⸨prog|
proj_lazy__peel:
  testq %rsi, %rsi
  je proj_lazy__body⸩

/-- `proj_lazy__peel_l:` (5 instructions). -/
def p4l : Program := ⸨prog|
proj_lazy__peel_l:
  cmpb $6, (%r15,%rdi,4)
  jne proj_lazy__none
  movl 8(%r15,%rdi,4), %edi
  subq $1, %rsi
  jne proj_lazy__peel_l⸩

/-- `proj_lazy__body:` (14 instructions). -/
def p5 : Program := ⸨prog|
proj_lazy__body:
  cmpb $10, (%r15,%rdi,4)
  je proj_lazy__none
  movl %edi, %edx
  movq %rdi, 24(%rsp)
  movq 8(%rsp), %rdi
  movq 16(%rsp), %rsi
  movq 0(%rsp), %rcx
  callq reduce_proj
  testq %rax, %rax
  je proj_lazy__none
  movl %eax, %r13d
  movq 24(%rsp), %rdi
  cmpb $5, (%r15,%rdi,4)
  jne proj_lazy__khead⸩

/-- `proj_lazy__kh_l:` (3 instructions). -/
def p5l : Program := ⸨prog|
proj_lazy__kh_l:
  movl 4(%r15,%rdi,4), %edi
  cmpb $5, 0(%r15,%rdi,4)
  je proj_lazy__kh_l⸩

/-- `proj_lazy__khead:` (9 instructions). -/
def p6 : Program := ⸨prog|
proj_lazy__khead:
  movl 8(%r15,%rdi,4), %edx
  cmpl 8212(%r14), %edx
  je proj_lazy__none
  movzbl 20(%r15,%rdx,4), %eax
  andl $31, %eax
  subl $8, %eax
  jbe proj_lazy__kok
  cmpl $16, %eax
  jbe proj_lazy__none⸩

/-- `proj_lazy__kok:` (11 instructions). -/
def p7 : Program := ⸨prog|
proj_lazy__kok:
  testq %r12, %r12
  je proj_lazy__closed
  movl %ebx, %edi
  callq asks_seen
  cmpl $1, %eax
  ja proj_lazy__none
  movl %eax, 32(%rsp)
  movl $0, 36(%rsp)
  cmpl $0, 28(%r15,%rbp,4)
  jne proj_lazy__lv_k
  testl %eax, %eax
  jne proj_lazy__whole⸩

/-- `proj_lazy__lv_f:` (7 instructions). -/
def p7o : Program := ⸨prog|
proj_lazy__lv_f:
  movl 8(%r15,%rbp,4), %edx
  cmpl $0, 16(%r15,%rdx,4)
  je proj_lazy__lv_two
  cmpw $-1, 2(%r15,%r13,4)
  je proj_lazy__lv_two
  movl %ebp, 36(%rsp)
  jmp proj_lazy__lv_k⸩

/-- `proj_lazy__lv_two:` (4 instructions). -/
def p7f : Program := ⸨prog|
proj_lazy__lv_two:
  movl %ebp, %edi
  movl %r13d, %esi
  callq asks_const_inst
  movl %eax, %r13d⸩

/-- `proj_lazy__lv_k:` (7 instructions). -/
def p7k : Program := ⸨prog|
proj_lazy__lv_k:
  leaq 15(,%r12,4), %rcx
  andq $-16, %rcx
  movq %rsp, %r8
  subq 56(%r14), %r8
  jb cl_exhausted
  cmpq %r8, %rcx
  ja cl_exhausted⸩

/-- `proj_lazy__buf:` (10 instructions). -/
def p8 : Program := ⸨prog|
proj_lazy__buf:
  subq %rcx, %rsp
  movq %rcx, %rbp
  movl %ebx, %edi
  movq %rsp, %rsi
  movq %r12, %rdx
  callq spine_fill
  movl %r13d, %edi
  cmpl $0, 32(%rsp,%rbp)
  je proj_lazy__walk
  movl 24(%rsp,%rbp), %edi⸩

/-- `proj_lazy__walk:` (6 instructions). -/
def p8w : Program := ⸨prog|
proj_lazy__walk:
  leaq (%rsp,%r12,4), %rsi
  movq %r12, %rdx
  movl 36(%rsp,%rbp), %ecx
  testl %ecx, %ecx
  jne proj_lazy__one
  callq asks_range_mc⸩

/-- `proj_lazy__walked:` (16 instructions). -/
def p8x : Program := ⸨prog|
proj_lazy__walked:
  addq %rbp, %rsp
  subq $9, 64(%r14)
  jb cl_exhausted
  cmpl $0, 32(%rsp)
  je proj_lazy__ret
  movl %eax, %r13d
  movl %ebx, %edi
  movl $0, %esi
  movl %eax, %edx
  callq kr_x_put
  movl %r13d, %edx
  movq 8(%rsp), %rdi
  movq 16(%rsp), %rsi
  movq 0(%rsp), %rcx
  callq reduce_proj
  jmp proj_lazy__ret⸩

/-- `proj_lazy__one:` (2 instructions). -/
def p8o : Program := ⸨prog|
proj_lazy__one:
  callq asks_inst_lr
  jmp proj_lazy__walked⸩

/-- `proj_lazy__closed:` (6 instructions). -/
def p9 : Program := ⸨prog|
proj_lazy__closed:
  cmpl $0, 28(%r15,%rbp,4)
  jne proj_lazy__closed_k
  movl %ebp, %edi
  movl %r13d, %esi
  callq asks_const_inst
  movl %eax, %r13d⸩

/-- `proj_lazy__closed_k:` (4 instructions). -/
def p9k : Program := ⸨prog|
proj_lazy__closed_k:
  movl %r13d, %eax
  subq $7, 64(%r14)
  jb cl_exhausted
  jmp proj_lazy__ret⸩

/-- `proj_lazy__none:` (1 instructions). -/
def p10 : Program := ⸨prog|
proj_lazy__none:
  xorl %eax, %eax⸩

/-- `proj_lazy__ret:` (6 instructions). -/
def p11 : Program := ⸨prog|
proj_lazy__ret:
  addq $40, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `proj_lazy__ef_b0:` (4 instructions). -/
def p12 : Program := ⸨prog|
proj_lazy__ef_b0:
  callq env_find
  testq %rax, %rax
  je proj_lazy__none
  jmp proj_lazy__ef_b_k⸩

/-- `proj_lazy__whole:` (4 instructions). -/
def p13 : Program := ⸨prog|
proj_lazy__whole:
  movl %ebp, %edi
  callq asks_const_val
  movl %eax, %edi
  movq %r12, %rsi⸩

/-- `proj_lazy__peel2:` (7 instructions). -/
def p13l : Program := ⸨prog|
proj_lazy__peel2:
  cmpb $6, (%r15,%rdi,4)
  jne proj_lazy__none
  movl 8(%r15,%rdi,4), %edi
  subq $1, %rsi
  jne proj_lazy__peel2
  movq %rdi, 24(%rsp)
  jmp proj_lazy__lv_k⸩

/-- The blocks of `proj_lazy`, in the file's order. -/
def codePL : Program := p0 ++ p0p ++ p1o ++ p1 ++ p1w ++ p1k ++ p2 ++ p3 ++ p3k ++ p3c ++ p4 ++ p4l ++ p5 ++ p5l ++ p6 ++ p7 ++ p7o ++ p7f ++ p7k ++ p8 ++ p8w ++ p8x ++ p8o ++ p9 ++ p9k ++ p10 ++ p11 ++ p12 ++ p13 ++ p13l

end ConLecheX86.Hand.Prove.F7.ProjLazy
