import Kraken.X64.Parser
import X86WP.Core
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Code.IbTargetAbs

def t0 : Program := ⸨prog|
ib_target_abs:
  testb $1, 96(%r14)
  jne ib_target_abs_b⸩

/-- `ib_target_abs:` (20 instructions). -/
def b0 : Program := ⸨prog|
ib_target_abs__door:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  pushq %rdi
  pushq %rsi
  pushq %rdx
  pushq %rcx
  subq $56, %rsp
  movq 48(%rsi), %rax
  addq $0, %rax
  movq %rax, 0(%rsp)
  movl 0(%rsi), %eax
  movq %rax, 8(%rsp)
  movl 28(%rsi), %eax
  movq %rax, 16(%rsp)
  movq %rdx, 24(%rsp)
  movq %rcx, 32(%rsp)
  addl $65536, 3640(%r14)
  jb ib_target_abs__wrap⸩

/-- `ib_target_abs__run:` (17 instructions). -/
def b1 : Program := ⸨prog|
ib_target_abs__run:
  movl 3908(%r14), %eax
  movl %eax, 40(%rsp)
  movl $0, 3908(%r14)
  movq %rsp, %r13
  leaq -8(%rsp), %rax
  movq %rax, 3920(%r14)
  callq ib_target_abs_go
  cmpq $0, 3920(%r14)
  je ib_target_abs__full
  movl 40(%rsp), %ecx
  movl %ecx, 3908(%r14)
  addq $88, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def b1n1 : Program := ⸨prog|
ib_target_abs__full:
  movl 40(%rsp), %ecx
  movl %ecx, 3908(%r14)
  subq $1, 96(%r14)
  addq $56, %rsp
  popq %rcx
  popq %rdx
  popq %rsi
  popq %rdi
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  jmp ib_target_abs_b⸩

/-- `ib_target_abs__wrap:` (2 instructions). -/
def b2 : Program := ⸨prog|
ib_target_abs__wrap:
  callq bw_clear
  jmp ib_target_abs__run⸩

def b2F : Program := ⸨prog|
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq⸩

/-- `ib_target_abs_go:` (17 instructions). -/
def b3 : Program := ⸨prog|
ib_target_abs_go:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movzbl 0(%r15,%rdi,4), %eax
  cmpl $5, %eax
  je ib_target_abs_go__memo
  cmpl $4, %eax
  je ib_target_abs_go__const
  cmpl $6, %eax
  je ib_target_abs_go__memo
  cmpl $7, %eax
  je ib_target_abs_go__memo
  cmpl $8, %eax
  je ib_target_abs_go__memo
  cmpl $11, %eax
  je ib_target_abs_go__memo
  movl %edi, %eax
  retq⸩

/-- `ib_target_abs_go__const:` (6 instructions). -/
def b4 : Program := ⸨prog|
ib_target_abs_go__const:
  movl 12(%r15,%rdi,4), %edx
  cmpq 16(%r13), %rdx
  jne ib_target_abs_go__keep
  movl 8(%r15,%rdi,4), %edx
  movq 0(%r13), %rcx
  xorl %r8d, %r8d⸩

/-- `ib_target_abs_go__name:` (7 instructions). -/
def b5 : Program := ⸨prog|
ib_target_abs_go__name:
  cmpq 8(%r13), %r8
  je ib_target_abs_go__keep
  cmpl 0(%rcx), %edx
  je ib_target_abs_go__found
  addq $40, %rcx
  addq $1, %r8
  jmp ib_target_abs_go__name⸩

/-- `ib_target_abs_go__found:` (5 instructions). -/
def b6 : Program := ⸨prog|
ib_target_abs_go__found:
  cmpq 32(%r13), %r8
  jae ib_target_abs_go__keep
  movq 24(%r13), %rcx
  movl 0(%rcx,%r8,4), %eax
  retq⸩

/-- `ib_target_abs_go__keep:` (2 instructions). -/
def b7 : Program := ⸨prog|
ib_target_abs_go__keep:
  movl %edi, %eax
  retq⸩

/-- `ib_target_abs_go__memo:` (11 instructions). -/
def b8 : Program := ⸨prog|
ib_target_abs_go__memo:
  movl 3640(%r14), %edx
  shlq $32, %rdx
  addq %rdi, %rdx
  imulq $-1640531535, %rdx, %rcx
  shrq $29, %rcx
  andl $262142, %ecx
  cmpq %rdx, 278921216(%r14,%rcx,8)
  jb ib_target_abs_go__miss
  ja ib_target_abs_go__over
  movl 278921224(%r14,%rcx,8), %eax
  retq⸩

/-- `ib_target_abs_go__miss:` (14 instructions). -/
def b9 : Program := ⸨prog|
ib_target_abs_go__miss:
  pushq %rdx
  pushq %rcx
  pushq %rbx
  pushq %rbp
  pushq %r12
  movl %edi, %ebx
  cmpl $5, %eax
  je ib_target_abs_go__app
  cmpl $6, %eax
  je ib_target_abs_go__lam
  cmpl $7, %eax
  je ib_target_abs_go__pi
  cmpl $8, %eax
  je ib_target_abs_go__let⸩

/-- `ib_target_abs_go__proj:` (7 instructions). -/
def b10 : Program := ⸨prog|
ib_target_abs_go__proj:
  movl 12(%r15,%rbx,4), %edi
  callq ib_target_abs_go
  movl 8(%r15,%rbx,4), %edi
  movq 24(%r15,%rbx,4), %rsi
  movl %eax, %edx
  callq st_mk_proj
  jmp ib_target_abs_go__out⸩

/-- `ib_target_abs_go__app:` (9 instructions). -/
def b11 : Program := ⸨prog|
ib_target_abs_go__app:
  movl 4(%r15,%rbx,4), %edi
  callq ib_target_abs_go
  movl %eax, %r12d
  movl 8(%r15,%rbx,4), %edi
  callq ib_target_abs_go
  movl %r12d, %edi
  movl %eax, %esi
  callq st_mk_app
  jmp ib_target_abs_go__out⸩

/-- `ib_target_abs_go__lam:` (9 instructions). -/
def b12 : Program := ⸨prog|
ib_target_abs_go__lam:
  movl 4(%r15,%rbx,4), %edi
  callq ib_target_abs_go
  movl %eax, %r12d
  movl 8(%r15,%rbx,4), %edi
  callq ib_target_abs_go
  movl %r12d, %edi
  movl %eax, %esi
  callq st_mk_lam
  jmp ib_target_abs_go__out⸩

/-- `ib_target_abs_go__pi:` (9 instructions). -/
def b13 : Program := ⸨prog|
ib_target_abs_go__pi:
  movl 4(%r15,%rbx,4), %edi
  callq ib_target_abs_go
  movl %eax, %r12d
  movl 8(%r15,%rbx,4), %edi
  callq ib_target_abs_go
  movl %r12d, %edi
  movl %eax, %esi
  callq st_mk_pi
  jmp ib_target_abs_go__out⸩

/-- `ib_target_abs_go__let:` (14 instructions). -/
def b14 : Program := ⸨prog|
ib_target_abs_go__let:
  movl 8(%r15,%rbx,4), %edi
  callq ib_target_abs_go
  movl %eax, %r12d
  movl 12(%r15,%rbx,4), %edi
  callq ib_target_abs_go
  shlq $32, %rax
  orq %rax, %r12
  movl 24(%r15,%rbx,4), %edi
  callq ib_target_abs_go
  movl %eax, %edx
  movl %r12d, %edi
  movq %r12, %rsi
  shrq $32, %rsi
  callq st_mk_let⸩

/-- `ib_target_abs_go__out:` (8 instructions). -/
def b15 : Program := ⸨prog|
ib_target_abs_go__out:
  popq %r12
  popq %rbp
  popq %rbx
  popq %rcx
  popq %rdx
  movq %rdx, 278921216(%r14,%rcx,8)
  movl %eax, 278921224(%r14,%rcx,8)
  retq⸩

def b16 : Program := ⸨prog|
ib_target_abs_go__over:
  callq wk_look
  testl %eax, %eax
  je ib_target_abs_go__again
  retq⸩

def b17 : Program := ⸨prog|
ib_target_abs_go__again:
  cmpl $-1, 3908(%r14)
  jae wk_own_full
  movzbl 0(%r15,%rdi,4), %eax
  jmp ib_target_abs_go__miss⸩

def code : Program := t0 ++ b0 ++ b1 ++ b1n1 ++ b2 ++ b2F ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17

end ConLecheX86.F2.Prove.F11.Code.IbTargetAbs
