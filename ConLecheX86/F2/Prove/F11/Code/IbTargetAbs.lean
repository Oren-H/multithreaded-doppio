import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Code.IbTargetAbs

/-- `ib_target_abs:` (13 instructions). -/
def b0 : Program := ⸨prog|
ib_target_abs:
  pushq %r13
  subq $48, %rsp
  movq 48(%rsi), %rax
  addq $0, %rax
  movq %rax, 0(%rsp)
  movl 0(%rsi), %eax
  movq %rax, 8(%rsp)
  movl 28(%rsi), %eax
  movq %rax, 16(%rsp)
  movq %rdx, 24(%rsp)
  movq %rcx, 32(%rsp)
  addl $1, 532(%r14)
  jb ib_target_abs__wrap⸩

/-- `ib_target_abs__run:` (5 instructions). -/
def b1 : Program := ⸨prog|
ib_target_abs__run:
  movq %rsp, %r13
  callq ib_target_abs_go
  addq $48, %rsp
  popq %r13
  retq⸩

/-- `ib_target_abs__wrap:` (2 instructions). -/
def b2 : Program := ⸨prog|
ib_target_abs__wrap:
  callq walk_wrap
  jmp ib_target_abs__run⸩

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

/-- `ib_target_abs_go__memo:` (14 instructions). -/
def b8 : Program := ⸨prog|
ib_target_abs_go__memo:
  movl %edi, %edx
  movabsq $11400714819323198485, %rcx
  imulq %rdx, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq 928(%r14), %rcx
  addq $13631488, %rcx
  cmpq %rdx, 0(%rcx)
  jne ib_target_abs_go__miss
  movl 532(%r14), %r9d
  cmpl %r9d, 8(%rcx)
  jne ib_target_abs_go__miss
  movl 12(%rcx), %eax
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

/-- `ib_target_abs_go__out:` (10 instructions). -/
def b15 : Program := ⸨prog|
ib_target_abs_go__out:
  popq %r12
  popq %rbp
  popq %rbx
  popq %rcx
  popq %rdx
  movq %rdx, 0(%rcx)
  movl 532(%r14), %r9d
  movl %r9d, 8(%rcx)
  movl %eax, 12(%rcx)
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_target_abs := by rfl

end ConLecheX86.F2.Prove.F11.Code.IbTargetAbs
