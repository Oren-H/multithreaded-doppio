import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53

/-- `ib_target_k53:` (73 instructions). -/
def b0 : Program := ⸨prog|
ib_target_k53:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $120, %rsp
  movq %rdi, %rbx
  movq %rdx, %rbp
  movq %rsi, 0(%rsp)
  movq %rcx, 8(%rsp)
  movq %r8, 16(%rsp)
  movq %r9, 24(%rsp)
  movq 944(%r14), %rax
  movq %rax, 32(%rsp)
  movq %r8, %rdi
  movq %r9, %rsi
  shrq $32, %rsi
  callq ib_strip_pis
  testq %rax, %rax
  je ib_target_k53__false
  movq %rax, 40(%rsp)
  movq %rdx, %rdi
  movq 16(%rsp), %rsi
  callq ib_target_k53_erase
  movq %rax, 48(%rsp)
  movq 8(%rsp), %rdi
  movq 16(%rsp), %rsi
  callq ib_target_k53_erase
  movq %rax, %rdx
  movq 48(%rsp), %rdi
  movq 16(%rsp), %rsi
  movq %rsi, %rcx
  callq lps_eq
  testl %eax, %eax
  je ib_target_k53__false
  movq 40(%rsp), %rdi
  callq spine_len
  movq %rax, 64(%rsp)
  movq %rdx, 56(%rsp)
  movl 24(%rsp), %edi
  callq spine_len
  movq %rdx, 72(%rsp)
  movq 56(%rsp), %rcx
  movzbl 0(%r15,%rcx,4), %r8d
  cmpl $4, %r8d
  jne ib_target_k53__false
  movzbl 0(%r15,%rdx,4), %r8d
  cmpl $4, %r8d
  jne ib_target_k53__false
  movl 8(%r15,%rcx,4), %r8d
  cmpl 8(%r15,%rdx,4), %r8d
  jne ib_target_k53__false
  cmpq 64(%rsp), %rax
  jne ib_target_k53__false
  leaq 0(,%rax,4), %rdi
  callq ib_alloc
  movq %rax, 80(%rsp)
  movq 40(%rsp), %rdi
  movq %rax, %rsi
  movq 64(%rsp), %rdx
  callq spine_fill
  movq 64(%rsp), %rdi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, 112(%rsp)
  movl 24(%rsp), %edi
  movq %rax, %rsi
  movq 64(%rsp), %rdx
  callq spine_fill
  movl 8(%rbp), %eax
  movq 64(%rsp), %rcx
  cmpq %rcx, %rax
  jbe ib_target_k53__d
  movq %rcx, %rax⸩

/-- `ib_target_k53__d:` (26 instructions). -/
def b1 : Program := ⸨prog|
ib_target_k53__d:
  movq %rax, 88(%rsp)
  movq 80(%rsp), %rdi
  leaq 0(%rdi,%rax,4), %rdi
  movq 64(%rsp), %rsi
  subq %rax, %rsi
  callq ib_target_k53_erase
  movq %rax, %r12
  movq 88(%rsp), %rax
  movq 112(%rsp), %rdi
  leaq 0(%rdi,%rax,4), %rdi
  movq 64(%rsp), %rsi
  subq %rax, %rsi
  movq %rsi, %r13
  callq ib_target_k53_erase
  movq %rax, %rdx
  movq %r12, %rdi
  movq %r13, %rsi
  movq %r13, %rcx
  callq lps_eq
  testl %eax, %eax
  je ib_target_k53__false
  movq 56(%rsp), %rax
  movl 8(%r15,%rax,4), %edi
  movl 12(%r15,%rax,4), %esi
  callq st_mk_const
  xorl %r12d, %r12d⸩

/-- `ib_target_k53__app:` (8 instructions). -/
def b2 : Program := ⸨prog|
ib_target_k53__app:
  cmpq 88(%rsp), %r12
  je ib_target_k53__apped
  movl %eax, %edi
  movq 80(%rsp), %rcx
  movl 0(%rcx,%r12,4), %esi
  callq st_mk_app
  addq $1, %r12
  jmp ib_target_k53__app⸩

/-- `ib_target_k53__apped:` (8 instructions). -/
def b3 : Program := ⸨prog|
ib_target_k53__apped:
  movq %rax, 96(%rsp)
  movl 0(%rbx), %edi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, 104(%rsp)
  movq 48(%rbx), %rsi
  movl 0(%rbx), %edi
  xorl %ecx, %ecx⸩

/-- `ib_target_k53__names:` (7 instructions). -/
def b4 : Program := ⸨prog|
ib_target_k53__names:
  cmpq %rdi, %rcx
  je ib_target_k53__named
  movl 0(%rsi), %edx
  movl %edx, 0(%rax,%rcx,4)
  addq $40, %rsi
  addq $1, %rcx
  jmp ib_target_k53__names⸩

/-- `ib_target_k53__named:` (17 instructions). -/
def b5 : Program := ⸨prog|
ib_target_k53__named:
  movq 104(%rsp), %rdi
  movl 0(%rbx), %esi
  xorl %edx, %edx
  xorl %ecx, %ecx
  movl 96(%rsp), %r8d
  callq ib_nest_occ
  testl %eax, %eax
  je ib_target_k53__false
  movq %rbx, %rdi
  movq 0(%rsp), %rsi
  movq %rbp, %rdx
  movq 56(%rsp), %rax
  movl 12(%r15,%rax,4), %ecx
  movq 80(%rsp), %r8
  movq 88(%rsp), %r9
  callq ib_target_class_match
  jmp ib_target_k53__ret⸩

/-- `ib_target_k53__false:` (1 instructions). -/
def b6 : Program := ⸨prog|
ib_target_k53__false:
  xorl %eax, %eax⸩

/-- `ib_target_k53__ret:` (8 instructions). -/
def b7 : Program := ⸨prog|
ib_target_k53__ret:
  movq 32(%rsp), %rcx
  movq %rcx, 944(%r14)
  addq $120, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `ib_target_k53_erase:` (16 instructions). -/
def b8 : Program := ⸨prog|
ib_target_k53_erase:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $40, %rsp
  movq %rdi, %rbx
  movq %rsi, %rbp
  movq $2, 0(%rsp)
  movq $0, 8(%rsp)
  movq $0, 16(%rsp)
  movq $0, 24(%rsp)
  movq $0, 32(%rsp)
  leaq 0(,%rsi,4), %rdi
  callq ib_alloc
  movq %rax, %r12
  xorl %r13d, %r13d⸩

/-- `ib_target_k53_erase__loop:` (8 instructions). -/
def b9 : Program := ⸨prog|
ib_target_k53_erase__loop:
  cmpq %rbp, %r13
  je ib_target_k53_erase__done
  movq %rsp, %rdi
  movl 0(%rbx,%r13,4), %esi
  callq ib_replace_fvars
  movl %eax, 0(%r12,%r13,4)
  addq $1, %r13
  jmp ib_target_k53_erase__loop⸩

/-- `ib_target_k53_erase__done:` (7 instructions). -/
def b10 : Program := ⸨prog|
ib_target_k53_erase__done:
  movq %r12, %rax
  addq $40, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `ib_target_ctor_at:` (4 instructions). -/
def b11 : Program := ⸨prog|
ib_target_ctor_at:
  cmpl $4294967295, 16(%rdi)
  je ib_target_ctor_at__outside
  movl 4(%rsi), %eax
  retq⸩

/-- `ib_target_ctor_at__outside:` (11 instructions). -/
def b12 : Program := ⸨prog|
ib_target_ctor_at__outside:
  subq $8, %rsp
  movl 4(%rsi), %ecx
  movq 16(%rsi), %r8
  movl 4(%rdi), %eax
  leaq 16(%r15,%rax,4), %rsi
  movl 8(%r15,%rax,4), %eax
  movl 0(%r8), %edx
  leaq 4(%r8), %rdi
  cmpq %rax, %rdx
  jbe ib_target_ctor_at__n
  movq %rax, %rdx⸩

/-- `ib_target_ctor_at__n:` (3 instructions). -/
def b13 : Program := ⸨prog|
ib_target_ctor_at__n:
  callq inst_lparams
  addq $8, %rsp
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13

set_option maxRecDepth 16384 in
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_target_k53 := by rfl

end ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53
