import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.Version14

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.M2c.Code

/-- `ctor_view:` (16 instructions). -/
def b0 : Program := ⸨prog|
ctor_view:
  pushq %rbx
  movl %edi, %ebx
  callq spine_len
  cmpb $4, 0(%r15,%rdx,4)
  jne ctor_view__stuck
  movl 8(%r15,%rdx,4), %edi
  callq env_find
  testq %rax, %rax
  je ctor_view__stuck
  cmpb $5, 0(%rax)
  jne ctor_view__stuck
  movq %rdx, %rcx
  movq %rax, %rdx
  movl %ebx, %eax
  popq %rbx
  retq⸩

/-- `ctor_view__stuck:` (4 instructions). -/
def b1 : Program := ⸨prog|
ctor_view__stuck:
  xorl %edx, %edx
  movl %ebx, %eax
  popq %rbx
  retq⸩

/-- `major_to_ctor:` (70 instructions). -/
def c0 : Program := ⸨prog|
major_to_ctor:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $136, %rsp
  movq %rsp, %rbp
  movq %rdi, 0(%rbp)
  movq %rsi, 8(%rbp)
  movq %rdx, 16(%rbp)
  movq %rcx, 24(%rbp)
  movl %edx, %edi
  callq ctor_view
  testq %rdx, %rdx
  jne major_to_ctor__ret
  movq 0(%rbp), %rax
  cmpl $1, 32(%rax)
  jne major_to_ctor__stuck
  movl 36(%rax), %ecx
  movq 8(%rbp), %rdx
  leaq (%rdx,%rcx,8), %rcx
  movl 0(%rcx), %edi
  movq %rdi, 80(%rbp)
  callq env_find
  testq %rax, %rax
  je major_to_ctor__stuck
  cmpb $5, 0(%rax)
  jne major_to_ctor__stuck
  movq %rax, 32(%rbp)
  movq %rdx, 40(%rbp)
  movl 24(%rax), %ecx
  movq %rcx, 96(%rbp)
  movl 20(%rax), %edi
  movq %rdi, 88(%rbp)
  callq env_find
  testq %rax, %rax
  je major_to_ctor__stuck
  cmpb $4, 0(%rax)
  jne major_to_ctor__stuck
  movq %rax, 48(%rbp)
  movq %rdx, 56(%rbp)
  movq $0, 72(%rbp)
  movq $0, 104(%rbp)
  movq 0(%rbp), %rax
  testl $256, 0(%rax)
  jne major_to_ctor__tmaj
  movq 88(%rbp), %rdi
  callq env_find_table
  movq %rax, 72(%rbp)
  testq %rax, %rax
  je major_to_ctor__stuck
  movq 48(%rbp), %rcx
  testl $65536, 0(%rcx)
  je major_to_ctor__stuck
  movl 0(%rax), %edx
  cmpq 80(%rbp), %rdx
  jne major_to_ctor__stuck
  movq 32(%rbp), %rcx
  movl 12(%rcx), %ecx
  movq 40(%rbp), %rdx
  leaq (%rdx,%rcx,8), %rsi
  movq 48(%rbp), %rcx
  movl 12(%rcx), %ecx
  movq 56(%rbp), %rdx
  leaq (%rdx,%rcx,8), %rdi
  movl (%rsi), %ecx
  cmpl (%rdi), %ecx
  jne major_to_ctor__stuck
  xorl %edx, %edx⸩

/-- `major_to_ctor__lps:` (7 instructions). -/
def c1 : Program := ⸨prog|
major_to_ctor__lps:
  cmpq %rcx, %rdx
  je major_to_ctor__eta_mode
  movl 4(%rsi,%rdx,4), %eax
  cmpl 4(%rdi,%rdx,4), %eax
  jne major_to_ctor__stuck
  addq $1, %rdx
  jmp major_to_ctor__lps⸩

/-- `major_to_ctor__eta_mode:` (1 instruction). -/
def c2 : Program := ⸨prog|
major_to_ctor__eta_mode:
  movq $1, 104(%rbp)⸩

/-- `major_to_ctor__tmaj:` (33 instructions). -/
def c3 : Program := ⸨prog|
major_to_ctor__tmaj:
  movl 16(%rbp), %edi
  movl $1, %esi
  movq 24(%rbp), %rdx
  callq infer
  movl %eax, %edi
  movq 24(%rbp), %rsi
  callq whnf
  movl %eax, %eax
  movq %rax, 64(%rbp)
  movl %eax, %edi
  callq spine_len
  cmpb $4, 0(%r15,%rdx,4)
  jne major_to_ctor__stuck
  movl 8(%r15,%rdx,4), %ecx
  cmpq 88(%rbp), %rcx
  jne major_to_ctor__stuck
  movl 12(%r15,%rdx,4), %ecx
  movq %rcx, 112(%rbp)
  movq %rax, 120(%rbp)
  movl 8(%r15,%rcx,4), %r8d
  movq 104(%rbp), %rdx
  cmpq $1, %rdx
  je major_to_ctor__eta
  movq 32(%rbp), %rcx
  movl 12(%rcx), %ecx
  movq 40(%rbp), %rsi
  movl (%rsi,%rcx,8), %ecx
  cmpq %rcx, %r8
  jne major_to_ctor__stuck
  cmpq 96(%rbp), %rax
  jb major_to_ctor__stuck
  xorl %ebx, %ebx
  jmp major_to_ctor__buf⸩

/-- `major_to_ctor__eta:` (12 instructions). -/
def c4 : Program := ⸨prog|
major_to_ctor__eta:
  movq 72(%rbp), %rcx
  movl 8(%rcx), %edx
  cmpq %rdx, %rax
  jne major_to_ctor__stuck
  movq 48(%rbp), %rcx
  movl 12(%rcx), %ecx
  movq 56(%rbp), %rsi
  movl (%rsi,%rcx,8), %ecx
  cmpq %rcx, %r8
  jne major_to_ctor__stuck
  movq 72(%rbp), %rcx
  movl 4(%rcx), %ebx⸩

/-- `major_to_ctor__buf:` (7 instructions). -/
def c5 : Program := ⸨prog|
major_to_ctor__buf:
  movq 120(%rbp), %rcx
  addq %rbx, %rcx
  leaq 15(,%rcx,4), %rcx
  andq $-16, %rcx
  movq %rsp, %rax
  subq 56(%r14), %rax
  jb cl_exhausted⸩

/-- `major_to_ctor__room:` (9 instructions). -/
def c6 : Program := ⸨prog|
major_to_ctor__room:
  cmpq %rcx, %rax
  jb cl_exhausted
  subq %rcx, %rsp
  movq %rsp, %r12
  movl 64(%rbp), %edi
  movq %r12, %rsi
  movq 120(%rbp), %rdx
  callq spine_fill
  xorl %r13d, %r13d⸩

/-- `major_to_ctor__proj:` (11 instructions). -/
def c7 : Program := ⸨prog|
major_to_ctor__proj:
  cmpq %rbx, %r13
  je major_to_ctor__mk
  movl 88(%rbp), %edi
  movq %r13, %rsi
  movl 16(%rbp), %edx
  callq st_mk_proj
  movq 120(%rbp), %rcx
  addq %r13, %rcx
  movl %eax, (%r12,%rcx,4)
  addq $1, %r13
  jmp major_to_ctor__proj⸩

/-- `major_to_ctor__mk:` (11 instructions). -/
def c8 : Program := ⸨prog|
major_to_ctor__mk:
  movl 80(%rbp), %edi
  movl 112(%rbp), %esi
  callq st_mk_const
  movl %eax, %edi
  movq %r12, %rsi
  xorl %edx, %edx
  movq 120(%rbp), %rcx
  addq %rbx, %rcx
  cmpq $0, 104(%rbp)
  jne major_to_ctor__app
  movq 96(%rbp), %rcx⸩

/-- `major_to_ctor__app:` (19 instructions). -/
def c9 : Program := ⸨prog|
major_to_ctor__app:
  callq mk_app_n
  movl %eax, %eax
  movq %rax, 128(%rbp)
  movq 24(%rbp), %rdi
  movl %eax, %esi
  callq wscoped
  testl %eax, %eax
  je major_to_ctor__stuck
  movl 128(%rbp), %edx
  movzwl 2(%r15,%rdx,4), %ecx
  testl %ecx, %ecx
  je major_to_ctor__closed
  cmpl $65535, %ecx
  jne major_to_ctor__stuck
  xorl %edi, %edi
  movl $4294967295, %esi
  callq has_loose_bvar_in
  testl %eax, %eax
  jne major_to_ctor__stuck⸩

/-- `major_to_ctor__closed:` (23 instructions). -/
def c10 : Program := ⸨prog|
major_to_ctor__closed:
  movl 128(%rbp), %edi
  movl 16(%rbp), %esi
  callq leaf_guard
  testl %eax, %eax
  je major_to_ctor__stuck
  cmpq $1, 104(%rbp)
  je major_to_ctor__view
  movl 128(%rbp), %edi
  movl $1, %esi
  movq 24(%rbp), %rdx
  callq infer
  movl 64(%rbp), %edi
  movl %eax, %esi
  movq 24(%rbp), %rdx
  callq defeq
  testl %eax, %eax
  je major_to_ctor__stuck
  movl 128(%rbp), %edi
  movl 16(%rbp), %esi
  movq 24(%rbp), %rdx
  callq proof_irrel
  testl %eax, %eax
  je major_to_ctor__stuck⸩

/-- `major_to_ctor__view:` (3 instructions). -/
def c11 : Program := ⸨prog|
major_to_ctor__view:
  movl 128(%rbp), %edi
  callq ctor_view
  jmp major_to_ctor__ret⸩

/-- `major_to_ctor__stuck:` (2 instructions). -/
def c12 : Program := ⸨prog|
major_to_ctor__stuck:
  movl 16(%rbp), %eax
  xorl %edx, %edx⸩

/-- `major_to_ctor__ret:` (7 instructions). -/
def c13 : Program := ⸨prog|
major_to_ctor__ret:
  movq %rbp, %rsp
  addq $136, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- The code of `ctor_view`. -/
def code_ctor_view : Program := b0 ++ b1

/-- The code of `major_to_ctor`. -/
def code_major_to_ctor : Program := c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ c13

def code : Program := code_ctor_view ++ code_major_to_ctor

set_option maxRecDepth 20000 in
/-- The blocks are the reader's reading of the text. -/
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.major_to_ctor := by rfl

end ConLecheX86.F2.Prove.F7.M2c.Code
