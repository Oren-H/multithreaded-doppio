import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F11Nest1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.NestState.Code

/-- `ib_key_in:` (3 instructions). -/
def b0 : Program := ⸨prog|
ib_key_in:
  movl 0(%rsi), %r8d
  movl 4(%rsi), %r9d
  movl 16(%rsi), %r10d⸩

/-- `ib_key_in__cell:` (12 instructions). -/
def b1 : Program := ⸨prog|
ib_key_in__cell:
  testq %rdi, %rdi
  je ib_key_in__no
  leaq 8(%rdi), %rax
  cmpl %r8d, 0(%rax)
  jne ib_key_in__next
  cmpl %r9d, 4(%rax)
  jne ib_key_in__next
  cmpl %r10d, 16(%rax)
  jne ib_key_in__next
  movq 8(%rax), %rax
  movq 8(%rsi), %rdx
  xorl %ecx, %ecx⸩

/-- `ib_key_in__ds:` (7 instructions). -/
def b2 : Program := ⸨prog|
ib_key_in__ds:
  cmpq %r10, %rcx
  jae ib_key_in__yes
  movl (%rdx,%rcx,4), %r11d
  cmpl %r11d, (%rax,%rcx,4)
  jne ib_key_in__next
  addq $1, %rcx
  jmp ib_key_in__ds⸩

/-- `ib_key_in__next:` (2 instructions). -/
def b3 : Program := ⸨prog|
ib_key_in__next:
  movq 0(%rdi), %rdi
  jmp ib_key_in__cell⸩

/-- `ib_key_in__yes:` (2 instructions). -/
def b4 : Program := ⸨prog|
ib_key_in__yes:
  movl $1, %eax
  retq⸩

/-- `ib_key_in__no:` (2 instructions). -/
def b5 : Program := ⸨prog|
ib_key_in__no:
  xorl %eax, %eax
  retq⸩

/-- `ib_nest_ds_closed:` (13 instructions). -/
def b6 : Program := ⸨prog|
ib_nest_ds_closed:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movl 4(%rdi), %ebx
  movl 0(%rdi), %eax
  addq %rax, %rbx
  movq 8(%rsi), %rbp
  movl 16(%rsi), %r13d
  xorl %r12d, %r12d⸩

/-- `ib_nest_ds_closed__loop:` (8 instructions). -/
def b7 : Program := ⸨prog|
ib_nest_ds_closed__loop:
  cmpq %r13, %r12
  jae ib_nest_ds_closed__yes
  movl (%rbp,%r12,4), %edi
  callq ib_fvar_range
  cmpq %rbx, %rax
  ja ib_nest_ds_closed__no
  addq $1, %r12
  jmp ib_nest_ds_closed__loop⸩

/-- `ib_nest_ds_closed__yes:` (2 instructions). -/
def b8 : Program := ⸨prog|
ib_nest_ds_closed__yes:
  movl $1, %eax
  jmp ib_nest_ds_closed__ret⸩

/-- `ib_nest_ds_closed__no:` (1 instructions). -/
def b9 : Program := ⸨prog|
ib_nest_ds_closed__no:
  xorl %eax, %eax⸩

/-- `ib_nest_ds_closed__ret:` (6 instructions). -/
def b10 : Program := ⸨prog|
ib_nest_ds_closed__ret:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `ib_nest_walk_stack:` (13 instructions). -/
def b11 : Program := ⸨prog|
ib_nest_walk_stack:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  subq $8, %rsp
  movq %rdi, %rbx
  movq %rsi, %rbp
  movq %rdx, %rsi
  callq ib_nest_ds_closed
  testl %eax, %eax
  movq %rbp, %rax
  je ib_nest_walk_stack__ret
  leaq 80(%rbx), %rax⸩

/-- `ib_nest_walk_stack__ret:` (4 instructions). -/
def b12 : Program := ⸨prog|
ib_nest_walk_stack__ret:
  addq $8, %rsp
  popq %rbp
  popq %rbx
  retq⸩

/-- `ib_nest_accept_group:` (19 instructions). -/
def b13 : Program := ⸨prog|
ib_nest_accept_group:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $40, %rsp
  movq %rdi, %rbx
  movq %rsp, %rbp
  movl 4(%rsi), %eax
  movl %eax, 4(%rbp)
  movq 8(%rsi), %rax
  movq %rax, 8(%rbp)
  movl 16(%rsi), %eax
  movl %eax, 16(%rbp)
  movl 20(%rsi), %eax
  movl %eax, 20(%rbp)
  movq 0(%rdx), %r12
  leaq 8(%rdx), %r13⸩

/-- `ib_nest_accept_group__loop:` (25 instructions). -/
def b14 : Program := ⸨prog|
ib_nest_accept_group__loop:
  testq %r12, %r12
  je ib_nest_accept_group__ret
  movl 0(%r13), %eax
  movl %eax, 0(%rbp)
  movq 88(%rbx), %rdi
  movq %rbp, %rsi
  callq ib_key_in
  testl %eax, %eax
  jne ib_nest_accept_group__next
  movl $32, %edi
  callq ib_alloc
  movq 88(%rbx), %rcx
  movq %rcx, 0(%rax)
  leaq 8(%rax), %rcx
  movl 0(%rbp), %edx
  movl %edx, 0(%rcx)
  movl 4(%rbp), %edx
  movl %edx, 4(%rcx)
  movq 8(%rbp), %rdx
  movq %rdx, 8(%rcx)
  movl 16(%rbp), %edx
  movl %edx, 16(%rcx)
  movl 20(%rbp), %edx
  movl %edx, 20(%rcx)
  movq %rax, 88(%rbx)⸩

/-- `ib_nest_accept_group__next:` (3 instructions). -/
def b15 : Program := ⸨prog|
ib_nest_accept_group__next:
  addq $8, %r13
  subq $1, %r12
  jmp ib_nest_accept_group__loop⸩

/-- `ib_nest_accept_group__ret:` (6 instructions). -/
def b16 : Program := ⸨prog|
ib_nest_accept_group__ret:
  addq $40, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `ib_nest_ctor_nf:` (30 instructions). -/
def b17 : Program := ⸨prog|
ib_nest_ctor_nf:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $56, %rsp
  movq %rdi, %rbx
  movl %esi, %r13d
  movl %edx, %edx
  movq %rdx, 48(%rsp)
  movq $0, 0(%rsp)
  movq 0(%rbx), %rax
  movq %rax, 8(%rsp)
  movq 8(%rbx), %rax
  movq %rax, 16(%rsp)
  movq 0(%rax), %rax
  movq %rax, 24(%rsp)
  movq 40(%rbx), %rdi
  leaq 40(,%rdi,4), %rdi
  callq ib_alloc
  movq %rax, %rbp
  movl %r13d, 8(%rbp)
  movq 24(%rbx), %rax
  movl %eax, 12(%rbp)
  leaq 40(%rbp), %rax
  movq %rax, 16(%rbp)
  movq 40(%rbx), %rax
  movq %rax, 24(%rbp)
  xorl %r12d, %r12d⸩

/-- `ib_nest_ctor_nf__ds:` (10 instructions). -/
def b18 : Program := ⸨prog|
ib_nest_ctor_nf__ds:
  cmpq 40(%rbx), %r12
  jae ib_nest_ctor_nf__ty
  movq 32(%rbx), %rax
  movl (%rax,%r12,4), %esi
  movq %rsp, %rdi
  callq ib_replace_fvars
  movq 16(%rbp), %rcx
  movl %eax, (%rcx,%r12,4)
  addq $1, %r12
  jmp ib_nest_ctor_nf__ds⸩

/-- `ib_nest_ctor_nf__ty:` (16 instructions). -/
def b19 : Program := ⸨prog|
ib_nest_ctor_nf__ty:
  movq %rsp, %rdi
  movq 48(%rsp), %rsi
  callq ib_replace_fvars
  movl %eax, %eax
  movq %rax, 32(%rbp)
  movq 0(%rbx), %rcx
  movq 104(%rcx), %rax
  movq %rax, 0(%rbp)
  movq %rbp, 104(%rcx)
  addq $1, 112(%rcx)
  addq $56, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `ib_nest_tbl:` (9 instructions). -/
def b20 : Program := ⸨prog|
ib_nest_tbl:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  movq %rdi, %rbx
  movq 112(%rbx), %rdi
  shlq $3, %rdi
  callq ib_alloc
  movq 112(%rbx), %rcx
  movq 104(%rbx), %rdx⸩

/-- `ib_nest_tbl__loop:` (6 instructions). -/
def b21 : Program := ⸨prog|
ib_nest_tbl__loop:
  testq %rcx, %rcx
  je ib_nest_tbl__ret
  subq $1, %rcx
  movq %rdx, (%rax,%rcx,8)
  movq 0(%rdx), %rdx
  jmp ib_nest_tbl__loop⸩

/-- `ib_nest_tbl__ret:` (3 instructions). -/
def b22 : Program := ⸨prog|
ib_nest_tbl__ret:
  movq 112(%rbx), %rdx
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22

set_option maxRecDepth 16384 in
/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F11Nest1.fn.ib_nest_state := by rfl

end ConLecheX86.Prove.F11.NestState.Code
