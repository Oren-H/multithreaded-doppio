import ConLecheX86Text.Checker3C16

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.Cap16.Code648

/-- `cap_promote:` (10 instructions). -/
def b_cap_promote : Program := ⸨prog|
cap_promote:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq 2104(%r14), %rax
  movq %rax, 72(%r14)
  movq 2112(%r14), %rax
  movq %rax, 80(%r14)
  movq 1272(%r14), %r12⸩

/-- `cap_promote__crec:` (22 instructions). -/
def b_cap_promote__crec : Program := ⸨prog|
cap_promote__crec:
  cmpq 1256(%r14), %r12
  jae cap_promote__done
  movq %r12, %rbx
  movl 4(%rbx), %ebp
  movzbl 0(%rbx), %r13d
  movl $8, %edi
  callq cap_promote_field
  movl $16, %edi
  callq cap_promote_field
  movl 12(%rbx), %edi
  callq cap_promote_list
  cmpl $2, %r13d
  je cap_promote__value
  cmpl $3, %r13d
  je cap_promote__value
  cmpl $5, %r13d
  je cap_promote__induct
  cmpl $4, %r13d
  je cap_promote__ind
  cmpl $6, %r13d
  je cap_promote__rec
  jmp cap_promote__next⸩

/-- `cap_promote__value:` (3 instructions). -/
def b_cap_promote__value : Program := ⸨prog|
cap_promote__value:
  movl $20, %edi
  callq cap_promote_field
  jmp cap_promote__next⸩

/-- `cap_promote__induct:` (3 instructions). -/
def b_cap_promote__induct : Program := ⸨prog|
cap_promote__induct:
  movl $20, %edi
  callq cap_promote_field
  jmp cap_promote__next⸩

/-- `cap_promote__ind:` (7 instructions). -/
def b_cap_promote__ind : Program := ⸨prog|
cap_promote__ind:
  movl 32(%rbx), %edi
  callq cap_promote_list
  movl 36(%rbx), %edi
  callq cap_promote_list
  movl 40(%rbx), %edi
  callq cap_promote_proj
  jmp cap_promote__next⸩

/-- `cap_promote__rec:` (7 instructions). -/
def b_cap_promote__rec : Program := ⸨prog|
cap_promote__rec:
  movl %ebp, %edx
  shlq $3, %rdx
  addq %rbx, %rdx
  movl 36(%rbx), %edi
  movl 32(%rbx), %esi
  callq cap_promote_rules
  jmp cap_promote__next⸩

/-- `cap_promote__next:` (4 instructions). -/
def b_cap_promote__next : Program := ⸨prog|
cap_promote__next:
  movl %ebp, %eax
  shlq $3, %rax
  addq %rax, %r12
  jmp cap_promote__crec⸩

/-- `cap_promote__done:` (10 instructions). -/
def b_cap_promote__done : Program := ⸨prog|
cap_promote__done:
  movq 1256(%r14), %rax
  movq %rax, 1272(%r14)
  movq 72(%r14), %rax
  movq %rax, 2104(%r14)
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `cap_promote_rules:` (13 instructions). -/
def b_cap_promote_rules : Program := ⸨prog|
cap_promote_rules:
  testl %edi, %edi
  je cap_promote_rules__ret
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdx, %rbx
  movq 1248(%r14), %rax
  movl %edi, %edi
  leaq (%rax,%rdi,8), %r13
  movl %esi, %ebp
  xorl %r12d, %r12d⸩

/-- `cap_promote_rules__loop:` (11 instructions). -/
def b_cap_promote_rules__loop : Program := ⸨prog|
cap_promote_rules__loop:
  cmpq %rbp, %r12
  jae cap_promote_rules__fire
  movl 0(%r13), %edi
  callq cap_promote_kid
  movl %eax, 0(%r13)
  movl 8(%r13), %edi
  callq cap_promote_kid
  movl %eax, 8(%r13)
  addq $16, %r13
  addq $1, %r12
  jmp cap_promote_rules__loop⸩

/-- `cap_promote_rules__fire:` (4 instructions). -/
def b_cap_promote_rules__fire : Program := ⸨prog|
cap_promote_rules__fire:
  cmpq %rbx, %r13
  jae cap_promote_rules__out
  movq %r13, %rdi
  callq cap_promote_fire⸩

/-- `cap_promote_rules__out:` (5 instructions). -/
def b_cap_promote_rules__out : Program := ⸨prog|
cap_promote_rules__out:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx⸩

/-- `cap_promote_rules__ret:` (1 instruction). -/
def b_cap_promote_rules__ret : Program := ⸨prog|
cap_promote_rules__ret:
  retq⸩

/-! ## The eight functions, each a run of the blocks above -/

end ConLecheX86.Prove.Cap16.Code648
