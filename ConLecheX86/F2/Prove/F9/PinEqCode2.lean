import Kraken.X64.Parser
import ConLecheX86Text.F2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F9.PinEq
open_if_ns ConLecheX86.Prove.F9.PinEq ConLecheX86.Prove.F9 ConLecheX86.Prove

/-- `pin_eqe:` (9 instructions). -/
def b0 : Program := ⸨prog|
pin_eqe:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl (%r15,%rsi,4), %eax
  testl $512, %eax
  jne pin_eqe__lp
  xorl %eax, %eax
  cmpq %rsi, %rdi
  sete %al
  retq⸩

/-- `pin_eqe__lp:` (17 instructions). -/
def b1 : Program := ⸨prog|
pin_eqe__lp:
  movzbl (%r15,%rdi,4), %ecx
  movzbl %al, %eax
  cmpl %eax, %ecx
  jne pin_eqe__no
  cmpl $5, %eax
  je pin_eqe__two
  cmpl $7, %eax
  je pin_eqe__two
  cmpl $6, %eax
  je pin_eqe__two
  cmpl $4, %eax
  je pin_eqe__const
  cmpl $3, %eax
  je pin_eqe__sort
  cmpl $2, %eax
  je pin_eqe__fvar
  jmp cl_exhausted⸩

/-- `pin_eqe__two:` (16 instructions). -/
def b2 : Program := ⸨prog|
pin_eqe__two:
  subq $24, %rsp
  movq %rdi, (%rsp)
  movq %rsi, 8(%rsp)
  movq %rdx, 16(%rsp)
  movl 4(%r15,%rdi,4), %edi
  movl 4(%r15,%rsi,4), %esi
  callq pin_eqe
  testl %eax, %eax
  je pin_eqe__pop
  movq (%rsp), %rdi
  movq 8(%rsp), %rsi
  movq 16(%rsp), %rdx
  addq $24, %rsp
  movl 8(%r15,%rdi,4), %edi
  movl 8(%r15,%rsi,4), %esi
  jmp pin_eqe⸩

/-- `pin_eqe__pop:` (2 instructions). -/
def b3 : Program := ⸨prog|
pin_eqe__pop:
  addq $24, %rsp
  retq⸩

/-- `pin_eqe__const:` (6 instructions). -/
def b4 : Program := ⸨prog|
pin_eqe__const:
  movl 8(%r15,%rdi,4), %eax
  cmpl 8(%r15,%rsi,4), %eax
  jne pin_eqe__no
  movl 12(%r15,%rdi,4), %edi
  movl 12(%r15,%rsi,4), %esi
  jmp pin_eqll⸩

/-- `pin_eqe__sort:` (3 instructions). -/
def b5 : Program := ⸨prog|
pin_eqe__sort:
  movl 8(%r15,%rdi,4), %edi
  movl 8(%r15,%rsi,4), %esi
  jmp pin_eql⸩

/-- `pin_eqe__fvar:` (6 instructions). -/
def b6 : Program := ⸨prog|
pin_eqe__fvar:
  movl 8(%r15,%rdi,4), %eax
  cmpl 8(%r15,%rsi,4), %eax
  jne pin_eqe__no
  movl 12(%r15,%rdi,4), %edi
  movl 12(%r15,%rsi,4), %esi
  jmp pin_eqe⸩

/-- `pin_eqe__no:` (2 instructions). -/
def b7 : Program := ⸨prog|
pin_eqe__no:
  xorl %eax, %eax
  retq⸩

/-- `pin_eql:` (9 instructions). -/
def b8 : Program := ⸨prog|
pin_eql:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movq (%r15,%rsi,4), %rax
  testl $512, %eax
  jne pin_eql__lp
  xorl %eax, %eax
  cmpq %rsi, %rdi
  sete %al
  retq⸩

/-- `pin_eql__lp:` (13 instructions). -/
def b9 : Program := ⸨prog|
pin_eql__lp:
  movzbl (%r15,%rdi,4), %ecx
  movzbl %al, %eax
  cmpl %eax, %ecx
  jne pin_eql__no
  cmpl $20, %eax
  je pin_eql__param
  cmpl $17, %eax
  je pin_eql__succ
  cmpl $18, %eax
  je pin_eql__two
  cmpl $19, %eax
  je pin_eql__two
  jmp cl_exhausted⸩

/-- `pin_eql__succ:` (3 instructions). -/
def b10 : Program := ⸨prog|
pin_eql__succ:
  movl 8(%r15,%rdi,4), %edi
  movl 8(%r15,%rsi,4), %esi
  jmp pin_eql⸩

/-- `pin_eql__two:` (16 instructions). -/
def b11 : Program := ⸨prog|
pin_eql__two:
  subq $24, %rsp
  movq %rdi, (%rsp)
  movq %rsi, 8(%rsp)
  movq %rdx, 16(%rsp)
  movl 8(%r15,%rdi,4), %edi
  movl 8(%r15,%rsi,4), %esi
  callq pin_eql
  testl %eax, %eax
  je pin_eql__pop
  movq (%rsp), %rdi
  movq 8(%rsp), %rsi
  movq 16(%rsp), %rdx
  addq $24, %rsp
  movl 12(%r15,%rdi,4), %edi
  movl 12(%r15,%rsi,4), %esi
  jmp pin_eql⸩

/-- `pin_eql__pop:` (2 instructions). -/
def b12 : Program := ⸨prog|
pin_eql__pop:
  addq $24, %rsp
  retq⸩

/-- `pin_eql__param:` (5 instructions). -/
def b13 : Program := ⸨prog|
pin_eql__param:
  movl 8(%r15,%rdi,4), %edi
  movl 8(%r15,%rsi,4), %esi
  movq (%rdx), %rcx
  movq 8(%rdx), %r8
  xorl %eax, %eax⸩

/-- `pin_eql__pj:` (6 instructions). -/
def b14 : Program := ⸨prog|
pin_eql__pj:
  cmpq %rcx, %rax
  je pin_eql__pnone
  cmpl (%r8,%rax,4), %esi
  je pin_eql__pfound
  addq $1, %rax
  jmp pin_eql__pj⸩

/-- `pin_eql__pfound:` (2 instructions). -/
def b15 : Program := ⸨prog|
pin_eql__pfound:
  movq 16(%rdx), %r9
  movl (%r9,%rax,4), %esi⸩

/-- `pin_eql__pnone:` (4 instructions). -/
def b16 : Program := ⸨prog|
pin_eql__pnone:
  xorl %eax, %eax
  cmpl %esi, %edi
  sete %al
  retq⸩

/-- `pin_eql__no:` (2 instructions). -/
def b17 : Program := ⸨prog|
pin_eql__no:
  xorl %eax, %eax
  retq⸩

/-- `pin_eqll:` (9 instructions). -/
def b18 : Program := ⸨prog|
pin_eqll:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movq (%r15,%rsi,4), %rax
  testl $512, %eax
  jne pin_eqll__lp
  xorl %eax, %eax
  cmpq %rsi, %rdi
  sete %al
  retq⸩

/-- `pin_eqll__lp:` (13 instructions). -/
def b19 : Program := ⸨prog|
pin_eqll__lp:
  movzbl (%r15,%rdi,4), %ecx
  movzbl %al, %eax
  cmpl %eax, %ecx
  jne pin_eqll__no
  movq 8(%r15,%rdi,4), %rax
  cmpq 8(%r15,%rsi,4), %rax
  jne pin_eqll__no
  subq $40, %rsp
  movq %rdi, (%rsp)
  movq %rsi, 8(%rsp)
  movq $0, 16(%rsp)
  movq %rax, 24(%rsp)
  movq %rdx, 32(%rsp)⸩

/-- `pin_eqll__loop:` (15 instructions). -/
def b20 : Program := ⸨prog|
pin_eqll__loop:
  movq 16(%rsp), %rax
  cmpq 24(%rsp), %rax
  je pin_eqll__yes
  movq (%rsp), %rdi
  movq 8(%rsp), %rsi
  leaq (%r15,%rdi,4), %r8
  leaq (%r15,%rsi,4), %r9
  movl 16(%r8,%rax,4), %edi
  movl 16(%r9,%rax,4), %esi
  movq 32(%rsp), %rdx
  callq pin_eql
  testl %eax, %eax
  je pin_eqll__pop
  addq $1, 16(%rsp)
  jmp pin_eqll__loop⸩

/-- `pin_eqll__yes:` (1 instructions). -/
def b21 : Program := ⸨prog|
pin_eqll__yes:
  movl $1, %eax⸩

/-- `pin_eqll__pop:` (2 instructions). -/
def b22 : Program := ⸨prog|
pin_eqll__pop:
  addq $40, %rsp
  retq⸩

/-- `pin_eqll__no:` (2 instructions). -/
def b23 : Program := ⸨prog|
pin_eqll__no:
  xorl %eax, %eax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23

set_option maxRecDepth 8192 in
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.pin_eq := by rfl

end ConLecheX86.F2.Prove.F9.PinEq
