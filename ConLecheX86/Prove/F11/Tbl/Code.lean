import Kraken.X64.Parser
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.Tbl.RecFireCode

end ConLecheX86.Prove.F11.Tbl.RecFireCode

namespace ConLecheX86.Prove.F11.Tbl.BlockTablesCode

/-- `ib_block_tables` -/
def b0 : Program := ⸨prog|
ib_block_tables:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %rbx
  movl 0(%rbx), %edi
  leaq 8(,%rdi,8), %rdi
  callq ib_alloc
  movq %rax, %rbp
  movq %rbx, 0(%rbp)
  xorl %r12d, %r12d⸩

/-- `ib_block_tables__mem` -/
def b1 : Program := ⸨prog|
ib_block_tables__mem:
  movl 0(%rbx), %eax
  cmpq %rax, %r12
  je ib_block_tables__done
  movq $0, 8(%rbp,%r12,8)
  movq %rbx, %rdi
  movq %r12, %rsi
  callq ib_flags_at
  testl $2048, %eax
  je ib_block_tables__next
  imulq $40, %r12, %r13
  addq 48(%rbx), %r13
  cmpl $1, 20(%r13)
  jne ib_block_tables__next
  cmpl $0, 12(%r13)
  jne ib_block_tables__next
  movl 16(%r13), %eax
  imulq $24, %rax, %rax
  addq 56(%rbx), %rax
  movq %rax, 0(%rsp)
  movl 8(%rax), %edi
  addq $1, %rdi
  andq $-2, %rdi
  leaq 16(,%rdi,4), %rdi
  callq ib_alloc
  movq 0(%rsp), %rcx
  movl 0(%rcx), %edx
  movl %edx, 0(%rax)
  movl 8(%rcx), %edx
  movl %edx, 4(%rax)
  movl 12(%rbx), %edx
  movq %rdx, 8(%rax)
  movl 8(%rcx), %edx
  testl $1, %edx
  je ib_block_tables__even
  movl $0, 16(%rax,%rdx,4)⸩

/-- `ib_block_tables__even` -/
def b2 : Program := ⸨prog|
ib_block_tables__even:
  movl 0(%r13), %edi
  movq %rax, %r13
  movl 12(%rbx), %esi
  movl 4(%rcx), %ecx
  leaq 16(%r13), %r8
  callq ib_struct_proj_bodies
  testl %eax, %eax
  je ib_block_tables__none
  movq %r13, 8(%rbp,%r12,8)⸩

/-- `ib_block_tables__next` -/
def b3 : Program := ⸨prog|
ib_block_tables__next:
  addq $1, %r12
  jmp ib_block_tables__mem⸩

/-- `ib_block_tables__done` -/
def b4 : Program := ⸨prog|
ib_block_tables__done:
  movq %rbp, %rax
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `ib_block_tables__none` -/
def b5 : Program := ⸨prog|
ib_block_tables__none:
  xorl %eax, %eax
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5

end ConLecheX86.Prove.F11.Tbl.BlockTablesCode

namespace ConLecheX86.Prove.F11.Tbl.CheckTablesCode

end ConLecheX86.Prove.F11.Tbl.CheckTablesCode

namespace ConLecheX86.Prove.F11.Tbl.StructProjBodiesCode

end ConLecheX86.Prove.F11.Tbl.StructProjBodiesCode
