import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.NestN.SeedsCode

/-- `ib_nest_seeds:` (10 instructions). -/
def b0 : Program := ⸨prog|
ib_nest_seeds:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %rbx
  movq 0(%rsi), %r12
  leaq 8(%rsi), %rbp⸩

/-- `ib_nest_seeds__seed:` (4 instructions). -/
def b1 : Program := ⸨prog|
ib_nest_seeds__seed:
  testq %r12, %r12
  je ib_nest_seeds__done
  movq $1024, %r13
  movq $0, 0(%rsp)⸩

/-- `ib_nest_seeds__ds:` (11 instructions). -/
def b2 : Program := ⸨prog|
ib_nest_seeds__ds:
  movq 0(%rsp), %rax
  movl 16(%rbp), %ecx
  cmpq %rcx, %rax
  jae ib_nest_seeds__inst
  movq 8(%rbp), %rcx
  movl (%rcx,%rax,4), %edi
  callq ib_walk_fuel
  cmpq %r13, %rax
  cmovaq %rax, %r13
  addq $1, 0(%rsp)
  jmp ib_nest_seeds__ds⸩

/-- `ib_nest_seeds__inst:` (16 instructions). -/
def b3 : Program := ⸨prog|
ib_nest_seeds__inst:
  movq %rbx, %rdi
  movl 4(%rbx), %esi
  movl 0(%rbx), %eax
  addq %rax, %rsi
  movq %rbp, %rdx
  callq ib_nest_inst_type
  movl %edx, %r9d
  movq %rbx, %rdi
  movq %r13, %rsi
  leaq 80(%rbx), %rdx
  xorl %ecx, %ecx
  movq %rbp, %r8
  callq ib_nest_cont_key
  addq $24, %rbp
  subq $1, %r12
  jmp ib_nest_seeds__seed⸩

/-- `ib_nest_seeds__done:` (6 instructions). -/
def b4 : Program := ⸨prog|
ib_nest_seeds__done:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_nest_seeds := by rfl

end ConLecheX86.F2.Prove.F11.NestN.SeedsCode
