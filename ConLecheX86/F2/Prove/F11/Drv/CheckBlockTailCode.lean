import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailCode
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.CheckBlockTailCode

/-- `ib_check_block_tail:` (16 instructions). -/
def b0 : Program := ⸨prog|
ib_check_block_tail:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %rbx
  movq %rsi, %r12
  movq 0(%rbx), %rbp
  testl $4, 24(%rbp)
  je ib_check_block_tail__noflags
  movq %rbp, %rdi
  callq ib_is_rec
  movq %rbp, %rdi
  movl %eax, %esi
  movq 8(%rbx), %rdx
  callq ib_block_flags_check⸩

/-- `ib_check_block_tail__noflags:` (33 instructions). -/
def b1 : Program := ⸨prog|
ib_check_block_tail__noflags:
  movq %rbp, %rdi
  callq ib_check_bound
  movq %rbp, %rdi
  callq ib_check_idx_sorts
  movq %rbp, %rdi
  callq ib_cons_ctors
  movq %rbp, %rdi
  movl 40(%rbx), %esi
  callq ib_block_nested_bit
  movq %rbp, %rdi
  movl %eax, %esi
  movq 16(%rbx), %rdx
  movq 24(%rbx), %rcx
  movq 32(%rbx), %r8
  movq 8(%rbx), %r9
  callq ib_gen_rec_check
  movq %rax, %r13
  movq %rbp, %rdi
  movq %r13, %rsi
  callq ib_stream_k_check
  movq 536(%r14), %rax
  movq %rax, 0(%rsp)
  movq %rbp, %rdi
  movq %r13, %rsi
  callq ib_cons_recs_bare
  movl 24(%rbp), %eax
  testl $4, %eax
  je ib_check_block_tail__recs
  testl $1, %eax
  jne ib_check_block_tail__recs
  movq %r13, %rdi
  callq ib_rule_out_all
  movq %rax, %r13⸩

/-- `ib_check_block_tail__recs:` (13 instructions). -/
def b2 : Program := ⸨prog|
ib_check_block_tail__recs:
  movq %rbp, %rdi
  movq %r13, %rsi
  callq ib_stream_recs_check
  movq 0(%rsp), %rdi
  callq ovl_pop_to
  movq %r12, %rdi
  callq ib_check_tables
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_check_block_tail := by rfl

end ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailCode
