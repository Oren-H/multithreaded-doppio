import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F11Drv1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.Drv.BlockFlagsCheckCode

/-- `ib_block_flags_check:` (16 instructions). -/
def b0 : Program := ⸨prog|
ib_block_flags_check:
  testl $4, 24(%rdi)
  je ib_block_flags_check__none
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %rbx
  movl %esi, %ebp
  movq %rdx, %r12
  movl 0(%rbx), %ecx
  movq 48(%rbx), %r8
  xorl %r13d, %r13d
  testq %rcx, %rcx
  je ib_block_flags_check__agreed
  movl 32(%r8), %r13d⸩

/-- `ib_block_flags_check__agree:` (9 instructions). -/
def b1 : Program := ⸨prog|
ib_block_flags_check__agree:
  movl 32(%r8), %eax
  xorl %r13d, %eax
  testl $512, %eax
  jne cl_reject
  testl $8192, %eax
  jne cl_reject
  addq $40, %r8
  decq %rcx
  jne ib_block_flags_check__agree⸩

/-- `ib_block_flags_check__agreed:` (5 instructions). -/
def b2 : Program := ⸨prog|
ib_block_flags_check__agreed:
  movl 24(%rbx), %edx
  testl $512, %r13d
  je ib_block_flags_check__large
  testl $2, %edx
  je cl_reject⸩

/-- `ib_block_flags_check__large:` (25 instructions). -/
def b3 : Program := ⸨prog|
ib_block_flags_check__large:
  testl $8192, %r13d
  setne %al
  testl $1, %edx
  setne %cl
  cmpb %cl, %al
  jne cl_reject
  testl $8192, %r13d
  je ib_block_flags_check__members
  testl $512, %r13d
  jne cl_reject
  movl 20(%rbx), %edi
  callq lvl_zeroness
  testl %eax, %eax
  je ib_block_flags_check__members
  cmpl $1, 0(%rbx)
  jne cl_reject
  movl 4(%rbx), %eax
  testl %eax, %eax
  je ib_block_flags_check__members
  cmpl $1, %eax
  jne cl_reject
  testl $4096, %r13d
  jne ib_block_flags_check__members
  testl $1024, %r13d
  je cl_reject⸩

/-- `ib_block_flags_check__members:` (7 instructions). -/
def b4 : Program := ⸨prog|
ib_block_flags_check__members:
  movq %rbx, %rdi
  movl %ebp, %esi
  callq ib_member_flags_check
  movl 4(%r12), %ebp
  movq 24(%r12), %r12
  testq %rbp, %rbp
  je ib_block_flags_check__ret⸩

/-- `ib_block_flags_check__maj:` (9 instructions). -/
def b5 : Program := ⸨prog|
ib_block_flags_check__maj:
  cmpl $4294967295, 16(%r12)
  jne ib_block_flags_check__next
  testl $2, 24(%rbx)
  je ib_block_flags_check__tab
  cmpl $1, 56(%r12)
  jne ib_block_flags_check__tab
  movq 32(%r12), %rax
  cmpl $0, 8(%rax)
  je cl_reject⸩

/-- `ib_block_flags_check__tab:` (6 instructions). -/
def b6 : Program := ⸨prog|
ib_block_flags_check__tab:
  testl $512, %r13d
  je ib_block_flags_check__next
  movl 0(%r12), %edi
  callq env_find_table
  testq %rax, %rax
  jne cl_reject⸩

/-- `ib_block_flags_check__next:` (3 instructions). -/
def b7 : Program := ⸨prog|
ib_block_flags_check__next:
  addq $64, %r12
  decq %rbp
  jne ib_block_flags_check__maj⸩

/-- `ib_block_flags_check__ret:` (5 instructions). -/
def b8 : Program := ⸨prog|
ib_block_flags_check__ret:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx⸩

/-- `ib_block_flags_check__none:` (1 instructions). -/
def b9 : Program := ⸨prog|
ib_block_flags_check__none:
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9

theorem code_eq_text : code = ConLecheX86.Text.F11Drv1.fn.ib_block_flags_check := by rfl

end ConLecheX86.Prove.F11.Drv.BlockFlagsCheckCode
