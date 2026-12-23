import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F11Drv1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.Drv.MemberFlagsCheckCode

/-- `ib_member_flags_check:` (7 instructions). -/
def b0 : Program := ⸨prog|
ib_member_flags_check:
  movq 48(%rdi), %r8
  movq 56(%rdi), %r9
  movl 0(%rdi), %ecx
  movl 24(%rdi), %r10d
  xorl %edx, %edx
  testq %rcx, %rcx
  je ib_member_flags_check__done⸩

/-- `ib_member_flags_check__loop:` (15 instructions). -/
def b1 : Program := ⸨prog|
ib_member_flags_check__loop:
  movl 32(%r8), %eax
  testl $1024, %eax
  je ib_member_flags_check__proj
  testq %rdx, %rdx
  jne cl_reject
  cmpl $1, 0(%rdi)
  jne cl_reject
  testl $2, %r10d
  je cl_reject
  cmpl $1, 20(%r8)
  jne cl_reject
  movl 16(%r8), %r11d
  imulq $24, %r11, %r11
  cmpl $0, 8(%r9,%r11)
  jne cl_reject⸩

/-- `ib_member_flags_check__proj:` (8 instructions). -/
def b2 : Program := ⸨prog|
ib_member_flags_check__proj:
  testl $2048, %eax
  je ib_member_flags_check__eta
  cmpl $1, 20(%r8)
  jne cl_reject
  cmpl $0, 12(%r8)
  jne cl_reject
  testl $512, %eax
  jne cl_reject⸩

/-- `ib_member_flags_check__eta:` (6 instructions). -/
def b3 : Program := ⸨prog|
ib_member_flags_check__eta:
  testl $4096, %eax
  je ib_member_flags_check__next
  testl $2048, %eax
  je cl_reject
  testl %esi, %esi
  jne cl_reject⸩

/-- `ib_member_flags_check__next:` (4 instructions). -/
def b4 : Program := ⸨prog|
ib_member_flags_check__next:
  addq $40, %r8
  incq %rdx
  decq %rcx
  jne ib_member_flags_check__loop⸩

/-- `ib_member_flags_check__done:` (1 instructions). -/
def b5 : Program := ⸨prog|
ib_member_flags_check__done:
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5

theorem code_eq_text : code = ConLecheX86.Text.F11Drv1.fn.ib_member_flags_check := by rfl

end ConLecheX86.Prove.F11.Drv.MemberFlagsCheckCode
