import Kraken.X64.Parser
import X86WP.Core
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.NestN.PosCode

/-- `ib_check_positivity:` (37 instructions). -/
def b0 : Program := ⸨prog|
ib_check_positivity:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %rbx
  movq %rsi, %rbp
  movq %rbx, %rdi
  movq 56(%rbp), %rsi
  movl 4(%rbp), %edx
  callq ib_nest_uniform
  movl 4(%rbp), %edi
  imulq $16, %rdi, %rdi
  callq ib_alloc
  movq %rax, %r12
  movq %rbx, %rdi
  movq 56(%rbp), %rsi
  movl 4(%rbp), %edx
  movq %r12, %rcx
  callq ib_nest_root
  callq st_mk_lzero
  movl 56(%rbx), %edi
  movl %eax, %esi
  callq lvl_equiv
  xorl %r13d, %r13d
  cmpl $1, %eax
  sete %r13b
  movq %rbx, %rdi
  movq %r13, %rsi
  movq 56(%rbp), %rdx
  movl 4(%rbp), %ecx
  movq %r12, %r8
  callq ib_abs_ctor_sorts
  movl 4(%rbp), %ecx
  movq %r12, %rsi
  xorl %edx, %edx
  movl $1, %eax⸩

/-- `ib_check_positivity__ctor:` (5 instructions). -/
def b1 : Program := ⸨prog|
ib_check_positivity__ctor:
  cmpq %rcx, %rdx
  jae ib_check_positivity__done
  movl 4(%rsi), %r8d
  movq 8(%rsi), %r9
  xorl %r10d, %r10d⸩

/-- `ib_check_positivity__kind:` (9 instructions). -/
def b2 : Program := ⸨prog|
ib_check_positivity__kind:
  cmpq %r8, %r10
  jae ib_check_positivity__next
  movzbl (%r9,%r10,4), %r11d
  cmpl $0, %r11d
  je ib_check_positivity__flat
  cmpl $1, %r11d
  je ib_check_positivity__flat
  cmpl $2, %r11d
  jne ib_check_positivity__notflat⸩

/-- `ib_check_positivity__flat:` (2 instructions). -/
def b3 : Program := ⸨prog|
ib_check_positivity__flat:
  addq $1, %r10
  jmp ib_check_positivity__kind⸩

/-- `ib_check_positivity__next:` (3 instructions). -/
def b4 : Program := ⸨prog|
ib_check_positivity__next:
  addq $16, %rsi
  addq $1, %rdx
  jmp ib_check_positivity__ctor⸩

/-- `ib_check_positivity__notflat:` (1 instructions). -/
def b5 : Program := ⸨prog|
ib_check_positivity__notflat:
  xorl %eax, %eax⸩

/-- `ib_check_positivity__done:` (7 instructions). -/
def b6 : Program := ⸨prog|
ib_check_positivity__done:
  movq %rax, 120(%rbx)
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6

end ConLecheX86.Prove.F11.NestN.PosCode
