import Kraken.X64.Parser
import X86WP.Core
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesLater

set_option maxRecDepth 8192

/-- `names_first:` (20 instructions). -/
def f0 : Program := ⸨prog|
names_first:
  movl $2, %eax
  cmpq $0, 58265664(%r14)
  je names_first__ret
  testl $512, 0(%r15,%rsi,4)
  je names_first__ret
  pushq %rbx
  pushq %r12
  pushq %rsi
  movq %rdi, %r12
  leaq 276824064(%r14), %rbx
  movl %esi, %ecx
  andl $2097150, %ecx
  cmpq %rsi, 4194304(%rbx,%rcx,8)
  jne names_first__try
  movq 4194312(%rbx,%rcx,8), %rsi
  testq %rsi, %rsi
  js names_first__try
  callq lpu_subset
  testl %eax, %eax
  je names_first__out⸩

/-- `names_first__keep:` (7 instructions). -/
def f1 : Program := ⸨prog|
names_first__keep:
  movq 58265664(%r14), %rax
  cmpq $2097136, %rax
  jae names_first__late
  movq 0(%rsp), %rcx
  movl %ecx, 58720320(%r14,%rax,4)
  addq $1, 58265664(%r14)
  movl $1, %eax⸩

/-- `names_first__out:` (3 instructions). -/
def f2 : Program := ⸨prog|
names_first__out:
  addq $8, %rsp
  popq %r12
  popq %rbx⸩

/-- `names_first__ret:` (1 instructions). -/
def f3 : Program := ⸨prog|
names_first__ret:
  retq⸩

/-- `names_first__try:` (2 instructions). -/
def f4 : Program := ⸨prog|
names_first__try:
  addl $1, 532(%r14)
  jb names_first__wrap⸩

/-- `names_first__go:` (12 instructions). -/
def f5 : Program := ⸨prog|
names_first__go:
  movq 928(%r14), %rbx
  addq $6291456, %rbx
  movq 0(%rsp), %rdi
  movq 58265672(%r14), %r10
  addq $0, %r10
  callq lp_mark
  testl %eax, %eax
  je names_first__late
  cmpq 58265672(%r14), %r10
  jae names_first__keep
  movq %r10, 58265672(%r14)
  jmp names_first__keep⸩

/-- `names_first__late:` (3 instructions). -/
def f6 : Program := ⸨prog|
names_first__late:
  callq names_replay
  movl $2, %eax
  jmp names_first__out⸩

/-- `names_first__wrap:` (2 instructions). -/
def f7 : Program := ⸨prog|
names_first__wrap:
  callq walk_wrap
  jmp names_first__go⸩

/-- **The code of `names_first`.** -/
def firstCode : Program := f0 ++ f1 ++ f2 ++ f3 ++ f4 ++ f5 ++ f6 ++ f7

end ConLecheX86.Hand.F2.Prove.Kept.NamesLater
