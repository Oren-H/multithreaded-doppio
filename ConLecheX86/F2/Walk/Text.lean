import AsmRead
import Kraken.X64.Parser
import X86WP.Policy

open Kraken.X64

namespace ConLecheX86.F2.Walk

/-- `cl_parse`'s main block. -/
def b0P : Program := ⸨prog|
cl_parse:
  movq %r8, %rax
  negq %rax
  andl $2097151, %eax
  leaq 2097152(%rax), %r11
  cmpq %r11, %r9
  jb cl_parse__small
  leaq (%r8,%rax), %r10
  leaq 0(%r10), %r11
  movq %rsp, 0(%r11)
  movq %rbx, 8(%r11)
  movq %rbp, 16(%r11)
  movq %r12, 24(%r11)
  movq %r13, 32(%r11)
  movq %r14, 40(%r11)
  movq %r15, 48(%r11)
  movq %r11, %r14
  movq $0, 4088(%r14)
  movq %r10, 512(%r14)
  movq %rdi, 1408(%r14)
  movq %rsi, 520(%r14)
  subq %rax, %r9
  movq %r9, 1208(%r14)
  movabsq $4611686018427387904, %rax
  movq %rax, 64(%r14)
  leaq 2097152(%r10), %rsp
  callq entry_layout_x
  movq 2144(%r14), %r15
  movq 1216(%r14), %rsp
  callq fr_main
  movq %r14, 4088(%r14)
  movl $4, %eax
  movq 8(%r14), %rbx
  movq 16(%r14), %rbp
  movq 24(%r14), %r12
  movq 32(%r14), %r13
  movq 48(%r14), %r15
  movq 0(%r14), %rsp
  movq 40(%r14), %r14
  retq⸩

/-- `cl_parse`'s NO_CLAIM block. -/
def b1P : Program := ⸨prog|
cl_parse__small:
  movl $3, %eax
  retq⸩

/-- `cl_parse`. -/
def codeP : Program := b0P ++ b1P

end ConLecheX86.F2.Walk
