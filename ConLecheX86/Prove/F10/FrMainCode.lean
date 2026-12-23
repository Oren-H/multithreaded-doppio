import ConLecheX86Text.FrMain2
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F10.FrMain

def b0 : Program := ⸨prog|
fr_main:
  subq $8, %rsp
  callq bi_init
  callq fr_reset_ids
  leaq fr_main__prelude_text(%rip), %rdi
  movq fr_main__prelude_len(%rip), %rsi
  callq fr_parse
  cmpq $6, 1088(%r14)
  jne fr_main__bad
  movq 1080(%r14), %rax
  xorl %ecx, %ecx⸩

def b1 : Program := ⸨prog|
fr_main__key:
  cmpb $6, (%rax)
  jne fr_main__flag
  movq 1112(%r14), %rdx
  movq 24(%rax), %rsi
  movzwl (%rdx,%rsi,8), %edx
  testl %edx, %edx
  je fr_main__bad⸩

def b1f : Program := ⸨prog|
fr_main__flag:
  movl 8(%rax), %edx
  movzbl 20(%r15,%rdx,8), %edx
  andl $31, %edx
  addl $1, %ecx
  cmpl %ecx, %edx
  jne fr_main__bad
  addq $32, %rax
  cmpl $6, %ecx
  jne fr_main__key
  movq $6, 1104(%r14)
  callq fr_reset_ids
  movq 1408(%r14), %rdi
  movq 520(%r14), %rsi
  callq fr_parse⸩

def b2 : Program := ⸨prog|
fr_main__parsed:
  callq pr_prepare
  movq 1416(%r14), %rdi
  movq 1424(%r14), %rsi
  callq pn_init
  addq $8, %rsp
  retq⸩

def b3 : Program := ⸨prog|
fr_main__bad:
  jmp cl_exhausted⸩

def code : Program := b0 ++ b1 ++ b1f ++ b2 ++ b3

theorem code_eq_text : code = ConLecheX86.Text.FrMain2.fn.fr_main := by rfl

end ConLecheX86.Prove.F10.FrMain
