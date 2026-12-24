import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Hand.Prove.F1.FrParse

/-- `fr_parse:` (19 instructions). -/
def b_entry : Program := ⸨prog|
fr_parse:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  testq %rsi, %rsi
  je fr_parse__done
  movq %rsi, %rax
  shrq $4, %rax
  orq $1023, %rax
  bsrq %rax, %rcx
  movl $2, %eax
  shlq %cl, %rax
  movabsq $8053063680, %rcx
  movl $33554432, %edx
  cmpq $0, 2184(%r14)
  jne fr_parse__far
  movabsq $180388626432, %rcx
  movl $268435456, %edx⸩

/-- `fr_parse__far:` (9 instructions). -/
def b_far : Program := ⸨prog|
fr_parse__far:
  addq %r14, %rcx
  movq %rcx, 3736(%r14)
  cmpq %rdx, %rax
  jbe fr_parse__fits
  movq %rdx, %rax
  shlq $4, %rdx
  cmpq %rdx, %rsi
  jbe fr_parse__fits
  movl $1, %eax⸩

/-- `fr_parse__fits:` (11 instructions). -/
def b_fits : Program := ⸨prog|
fr_parse__fits:
  leaq -1(%rax), %rcx
  movq %rcx, 3720(%r14)
  shrq $3, %rcx
  subq %rcx, %rax
  movq %rax, 3728(%r14)
  movq %rdi, %rbx
  leaq (%rdi,%rsi), %rbp
  movq %rdi, %r12
  cmpq $65, %rsi
  jb fr_parse__split
  leaq -65(%rbp), %rax⸩

/-- `fr_parse__scan:` (6 instructions). -/
def b_scan : Program := ⸨prog|
fr_parse__scan:
  cmpb $10, (%rax)
  je fr_parse__found
  cmpq %rbx, %rax
  je fr_parse__split
  subq $1, %rax
  jmp fr_parse__scan⸩

/-- `fr_parse__found:` (1 instruction). -/
def b_found : Program := ⸨prog|
fr_parse__found:
  leaq 1(%rax), %r12⸩

/-- `fr_parse__split:` (11 instructions). -/
def b_split : Program := ⸨prog|
fr_parse__split:
  movq %rbp, %rcx
  subq %r12, %rcx
  cmpq 2168(%r14), %rcx
  jae cl_exhausted
  movq %rcx, %rax
  addq $65, %rax
  cmpq 2168(%r14), %rax
  ja cl_exhausted
  movq 744(%r14), %rdi
  movq %r12, %rsi
  jmp fr_parse__ctest⸩

/-- `fr_parse__copy:` (5 instructions). -/
def b_copy : Program := ⸨prog|
fr_parse__copy:
  movzbl (%rsi), %eax
  movb %al, (%rdi)
  addq $1, %rsi
  addq $1, %rdi
  subq $1, %rcx⸩

/-- `fr_parse__ctest:` (6 instructions). -/
def b_ctest : Program := ⸨prog|
fr_parse__ctest:
  testq %rcx, %rcx
  jne fr_parse__copy
  cmpb $10, -1(%rbp)
  je fr_parse__lf
  movb $10, (%rdi)
  addq $1, %rdi⸩

/-- `fr_parse__lf:` (13 instructions). -/
def b_lf : Program := ⸨prog|
fr_parse__lf:
  movq %rdi, %r13
  cmpq %rbx, %r12
  je fr_parse__htail
  movq %rbx, %rdi
  movl $1, %esi
  callq pg_line
  movq %rdx, %rdi
  movq %r12, %rsi
  callq ps_pick
  movq 744(%r14), %rdi
  movq %r13, %rsi
  callq ps_pick
  jmp fr_parse__done⸩

/-- `fr_parse__htail:` (6 instructions). -/
def b_htail : Program := ⸨prog|
fr_parse__htail:
  movq 744(%r14), %rdi
  movl $1, %esi
  callq pg_line
  movq %rdx, %rdi
  movq %r13, %rsi
  callq ps_pick⸩

/-- `fr_parse__done:` (6 instructions). -/
def b_done : Program := ⸨prog|
fr_parse__done:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `fr_parse`: its blocks in the order of the file. -/
def code : Program := b_entry ++ b_far ++ b_fits ++ b_scan ++ b_found ++ b_split ++ b_copy ++ b_ctest ++ b_lf ++ b_htail ++ b_done

end ConLecheX86.Hand.Prove.F1.FrParse
