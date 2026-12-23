import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.Version14

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.WmIota

set_option maxRecDepth 8192

/-- `wm_iota:` (15 instructions). -/
def b0 : Program := ⸨prog|
wm_iota:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $40, %rsp
  movq %rdi, %rbx
  movq %rsi, %rbp
  movl %edx, %r12d
  movl %ecx, %r13d
  movq %r8, 0(%rsp)
  movl 16(%rbx), %eax
  movl 24(%rbx), %ecx
  addq $1, %rcx⸩

/-- `wm_iota__peel:` (7 instructions). -/
def b1 : Program := ⸨prog|
wm_iota__peel:
  cmpb $7, (%r15,%rax,4)
  jne wm_iota__none
  movl 8(%r15,%rax,4), %eax
  subq $1, %rcx
  jne wm_iota__peel
  movl %r13d, %edx
  xorl %eax, %eax⸩

/-- `wm_iota__w:` (5 instructions). -/
def b2 : Program := ⸨prog|
wm_iota__w:
  cmpb $5, (%r15,%rdx,4)
  jne wm_iota__wh
  movl 4(%r15,%rdx,4), %edx
  addq $1, %rax
  jmp wm_iota__w⸩

/-- `wm_iota__wh:` (14 instructions). -/
def b3 : Program := ⸨prog|
wm_iota__wh:
  cmpb $4, (%r15,%rdx,4)
  jne wm_iota__prep
  movl 8(%r15,%rdx,4), %edi
  movl 16(%r15,%rdi,4), %ecx
  testl %ecx, %ecx
  je wm_iota__prep
  movq 1248(%r14), %r8
  leaq (%r8,%rcx,8), %r9
  cmpb $5, (%r9)
  jne wm_iota__prep
  cmpl 8212(%r14), %edi
  jne wm_iota__have
  cmpq $1, %rax
  jne wm_iota__have⸩

/-- `wm_iota__prep:` (12 instructions). -/
def b4 : Program := ⸨prog|
wm_iota__prep:
  movq %rbx, %rdi
  movq %rbp, %rsi
  movl %r13d, %edx
  movq 0(%rsp), %rcx
  callq prepare_major
  testq %rdx, %rdx
  je wm_iota__none
  movl %eax, %r13d
  movq %rdx, %r9
  movq %rcx, %r8
  movl %eax, %edx
  xorl %eax, %eax⸩

/-- `wm_iota__v:` (5 instructions). -/
def b5 : Program := ⸨prog|
wm_iota__v:
  cmpb $5, (%r15,%rdx,4)
  jne wm_iota__vh
  movl 4(%r15,%rdx,4), %edx
  addq $1, %rax
  jmp wm_iota__v⸩

/-- `wm_iota__vh:` (1 instructions). -/
def b6 : Program := ⸨prog|
wm_iota__vh:
  movl 8(%r15,%rdx,4), %edi⸩

/-- `wm_iota__have:` (3 instructions). -/
def b7 : Program := ⸨prog|
wm_iota__have:
  movl 32(%rbx), %ecx
  movl 36(%rbx), %esi
  leaq (%rbp,%rsi,8), %rsi⸩

/-- `wm_iota__rule:` (7 instructions). -/
def b8 : Program := ⸨prog|
wm_iota__rule:
  testl %ecx, %ecx
  je wm_iota__none
  cmpl 0(%rsi), %edi
  je wm_iota__found
  addq $16, %rsi
  subl $1, %ecx
  jmp wm_iota__rule⸩

/-- `wm_iota__found:` (14 instructions). -/
def b9 : Program := ⸨prog|
wm_iota__found:
  movl 4(%rsi), %ecx
  movq %rcx, 8(%rsp)
  movl 24(%r9), %edx
  addq %rcx, %rdx
  cmpq %rax, %rdx
  jne wm_iota__none
  testl $256, 0(%rbx)
  jne wm_iota__ok
  movl 12(%rsi), %eax
  testl %eax, %eax
  jne wm_iota__fire
  movl 12(%r9), %eax
  movl (%r8,%rax,8), %edx
  jmp wm_iota__nocert⸩

/-- `wm_iota__fire:` (1 instructions). -/
def b10 : Program := ⸨prog|
wm_iota__fire:
  movl 4(%rbp,%rax,8), %edx⸩

/-- `wm_iota__nocert:` (13 instructions). -/
def b11 : Program := ⸨prog|
wm_iota__nocert:
  movl 20(%r9), %eax
  movl 16(%r15,%rax,4), %eax
  testl %eax, %eax
  je wm_iota__ask
  movq 1248(%r14), %r8
  leaq (%r8,%rax,8), %rax
  cmpb $4, (%rax)
  jne wm_iota__ask
  testl $131072, 0(%rax)
  je wm_iota__ask
  movl 12(%rax), %ecx
  cmpl (%r8,%rcx,8), %edx
  jne wm_iota__ask⸩

/-- `wm_iota__ok:` (7 instructions). -/
def b12 : Program := ⸨prog|
wm_iota__ok:
  movl %edi, %esi
  movl 8(%rbx), %edi
  movl %r12d, %edx
  callq rule_body_at
  movl %r13d, %edx
  movq 8(%rsp), %rcx
  jmp wm_iota__ret⸩

/-- `wm_iota__ask:` (3 instructions). -/
def b13 : Program := ⸨prog|
wm_iota__ask:
  xorl %eax, %eax
  movl $1, %edx
  jmp wm_iota__ret⸩

/-- `wm_iota__none:` (2 instructions). -/
def b14 : Program := ⸨prog|
wm_iota__none:
  xorl %eax, %eax
  xorl %edx, %edx⸩

/-- `wm_iota__ret:` (6 instructions). -/
def b15 : Program := ⸨prog|
wm_iota__ret:
  addq $40, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15

theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.wm_iota := by rfl

end ConLecheX86.F2.Prove.F7.WmIota
