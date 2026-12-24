import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.V13.TwoPairs

def b_walk : Program := ⸨prog|
defeq_two_types__walk:
  movl 8(%r15,%rdi,4), %eax
  movl 8(%r15,%rsi,4), %edx
  cmpl %edx, %eax
  jne defeq_two_types__put⸩

def b_down : Program := ⸨prog|
defeq_two_types__down:
  movl 4(%r15,%rdi,4), %edi
  movl 4(%r15,%rsi,4), %esi
  cmpb $5, (%r15,%rdi,4)
  jne defeq_two_types__end
  cmpb $5, (%r15,%rsi,4)
  je defeq_two_types__walk⸩

def b_end : Program := ⸨prog|
defeq_two_types__end:
  cmpl %esi, %edi
  jne defeq_two_types__no
  movq %rsp, 24(%rbx)
  andq $-16, %rsp⸩

def b_loop : Program := ⸨prog|
defeq_two_types__loop:
  movq 24(%rbx), %rcx
  cmpq %rbx, %rcx
  je defeq_two_types__yes
  movl (%rcx), %edi
  movl 4(%rcx), %esi
  addq $8, %rcx
  movq %rcx, 24(%rbx)
  movq 8(%rbx), %rdx
  callq defeq
  testl %eax, %eax
  jne defeq_two_types__loop⸩

def b_no : Program := ⸨prog|
defeq_two_types__no:
  movq %rbx, %rsp
  movl 16(%rsp), %edi
  movl (%rsp), %esi
  movq 8(%rsp), %rdx
  addq $32, %rsp
  popq %rbx
  jmp stuck_irrel⸩

def b_put : Program := ⸨prog|
defeq_two_types__put:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  shlq $32, %rdx
  orq %rax, %rdx
  pushq %rdx
  jmp defeq_two_types__down⸩

def b_yes : Program := ⸨prog|
defeq_two_types__yes:
  movq %rbx, %rsp
  jmp defeq_lazy__true⸩

def code : Program := b_walk ++ b_down ++ b_end ++ b_loop ++ b_no ++ b_put ++ b_yes

end ConLecheX86.F2.Prove.F7.V13.TwoPairs
