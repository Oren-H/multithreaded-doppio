import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Kept.LowCode

def l0 : Program := ⸨prog|
inst_low:
  movslq (%r15,%rdi,4), %r8
  sarq $16, %r8
  subq %rcx, %r8
  cmpq %rdx, %r8
  ja inst_rev_range_c__kept
  leaq 4096(%rsp), %r8
  cmpq 56(%r14), %r8
  jb cl_exhausted
  movq %r12, 448(%r14)
  pushq %rbp
  movq %rcx, %rbp
  leaq (%rsi,%rcx,4), %r12
  callq inst_rev_go_p
  movq 448(%r14), %r12
  popq %rbp
  retq⸩

def l1 : Program := ⸨prog|
inst_low__lo:
  cmpq $65535, %r8
  jae inst_low__sat⸩

def l2 : Program := ⸨prog|
inst_low__same:
  movl %edi, %eax
  retq⸩

def l3 : Program := ⸨prog|
inst_low__sat:
  testq %rdx, %rdx
  je inst_low__same
  jmp cl_exhausted
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax⸩

def code_inst_low : Program := l0 ++ l1 ++ l2 ++ l3

end ConLecheX86.F2.Prove.Kept.LowCode
