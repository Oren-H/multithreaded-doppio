import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Walk.WkBackCode

def k0 : Program := ⸨prog|
wk_back:
  cmpl $1, 4020(%r14)
  ja cl_exhausted
  je wk_back__all
  cmpl $-1, 3908(%r14)
  jne wk_back__all
  movl 3640(%r14), %ecx
  cmpl %ecx, 3896(%r14)
  jne wk_back__all
  movabsq $7114586112, %rcx
  movq (%r14,%rcx), %rcx
  movq %rcx, %rdx
  shrq $32, %rdx
  cmpl %edx, 3904(%r14)
  jne wk_back__all
  addl $524288, %ecx
  jb wk_back__all
  cmpl %eax, %ecx
  jae wk_back__all
  movl %ecx, 3908(%r14)
  jmp wk_back__go⸩

def k1 : Program := ⸨prog|
wk_back__all:
  movq $3, 96(%r14)
  movl $0, 3908(%r14)⸩

def k2 : Program := ⸨prog|
wk_back__go:
  movq 3920(%r14), %rsp
  movl 3640(%r14), %r13d
  addl $65536, 3640(%r14)
  jb wk_back__wrap⸩

def k3 : Program := ⸨prog|
wk_back__num:
  movl 3928(%r14), %ebp
  cmpl $-1, %ebp
  je wk_back__l
  movq 4008(%r14), %r12
  movq 3992(%r14), %rbx
  movl 4016(%r14), %edi
  imulq $40503, %rbp, %rcx
  subq %rbp, %r13
  shlq $32, %r13
  subq %rcx, %r13
  pushq %r13
  movl 3640(%r14), %r13d
  subq %rbp, %r13
  shlq $32, %r13
  subq %rcx, %r13
  callq inst_rev_was_n
  popq %r13
  retq⸩

def k4 : Program := ⸨prog|
wk_back__l:
  movq 8(%rsp), %rbx
  leaq 8(%rsp), %r12
  movq 40(%rsp), %rdi
  xorl %ebp, %ebp
  shlq $32, %r13
  pushq %r13
  movl 3640(%r14), %r13d
  shlq $32, %r13
  callq inst_lr_was
  popq %r13
  retq⸩

def k5 : Program := ⸨prog|
wk_back__wrap:
  subq $8, %rsp
  callq wk_clear
  addq $8, %rsp
  jmp wk_back__num⸩

def code_wk_back : Program :=
  k0 ++ k1 ++ k2 ++ k3 ++ k4 ++ k5

end ConLecheX86.F2.Prove.Walk.WkBackCode
