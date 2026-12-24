import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Walk.CtxRunCode

def r0 : Program := ⸨prog|
ctx_gn_run:
  movq 96(%r14), %rcx
  cmpq 56(%r14), %rcx
  jb ctx_gn_run__old
  leaq -25165824(%rsp), %rcx
  cmpq 56(%r14), %rcx
  jae ctx_gn_run__floor
  movq 56(%r14), %rcx⸩

def r0n1 : Program := ⸨prog|
ctx_gn_run__floor:
  movq %rcx, 4000(%r14)
  movq %rsp, 3920(%r14)
  movl %edi, 4016(%r14)
  movq %rbx, 3992(%r14)
  movq %r12, 4008(%r14)
  movq %rbp, 4024(%r14)
  jmp ctx_gn⸩

def r1 : Program := ⸨prog|
ctx_gn_run__old:
  cmpq $1, 96(%r14)
  je ctx_gn_run__thirty
  leaq -25165824(%rsp), %rcx
  cmpq 56(%r14), %rcx
  jae ctx_gn_run__oldfloor⸩

def r1n1 : Program := ⸨prog|
ctx_gn_run__thirty:
  movq 56(%r14), %rcx⸩

def r1n2 : Program := ⸨prog|
ctx_gn_run__oldfloor:
  movq %rcx, 4000(%r14)
  jmp ctx_gn_old⸩

def r1n2F : Program := ⸨prog|
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  movabsq $0, %rax
  movabsq $0, %rax
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  retq
  retq
  retq⸩

def code_ctx_gn_run : Program :=
  r0 ++ r0n1 ++ r1 ++ r1n1 ++ r1n2 ++ r1n2F

end ConLecheX86.F2.Prove.Walk.CtxRunCode
