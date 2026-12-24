import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Walk.ClFirstCode

def f0 : Program := ⸨prog|
cl_first:
  movq 57741312(%r14), %rax
  cmpq $0, 64(%r14)
  jl cl_leave
  testl $2, %eax
  jne cl_first__old
  movq 3936(%r14), %rcx
  orq 3944(%r14), %rcx
  je cl_first__old
  movq %rsp, %rcx
  subq $16777216, %rcx
  cmpq 56(%r14), %rcx
  jb cl_first__stack
  movq 72(%r14), %rcx
  shrq $4, %rcx
  addq $4194303, %rcx
  cmpl %ecx, 3908(%r14)
  jae cl_first__spent⸩

def f1 : Program := ⸨prog|
cl_first__old:
  cmpq 56(%r14), %rsp
  jb cl_leave
  testl $4, %eax
  jne cl_leave
  orl $4, %eax
  jmp cl_first__start⸩

def f2 : Program := ⸨prog|
cl_first__spent:
  testl $8, %eax
  jne cl_first__walks
  cmpl $-2, 3908(%r14)
  je cl_first__block⸩

def f3 : Program := ⸨prog|
cl_first__walks:
  orl $2, %eax
  jmp cl_first__start⸩

def f4 : Program := ⸨prog|
cl_first__stack:
  testl $8, %eax
  jne cl_first__walks⸩

def f5 : Program := ⸨prog|
cl_first__block:
  orl $8, %eax⸩

def f6 : Program := ⸨prog|
cl_first__start:
  movq %rax, 57741312(%r14)
  movq 57738432(%r14), %rsp
  callq cap_restart
  movq 57741312(%r14), %rax
  testl $8, %eax
  je cl_first__no8
  subq $1, 96(%r14)
cl_first__no8:
  testl $2, %eax
  je cl_first__no2
  movq $1, 96(%r14)
  movq $0, 3976(%r14)
cl_first__no2:
  testl $4, %eax
  jne cl_again_more__wide
  callq cap_tiers
  callq drv_fold
  jmp cl_again__out⸩

def f7 : Program := ⸨prog|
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
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  retq
  retq
  retq⸩

def code_cl_first : Program :=
  f0 ++ f1 ++ f2 ++ f3 ++ f4 ++ f5 ++ f6 ++ f7

end ConLecheX86.F2.Prove.Walk.ClFirstCode
