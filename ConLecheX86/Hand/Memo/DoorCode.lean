import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Kept.DoorCode

/-- `inst_rev_range_m:` (11 instructions). -/
def d0 : Program := ⸨prog|
inst_rev_range_m:
  movzwl 2(%r15,%rdi,4), %r8d
  cmpl $65535, %r8d
  je inst_rev_range_m__open
  subq %rcx, %r8
  jbe inst_rev_range_c
  cmpq %rdx, %r8
  ja inst_rev_range_m__open
  cmpq $32, %r8
  ja inst_rev_range_m__open
  negq %r8
  xorl %r10d, %r10d⸩

/-- `inst_rev_range_m__vt:` (6 instructions). -/
def d1 : Program := ⸨prog|
inst_rev_range_m__vt:
  movl (%rsi,%r8,4), %eax
  orl (%r15,%rax,4), %r10d
  addq $1, %r8
  jne inst_rev_range_m__vt
  cmpl $65535, %r10d
  jbe inst_rev_range_c⸩

/-- `inst_rev_range_m__open:` (20 instructions). -/
def d2 : Program := ⸨prog|
inst_rev_range_m__open:
  testq %rdx, %rdx
  je inst_rev_range_c
  cmpq $65535, %rcx
  jae inst_rev_range_c
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movq %rsi, 448(%r14)
  movq %rdx, 456(%r14)
  pushq %rbp
  pushq %r13
  subq $8, %rsp
  movq %rcx, %rbp
  movq %rdx, %rcx
  movl $1, 3644(%r14)
  callq inst_rev_n_old
  callq inst_rev_go_m
  addq $8, %rsp
  popq %r13
  popq %rbp
  retq⸩

/-- The blocks of `inst_rev_range_m`. -/
def code_inst_rev_range_m : Program := d0 ++ d1 ++ d2

end ConLecheX86.F2.Prove.Kept.DoorCode
