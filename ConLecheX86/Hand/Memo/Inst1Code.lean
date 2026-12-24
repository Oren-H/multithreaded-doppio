import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Kept.Inst1CodeF3

/-- `inst1_m:` (5 instructions). -/
def m0 : Program := ⸨prog|
inst1_m:
  movzwl 2(%r15,%rdi,4), %r8d
  cmpq %rdx, %r8
  ja inst1_m__go
  cmpq $65535, %r8
  jb inst1_m__ret⸩

/-- `inst1_m__go:` (25 instructions). -/
def m1 : Program := ⸨prog|
inst1_m__go:
  cmpq $65534, %rdx
  jae cl_exhausted
  leaq 1(,%rdx,8), %r10
  shlq $32, %r10
  orq %rdi, %r10
  movl %esi, %r11d
  imulq $1821285621, %r10, %r9
  addq %r11, %r9
  imulq $1821285621, %r9, %r9
  movl %r9d, %r8d
  imulq $-1640531535, %r9, %r9
  shrq $37, %r9
  andq 3616(%r14), %r9
  cmpb %r8b, 276828160(%r14,%r9)
  jne inst1_m__imtag
  shlq $5, %r9
  addq 920(%r14), %r9
  cmpq %r10, (%r9)
  jne inst1_m__imobs
  cmpq %r11, 8(%r9)
  jne inst1_m__imobs
  cmpq $0, 16(%r9)
  jne inst1_m__imobs
  movq 24(%r9), %rax
  retq⸩

/-- `inst1_m__imtag:` (3 instructions). -/
def m2t : Program := ⸨prog|
inst1_m__imtag:
  movb %r8b, 276828160(%r14,%r9)
  shlq $5, %r9
  addq 920(%r14), %r9⸩

/-- `inst1_m__imobs:` (3 instructions). -/
def m2 : Program := ⸨prog|
inst1_m__imobs:
  movq %r10, (%r9)
  movq %r11, 8(%r9)
  movq $0, 16(%r9)⸩

/-- `inst1_m__imrun:` (5 instructions). -/
def m3 : Program := ⸨prog|
inst1_m__imrun:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movq %r9, 3584(%r14)
  addl $65536, 3640(%r14)
  jb inst1_m__mmwrap⸩

/-- `inst1_m__mmrun:` (22 instructions). -/
def m4 : Program := ⸨prog|
inst1_m__mmrun:
  movl %esi, 464(%r14)
  leaq 468(%r14), %r8
  movq %r8, 448(%r14)
  movl $1, %r8d
  movq %r8, 456(%r14)
  pushq %rbp
  pushq %r13
  subq $8, %rsp
  movq %rdx, %rbp
  movl 3640(%r14), %r13d
  subq %rbp, %r13
  shlq $32, %r13
  imulq $40503, %rbp, %rcx
  subq %rcx, %r13
  movzwl 2(%r15,%rdi,4), %r8d
  subq %rbp, %r8
  cmpq $1, %r8
  ja inst1_m__gen
  movl %esi, %r8d
  cmpw $0, 2(%r15,%r8,4)
  jne inst1_m__gen
  callq wk_walk_n⸩

/-- `inst1_m__mmb:` (3 instructions). -/
def m4b : Program := ⸨prog|
inst1_m__mmb:
  addq $8, %rsp
  popq %r13
  popq %rbp⸩

/-- `inst1_m__mmret:` (3 instructions). -/
def m5 : Program := ⸨prog|
inst1_m__mmret:
  movq 3584(%r14), %r8
  movq %rax, 24(%r8)
  retq⸩

/-- `inst1_m__gen:` (5 instructions). -/
def m5g : Program := ⸨prog|
inst1_m__gen:
  movl $1, %ecx
  movl $1, 3644(%r14)
  callq inst_rev_n_old
  callq inst_rev_go_m
  jmp inst1_m__mmb⸩

/-- `inst1_m__mmwrap:` (4 instructions). -/
def m6 : Program := ⸨prog|
inst1_m__mmwrap:
  subq $8, %rsp
  callq wk_clear
  addq $8, %rsp
  jmp inst1_m__mmrun⸩

/-- `inst1_m__ret:` (2 instructions). -/
def m7 : Program := ⸨prog|
inst1_m__ret:
  movl %edi, %eax
  retq⸩

/-- The blocks of `inst1_m`. -/
def code_inst1_m : Program := m0 ++ m1 ++ m2t ++ m2 ++ m3 ++ m4 ++ m4b ++ m5 ++ m5g ++ m6 ++ m7

end ConLecheX86.F2.Prove.Kept.Inst1CodeF3
