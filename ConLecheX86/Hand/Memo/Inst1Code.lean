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
  cmpq $65535, %rdx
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
  cmpb %r8b, 278921216(%r14,%r9)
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
  movb %r8b, 278921216(%r14,%r9)
  shlq $5, %r9
  addq 920(%r14), %r9⸩

/-- `inst1_m__imobs:` (3 instructions). -/
def m2 : Program := ⸨prog|
inst1_m__imobs:
  movq %r10, (%r9)
  movq %r11, 8(%r9)
  movq $0, 16(%r9)⸩

/-- `inst1_m__imrun:` (3 instructions). -/
def m3 : Program := ⸨prog|
inst1_m__imrun:
  movq %r9, 3584(%r14)
  addl $1, 532(%r14)
  jb inst1_m__mmwrap⸩

/-- `inst1_m__mmrun:` (19 instructions). -/
def m4 : Program := ⸨prog|
inst1_m__mmrun:
  movl %esi, 464(%r14)
  leaq 468(%r14), %r8
  movq %r8, 448(%r14)
  movl $1, %r8d
  movq %r8, 456(%r14)
  shlq $48, %r8
  movq %rdx, %r9
  shlq $32, %r9
  orq %r9, %r8
  movq %r8, 3840(%r14)
  pushq %rbp
  pushq %r13
  subq $8, %rsp
  movq %rdx, %rbp
  movl 532(%r14), %r13d
  callq inst_rev_go_m
  addq $8, %rsp
  popq %r13
  popq %rbp⸩

/-- `inst1_m__mmret:` (3 instructions). -/
def m5 : Program := ⸨prog|
inst1_m__mmret:
  movq 3584(%r14), %r8
  movq %rax, 24(%r8)
  retq⸩

/-- `inst1_m__mmwrap:` (4 instructions). -/
def m6 : Program := ⸨prog|
inst1_m__mmwrap:
  subq $8, %rsp
  callq walk_wrap
  addq $8, %rsp
  jmp inst1_m__mmrun⸩

/-- `inst1_m__ret:` (2 instructions). -/
def m7 : Program := ⸨prog|
inst1_m__ret:
  movl %edi, %eax
  retq⸩

/-- The blocks of `inst1_m`. -/
def code_inst1_m : Program := m0 ++ m1 ++ m2t ++ m2 ++ m3 ++ m4 ++ m5 ++ m6 ++ m7

end ConLecheX86.F2.Prove.Kept.Inst1CodeF3
