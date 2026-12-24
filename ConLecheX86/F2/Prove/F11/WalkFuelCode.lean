import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.F2.Gen.OpenIf
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.WalkFuelCode
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

/-- `ib_walk_fuel:` (6 instructions). -/
def b0 : Program := ⸨prog|
ib_walk_fuel:
  subq $8, %rsp
  callq ib_depth
  addq $8, %rsp
  movl %eax, %eax
  addq $1024, %rax
  retq⸩

def bT : Program := ⸨prog|
ib_depth:
  testb $1, 96(%r14)
  jne ib_depth_b⸩

def b1 : Program := ⸨prog|
ib_depth__door:
  addl $65536, 3640(%r14)
  jb ib_depth__wrap⸩

def b2 : Program := ⸨prog|
ib_depth__run:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  pushq %rdi
  subq $8, %rsp
  movl 3908(%r14), %eax
  pushq %rax
  movl $0, 3908(%r14)
  leaq -8(%rsp), %rax
  movq %rax, 3920(%r14)
  callq ib_depth_go
  cmpq $0, 3920(%r14)
  je ib_depth__full
  popq %rcx
  movl %ecx, 3908(%r14)
  addq $16, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def b2n1 : Program := ⸨prog|
ib_depth__full:
  popq %rcx
  movl %ecx, 3908(%r14)
  subq $1, 96(%r14)
  addq $8, %rsp
  popq %rdi
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  jmp ib_depth_b⸩

/-- `ib_depth__wrap:` (4 instructions). -/
def b3 : Program := ⸨prog|
ib_depth__wrap:
  subq $8, %rsp
  callq bw_clear
  addq $8, %rsp
  jmp ib_depth__run⸩

def b3F : Program := ⸨prog|
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  retq
  retq
  retq
  retq
  retq
  retq⸩

/-- `ib_depth_go:` (15 instructions). -/
def b4 : Program := ⸨prog|
ib_depth_go:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl 0(%r15,%rdi,4), %eax
  cmpb $5, %al
  je ib_depth_go__memo
  cmpb $6, %al
  je ib_depth_go__memo
  cmpb $7, %al
  je ib_depth_go__memo
  cmpb $8, %al
  je ib_depth_go__memo
  cmpb $11, %al
  je ib_depth_go__memo
  movl $1, %eax
  retq⸩

/-- `ib_depth_go__memo:` (11 instructions). -/
def b5 : Program := ⸨prog|
ib_depth_go__memo:
  movl 3640(%r14), %edx
  shlq $32, %rdx
  addq %rdi, %rdx
  imulq $-1640531535, %rdx, %rcx
  shrq $29, %rcx
  andl $262142, %ecx
  cmpq %rdx, 278921216(%r14,%rcx,8)
  jb ib_depth_go__miss
  ja ib_depth_go__over
  movl 278921224(%r14,%rcx,8), %eax
  retq⸩

/-- `ib_depth_go__miss:` (14 instructions). -/
def b6 : Program := ⸨prog|
ib_depth_go__miss:
  pushq %rdx
  pushq %rcx
  pushq %r12
  cmpb $8, %al
  je ib_depth_go__let
  cmpb $11, %al
  je ib_depth_go__proj
  movl 4(%r15,%rdi,4), %edi
  callq ib_depth_go
  movl %eax, %r12d
  movl 16(%rsp), %edi
  movl 8(%r15,%rdi,4), %edi
  callq ib_depth_go
  jmp ib_depth_go__max1⸩

/-- `ib_depth_go__let:` (9 instructions). -/
def b7 : Program := ⸨prog|
ib_depth_go__let:
  movl 8(%r15,%rdi,4), %edi
  callq ib_depth_go
  movl %eax, %r12d
  movl 16(%rsp), %edi
  movl 12(%r15,%rdi,4), %edi
  callq ib_depth_go
  cmpl %r12d, %eax
  jb ib_depth_go__let_b
  movl %eax, %r12d⸩

/-- `ib_depth_go__let_b:` (3 instructions). -/
def b8 : Program := ⸨prog|
ib_depth_go__let_b:
  movl 16(%rsp), %edi
  movl 24(%r15,%rdi,4), %edi
  callq ib_depth_go⸩

/-- `ib_depth_go__max1:` (3 instructions). -/
def b9 : Program := ⸨prog|
ib_depth_go__max1:
  cmpl %r12d, %eax
  jae ib_depth_go__inc
  movl %r12d, %eax⸩

/-- `ib_depth_go__inc:` (2 instructions). -/
def b10 : Program := ⸨prog|
ib_depth_go__inc:
  addl $1, %eax
  jmp ib_depth_go__put⸩

/-- `ib_depth_go__proj:` (3 instructions). -/
def b11 : Program := ⸨prog|
ib_depth_go__proj:
  movl 12(%r15,%rdi,4), %edi
  callq ib_depth_go
  addl $1, %eax⸩

/-- `ib_depth_go__put:` (6 instructions). -/
def b12 : Program := ⸨prog|
ib_depth_go__put:
  popq %r12
  popq %rcx
  popq %rdx
  movq %rdx, 278921216(%r14,%rcx,8)
  movl %eax, 278921224(%r14,%rcx,8)
  retq⸩

def b13 : Program := ⸨prog|
ib_depth_go__over:
  callq wk_look
  testl %eax, %eax
  je ib_depth_go__again
  retq⸩

def b14 : Program := ⸨prog|
ib_depth_go__again:
  cmpl $-1, 3908(%r14)
  jae wk_own_full
  movl 0(%r15,%rdi,4), %eax
  jmp ib_depth_go__miss⸩

def fuelCode : Program := b0

def code : Program := b1 ++ b2 ++ b2n1 ++ b3 ++ b3F ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14

def codeAll : Program := fuelCode ++ (bT ++ code)

end ConLecheX86.F2.Prove.F11.WalkFuelCode
