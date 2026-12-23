import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2
import ConLecheX86.F2.Gen.OpenIf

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

/-- `ib_depth:` (2 instructions). -/
def b1 : Program := ⸨prog|
ib_depth:
  addl $1, 532(%r14)
  jb ib_depth__wrap⸩

/-- `ib_depth__run:` (4 instructions). -/
def b2 : Program := ⸨prog|
ib_depth__run:
  subq $8, %rsp
  callq ib_depth_go
  addq $8, %rsp
  retq⸩

/-- `ib_depth__wrap:` (4 instructions). -/
def b3 : Program := ⸨prog|
ib_depth__wrap:
  subq $8, %rsp
  callq walk_wrap
  addq $8, %rsp
  jmp ib_depth__run⸩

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

/-- `ib_depth_go__memo:` (13 instructions). -/
def b5 : Program := ⸨prog|
ib_depth_go__memo:
  movabsq $11400714819323198485, %rcx
  imulq %rdi, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq 928(%r14), %rcx
  addq $9437184, %rcx
  cmpq %rdi, 0(%rcx)
  jne ib_depth_go__miss
  movl 532(%r14), %edx
  cmpl %edx, 8(%rcx)
  jne ib_depth_go__miss
  movl 12(%rcx), %eax
  retq⸩

/-- `ib_depth_go__miss:` (14 instructions). -/
def b6 : Program := ⸨prog|
ib_depth_go__miss:
  pushq %rdi
  pushq %rcx
  pushq %r12
  cmpb $8, %al
  je ib_depth_go__let
  cmpb $11, %al
  je ib_depth_go__proj
  movl 4(%r15,%rdi,4), %edi
  callq ib_depth_go
  movl %eax, %r12d
  movq 16(%rsp), %rdi
  movl 8(%r15,%rdi,4), %edi
  callq ib_depth_go
  jmp ib_depth_go__max1⸩

/-- `ib_depth_go__let:` (9 instructions). -/
def b7 : Program := ⸨prog|
ib_depth_go__let:
  movl 8(%r15,%rdi,4), %edi
  callq ib_depth_go
  movl %eax, %r12d
  movq 16(%rsp), %rdi
  movl 12(%r15,%rdi,4), %edi
  callq ib_depth_go
  cmpl %r12d, %eax
  jb ib_depth_go__let_b
  movl %eax, %r12d⸩

/-- `ib_depth_go__let_b:` (3 instructions). -/
def b8 : Program := ⸨prog|
ib_depth_go__let_b:
  movq 16(%rsp), %rdi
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

/-- `ib_depth_go__put:` (8 instructions). -/
def b12 : Program := ⸨prog|
ib_depth_go__put:
  popq %r12
  popq %rcx
  popq %rdi
  movq %rdi, 0(%rcx)
  movl 532(%r14), %edx
  movl %edx, 8(%rcx)
  movl %eax, 12(%rcx)
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12

end ConLecheX86.F2.Prove.F11.WalkFuelCode

namespace ConLecheX86.F2.Prove.F11.WalkFuelCode
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_walk_fuel := by rfl
end ConLecheX86.F2.Prove.F11.WalkFuelCode
