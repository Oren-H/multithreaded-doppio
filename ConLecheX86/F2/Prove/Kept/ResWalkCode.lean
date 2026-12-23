import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Kept.Fresh

/-- `res_walk:` (9 instructions). -/
def rwB0 : Program := ⸨prog|
res_walk:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  testl $1024, (%r15,%rdi,4)
  je res_walk__yes0
  pushq %rbx
  movq %rdi, %rbx
  movzbl (%r15,%rbx,4), %eax
  cmpl $5, %eax
  je res_walk__two⸩

/-- `res_walk__t1:` (21 instructions). -/
def rwT1 : Program := ⸨prog|
res_walk__t1:
  cmpl $4, %eax
  je res_walk__const
  cmpl $6, %eax
  je res_walk__two
  cmpl $7, %eax
  je res_walk__two
  cmpl $2, %eax
  je res_walk__fvar
  cmpl $11, %eax
  je res_walk__proj
  cmpl $8, %eax
  je res_walk__let
  cmpl $9, %eax
  je res_walk__nat
  cmpl $10, %eax
  je res_walk__str
  cmpl $1, %eax
  je res_walk__mark
  cmpl $3, %eax
  je res_walk__mark
  jmp cl_exhausted⸩

/-- `res_walk__two:` (6 instructions). -/
def rwTwo : Program := ⸨prog|
res_walk__two:
  movl 4(%r15,%rbx,4), %edi
  testl $1024, (%r15,%rdi,4)
  je res_walk__k1
  callq res_walk_set
  testl %eax, %eax
  je res_walk__no⸩

/-- `res_walk__k1:` (6 instructions). -/
def rwK1 : Program := ⸨prog|
res_walk__k1:
  movl 8(%r15,%rbx,4), %edi
  testl $1024, (%r15,%rdi,4)
  je res_walk__mark
  callq res_walk_set
  testl %eax, %eax
  je res_walk__no⸩

/-- `res_walk__mark:` (4 instructions). -/
def rwMark : Program := ⸨prog|
res_walk__mark:
  andl $-1025, (%r15,%rbx,4)
  movl $1, %eax
  popq %rbx
  retq⸩

/-- `res_walk__let:` (13 instructions). -/
def rwLet : Program := ⸨prog|
res_walk__let:
  movl 8(%r15,%rbx,4), %edi
  callq res_walk
  testl %eax, %eax
  je res_walk__no
  movl 12(%r15,%rbx,4), %edi
  callq res_walk
  testl %eax, %eax
  je res_walk__no
  movl 24(%r15,%rbx,4), %edi
  callq res_walk
  testl %eax, %eax
  je res_walk__no
  jmp res_walk__mark⸩

/-- `res_walk__fvar:` (5 instructions). -/
def rwFvar : Program := ⸨prog|
res_walk__fvar:
  movl 12(%r15,%rbx,4), %edi
  callq res_walk
  testl %eax, %eax
  je res_walk__no
  jmp res_walk__mark⸩

/-- `res_walk__const:` (5 instructions). -/
def rwConst : Program := ⸨prog|
res_walk__const:
  movl 8(%r15,%rbx,4), %eax
  movl 16(%r15,%rax,4), %eax
  testl %eax, %eax
  je res_walk__no
  jmp res_walk__mark⸩

/-- `res_walk__proj:` (9 instructions). -/
def rwProj : Program := ⸨prog|
res_walk__proj:
  movl 8(%r15,%rbx,4), %eax
  movl 16(%r15,%rax,4), %eax
  testl %eax, %eax
  je res_walk__no
  movl 12(%r15,%rbx,4), %edi
  callq res_walk
  testl %eax, %eax
  je res_walk__no
  jmp res_walk__mark⸩

/-- `res_walk__nat:` (3 instructions). -/
def rwNat : Program := ⸨prog|
res_walk__nat:
  testl $1, 704(%r14)
  je res_walk__no
  jmp res_walk__mark⸩

/-- `res_walk__str:` (5 instructions): the mask is `2` at a string literal and `4` at a byte array literal. -/
def rwStr : Program := ⸨prog|
res_walk__str:
  movl 12(%r15,%rbx,4), %eax
  leal 2(%rax,%rax), %eax
  testl %eax, 704(%r14)
  je res_walk__no
  jmp res_walk__mark⸩

/-- `res_walk__no:` (3 instructions). -/
def rwNo : Program := ⸨prog|
res_walk__no:
  xorl %eax, %eax
  popq %rbx
  retq⸩

/-- `res_walk__yes0:` (2 instructions). -/
def rwYes0 : Program := ⸨prog|
res_walk__yes0:
  movl $1, %eax
  retq⸩

/-- `res_walk_set:` (12 instructions). -/
def rwSet : Program := ⸨prog|
res_walk_set:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  movq %rdi, %rbx
  cmpb $5, (%r15,%rbx,4)
  je res_walk__two
  cmpb $6, (%r15,%rbx,4)
  je res_walk__two
  cmpb $7, (%r15,%rbx,4)
  je res_walk__two
  movzbl (%r15,%rbx,4), %eax
  jmp res_walk__t1⸩

/-- The text of `res_walk.s`, the fourteen blocks in the file's order. -/
def rwCode : Program :=
  rwB0 ++ rwT1 ++ rwTwo ++ rwK1 ++ rwMark ++ rwLet ++ rwFvar ++ rwConst ++ rwProj ++ rwNat ++ rwStr ++ rwNo ++
    rwYes0 ++ rwSet

end ConLecheX86.F2.Prove.Kept.Fresh
