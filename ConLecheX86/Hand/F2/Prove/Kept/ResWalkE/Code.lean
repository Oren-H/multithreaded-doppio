import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Kept.Fresh.E

set_option maxRecDepth 8192

/-- `res_walk:` (7 instructions). -/
def e_walk : Program := ⸨prog|
res_walk:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl $1, %eax
  testl $1024, (%r15,%rdi,4)
  je res_walk__yes0
  movq %rsp, %rdx
  jmp res_walk_set⸩

/-- `res_walk__yes0:` (1 instructions). -/
def e_wyes0 : Program := ⸨prog|
res_walk__yes0:
  retq⸩

/-- `res_walk_set:` (5 instructions). -/
def e_set : Program := ⸨prog|
res_walk_set:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movzbl (%r15,%rdi,4), %ecx
  cmpl $5, %ecx
  jne res_walk_set__t0⸩

/-- `res_walk_set__two:` (5 instructions). -/
def e_two : Program := ⸨prog|
res_walk_set__two:
  pushq %rdi
  movl 4(%r15,%rdi,4), %edi
  testl $1024, (%r15,%rdi,4)
  je res_walk_set__k1
  callq res_walk_set⸩

/-- `res_walk_set__k1:` (5 instructions). -/
def e_k1 : Program := ⸨prog|
res_walk_set__k1:
  movq 0(%rsp), %rdi
  movl 8(%r15,%rdi,4), %edi
  testl $1024, (%r15,%rdi,4)
  je res_walk_set__mark
  callq res_walk_set⸩

/-- `res_walk_set__mark:` (1 instructions). -/
def e_mark : Program := ⸨prog|
res_walk_set__mark:
  popq %rdi⸩

/-- `res_walk_set__leaf:` (4 instructions, the last 2 never run). -/
def e_leaf : Program := ⸨prog|
res_walk_set__leaf:
  andb $-5, 1(%r15,%rdi,4)
  retq
  retq
  retq⸩

/-- `res_walk_set__t0:` (21 instructions). -/
def e_t0 : Program := ⸨prog|
res_walk_set__t0:
  cmpl $4, %ecx
  je res_walk_set__const
  cmpl $6, %ecx
  je res_walk_set__two
  cmpl $7, %ecx
  je res_walk_set__two
  cmpl $2, %ecx
  je res_walk_set__fvar
  cmpl $11, %ecx
  je res_walk_set__proj
  cmpl $8, %ecx
  je res_walk_set__let
  cmpl $9, %ecx
  je res_walk_set__nat
  cmpl $10, %ecx
  je res_walk_set__str
  cmpl $1, %ecx
  je res_walk_set__leaf
  cmpl $3, %ecx
  je res_walk_set__leaf
  jmp cl_exhausted⸩

/-- `res_walk_set__const:` (3 instructions). -/
def e_const : Program := ⸨prog|
res_walk_set__const:
  movl 8(%r15,%rdi,4), %ecx
  cmpl $0, 16(%r15,%rcx,4)
  jne res_walk_set__leaf⸩

/-- `res_walk_set__no:` (3 instructions). -/
def e_no : Program := ⸨prog|
res_walk_set__no:
  movq %rdx, %rsp
  xorl %eax, %eax
  retq⸩

/-- `res_walk_set__proj:` (3 instructions). -/
def e_proj : Program := ⸨prog|
res_walk_set__proj:
  movl 8(%r15,%rdi,4), %ecx
  cmpl $0, 16(%r15,%rcx,4)
  je res_walk_set__no⸩

/-- `res_walk_set__fvar:` (6 instructions). -/
def e_fvar : Program := ⸨prog|
res_walk_set__fvar:
  pushq %rdi
  movl 12(%r15,%rdi,4), %edi
  testl $1024, (%r15,%rdi,4)
  je res_walk_set__mark
  callq res_walk_set
  jmp res_walk_set__mark⸩

/-- `res_walk_set__let:` (5 instructions). -/
def e_let : Program := ⸨prog|
res_walk_set__let:
  pushq %rdi
  movl 8(%r15,%rdi,4), %edi
  testl $1024, (%r15,%rdi,4)
  je res_walk_set__l1
  callq res_walk_set⸩

/-- `res_walk_set__l1:` (5 instructions). -/
def e_l1 : Program := ⸨prog|
res_walk_set__l1:
  movq 0(%rsp), %rdi
  movl 12(%r15,%rdi,4), %edi
  testl $1024, (%r15,%rdi,4)
  je res_walk_set__l2
  callq res_walk_set⸩

/-- `res_walk_set__l2:` (6 instructions). -/
def e_l2 : Program := ⸨prog|
res_walk_set__l2:
  movq 0(%rsp), %rdi
  movl 24(%r15,%rdi,4), %edi
  testl $1024, (%r15,%rdi,4)
  je res_walk_set__mark
  callq res_walk_set
  jmp res_walk_set__mark⸩

/-- `res_walk_set__nat:` (3 instructions). -/
def e_nat : Program := ⸨prog|
res_walk_set__nat:
  testl $1, 704(%r14)
  je res_walk_set__no
  jmp res_walk_set__leaf⸩

/-- `res_walk_set__str:` (5 instructions). -/
def e_str : Program := ⸨prog|
res_walk_set__str:
  movl 12(%r15,%rdi,4), %ecx
  leal 2(%rcx,%rcx), %ecx
  testl %ecx, 704(%r14)
  je res_walk_set__no
  jmp res_walk_set__leaf⸩

/-- The file. -/
def code : Program := e_walk ++ e_wyes0 ++ e_set ++ e_two ++ e_k1 ++ e_mark ++ e_leaf ++ e_t0 ++ e_const ++ e_no ++ e_proj ++ e_fvar ++ e_let ++ e_l1 ++ e_l2 ++ e_nat ++ e_str

end ConLecheX86.F2.Prove.Kept.Fresh.E
