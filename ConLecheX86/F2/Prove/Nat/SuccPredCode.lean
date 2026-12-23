import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Nat.SuccPred

/-- `nat_succ:` (10 instructions). -/
def s0 : Program := ⸨prog|
nat_succ:
  testl $2048, (%r15,%rdi,4)
  jne nat_succ__big
  movq 8(%r15,%rdi,4), %rax
  addq $1, %rax
  jb nat_succ__big
  subq $8, %rsp
  movq %rax, %rdi
  callq st_mk_natlit
  addq $8, %rsp
  retq⸩

/-- `nat_succ__big:` (18 instructions). -/
def s1 : Program := ⸨prog|
nat_succ__big:
  pushq $1
  callq nat_view
  movq %rax, %rdi
  movq %rdx, %rsi
  movq %rsp, %rdx
  movl $1, %ecx
  movq 712(%r14), %r8
  movq 720(%r14), %r9
  callq pilot_nat_add
  cmpq $-1, %rax
  je nat_succ__exhausted
  cmpq $16777216, %rax
  ja nat_succ__reject
  movq 712(%r14), %rdi
  movq %rax, %rsi
  callq nat_make
  addq $8, %rsp
  retq⸩

/-- `nat_succ__reject:` (1 instructions). -/
def s2 : Program := ⸨prog|
nat_succ__reject:
  jmp cl_reject⸩

/-- `nat_succ__exhausted:` (1 instructions). -/
def s3 : Program := ⸨prog|
nat_succ__exhausted:
  jmp cl_exhausted⸩

/-- `nat_pred:` (9 instructions). -/
def p0 : Program := ⸨prog|
nat_pred:
  testl $2048, (%r15,%rdi,4)
  jne nat_pred__big
  movq 8(%r15,%rdi,4), %rax
  decq %rax
  subq $8, %rsp
  movq %rax, %rdi
  callq st_mk_natlit
  addq $8, %rsp
  retq⸩

/-- `nat_pred__big:` (16 instructions). -/
def p1 : Program := ⸨prog|
nat_pred__big:
  pushq $1
  callq nat_view
  movq %rax, %rdi
  movq %rdx, %rsi
  movq %rsp, %rdx
  movl $1, %ecx
  movq 712(%r14), %r8
  movq 720(%r14), %r9
  callq nat_sub
  cmpq $-1, %rax
  je nat_pred__exhausted
  movq 712(%r14), %rdi
  movq %rax, %rsi
  callq nat_make
  addq $8, %rsp
  retq⸩

/-- `nat_pred__exhausted:` (1 instructions). -/
def p2 : Program := ⸨prog|
nat_pred__exhausted:
  jmp cl_exhausted⸩

def code : Program := s0 ++ s1 ++ s2 ++ s3 ++ p0 ++ p1 ++ p2

/-- The blocks are the reader's reading of the pinned text (the whole file: both functions). -/
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.nat_succ := by rfl

end ConLecheX86.F2.Prove.Nat.SuccPred
