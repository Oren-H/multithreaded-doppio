import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F7.IsPropType

end ConLecheX86.Prove.F7.IsPropType

namespace ConLecheX86.Prove.F7.FormerSortLoop

end ConLecheX86.Prove.F7.FormerSortLoop

namespace ConLecheX86.Prove.F7.FamilyNeverZero

end ConLecheX86.Prove.F7.FamilyNeverZero

namespace ConLecheX86.Prove.F7.FormerNeverZero

end ConLecheX86.Prove.F7.FormerNeverZero

namespace ConLecheX86.Prove.F7.UnitLikeLoop

end ConLecheX86.Prove.F7.UnitLikeLoop

namespace ConLecheX86.Prove.F7.UnitLikeStruct

end ConLecheX86.Prove.F7.UnitLikeStruct

namespace ConLecheX86.Prove.F7.StructUnitCert

end ConLecheX86.Prove.F7.StructUnitCert

namespace ConLecheX86.Prove.F7.MajorIsProof

/-- `major_is_proof:` (26 instructions). -/
def b0 : Program := ⸨prog|
major_is_proof:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  subq $8, %rsp
  movl %edi, %ebx
  movq %rcx, %rbp
  movl 32(%rsi), %eax
  testl %eax, %eax
  je major_is_proof__fast
  movl 36(%rsi), %eax
  leaq (%rdx,%rax,8), %rax
  movl 0(%rax), %edi
  callq env_find
  testq %rax, %rax
  je major_is_proof__fast
  cmpb $5, 0(%rax)
  jne major_is_proof__fast
  movl 20(%rax), %edi
  callq env_find
  testq %rax, %rax
  je major_is_proof__fast
  cmpb $4, 0(%rax)
  jne major_is_proof__fast
  testl $131072, 0(%rax)
  jne major_is_proof__false⸩

/-- `major_is_proof__fast:` (14 instructions). -/
def b1 : Program := ⸨prog|
major_is_proof__fast:
  movl %ebx, %edi
  callq prop_pw
  cmpl $1, %eax
  je major_is_proof__false
  cmpl $2, %eax
  je major_is_proof__true
  movl %ebx, %edi
  movl $1, %esi
  movq %rbp, %rdx
  callq asks_infer
  movl %eax, %edi
  movq %rbp, %rsi
  callq is_prop_type
  jmp major_is_proof__out⸩

/-- `major_is_proof__true:` (2 instructions). -/
def b2 : Program := ⸨prog|
major_is_proof__true:
  movl $1, %eax
  jmp major_is_proof__out⸩

/-- `major_is_proof__false:` (1 instructions). -/
def b3 : Program := ⸨prog|
major_is_proof__false:
  xorl %eax, %eax⸩

/-- `major_is_proof__out:` (4 instructions). -/
def b4 : Program := ⸨prog|
major_is_proof__out:
  addq $8, %rsp
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

end ConLecheX86.Prove.F7.MajorIsProof

namespace ConLecheX86.Prove.F7.PropPw

end ConLecheX86.Prove.F7.PropPw

namespace ConLecheX86.Prove.F7.PropPwLsub

end ConLecheX86.Prove.F7.PropPwLsub
