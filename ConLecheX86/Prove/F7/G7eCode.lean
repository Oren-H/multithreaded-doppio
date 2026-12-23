import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F7.PropIrrel

end ConLecheX86.Prove.F7.PropIrrel

namespace ConLecheX86.Prove.F7.ProofIrrel

end ConLecheX86.Prove.F7.ProofIrrel

namespace ConLecheX86.Prove.F7.StuckIrrel

/-- `stuck_irrel:` (40 instructions). -/
def b0 : Program := ⸨prog|
stuck_irrel:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  movl %edi, %ebx
  movl %esi, %ebp
  movq %rdx, %r12
  callq rec_eta_cert
  testl %eax, %eax
  jne stuck_irrel__true
  movl %ebp, %edi
  movl %ebx, %esi
  movq %r12, %rdx
  callq rec_eta_cert
  testl %eax, %eax
  jne stuck_irrel__true
  movl %ebx, %edi
  movl %ebp, %esi
  movq %r12, %rdx
  callq struct_eta_cert
  testl %eax, %eax
  jne stuck_irrel__true
  movl %ebp, %edi
  movl %ebx, %esi
  movq %r12, %rdx
  callq struct_eta_cert
  testl %eax, %eax
  jne stuck_irrel__true
  movl %ebx, %edi
  movl %ebp, %esi
  movq %r12, %rdx
  callq struct_unit_cert
  testl %eax, %eax
  jne stuck_irrel__true
  movl %ebx, %edi
  movl %ebp, %esi
  movq %r12, %rdx
  callq proof_irrel
  jmp stuck_irrel__ret⸩

/-- `stuck_irrel__true:` (1 instructions). -/
def b1 : Program := ⸨prog|
stuck_irrel__true:
  movl $1, %eax⸩

/-- `stuck_irrel__ret:` (4 instructions). -/
def b2 : Program := ⸨prog|
stuck_irrel__ret:
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2

end ConLecheX86.Prove.F7.StuckIrrel

namespace ConLecheX86.Prove.F7.DefeqStuck

end ConLecheX86.Prove.F7.DefeqStuck

namespace ConLecheX86.Prove.F7.Defeq

end ConLecheX86.Prove.F7.Defeq

namespace ConLecheX86.Prove.F7.DefeqE

end ConLecheX86.Prove.F7.DefeqE

namespace ConLecheX86.Prove.F7.DefeqBody

end ConLecheX86.Prove.F7.DefeqBody

namespace ConLecheX86.Prove.F7.DefeqLazy

end ConLecheX86.Prove.F7.DefeqLazy

namespace ConLecheX86.Prove.F7.DefeqCtorTarget

end ConLecheX86.Prove.F7.DefeqCtorTarget

namespace ConLecheX86.Prove.F7.DefeqCtorAgainst

end ConLecheX86.Prove.F7.DefeqCtorAgainst
