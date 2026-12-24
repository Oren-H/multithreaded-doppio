import Kraken.X64.Parser
import X86WP.Policy
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesLater

/-- `names_replay:` -/
def c_rp : Program := ⸨prog|
names_replay:
  pushq %rbx
  pushq %r12
  subq $8, %rsp
  leaq 276824064(%r14), %rbx
  xorl %r12d, %r12d⸩

/-- `names_replay__loop:` -/
def c_rp_loop : Program := ⸨prog|
names_replay__loop:
  cmpq 58265664(%r14), %r12
  jae names_replay__done
  movl 58720320(%r14,%r12,4), %edi
  callq lpu_go_set
  testq %rax, %rax
  jns names_replay__next
  movl 58720320(%r14,%r12,4), %edi
  callq lpu2_go⸩

/-- `names_replay__next:` -/
def c_rp_next : Program := ⸨prog|
names_replay__next:
  addq $1, %r12
  jmp names_replay__loop⸩

/-- `names_replay__done:` -/
def c_rp_done : Program := ⸨prog|
names_replay__done:
  movq $0, 58265664(%r14)
  movq $0, 58265672(%r14)
  addq $8, %rsp
  popq %r12
  popq %rbx
  retq⸩

/-- `names_replay`, the whole routine. -/
def replayCode : Program := c_rp ++ c_rp_loop ++ c_rp_next ++ c_rp_done

end ConLecheX86.Hand.F2.Prove.Kept.NamesLater
