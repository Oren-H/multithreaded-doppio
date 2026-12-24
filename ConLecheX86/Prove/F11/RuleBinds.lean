import ConLecheX86.Prove.F11.Records
import ConLecheX86.Prove.Lvl.Zeroness

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.RuleBinds

open ConLecheX86.Prove.Lvl.Zeroness (split8 any_of)

def b0 : Program := ⸨prog|
ib_rule_binds:
  subq $8, %rsp
  addq %rsi, %rdi
  movl %edx, %esi
  callq ib_strip_lams_body
  addq $8, %rsp
  testl %eax, %eax
  je cl_reject
  retq⸩

def code : Program := b0

variable [XHost]

end ConLecheX86.Prove.F11.RuleBinds
