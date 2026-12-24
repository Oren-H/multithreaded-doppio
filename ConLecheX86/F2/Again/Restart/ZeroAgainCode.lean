import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Again.Restart

def zaCode : Program := ⸨prog|
cap_zero_again:
  subq $8, %rsp
  callq cap_zero_seen
  leaq 56098816(%r14), %rdi
  movl $524288, %esi
  callq cap_zero_seen
  addq $8, %rsp
  movabsq $6979325952, %rdi
  addq %r14, %rdi
  movl $134217728, %esi
  jmp cap_zero_seen⸩

end ConLecheX86.F2.Again.Restart
