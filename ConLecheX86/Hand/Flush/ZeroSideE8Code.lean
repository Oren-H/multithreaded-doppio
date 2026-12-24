import ConLecheX86.F2.Flush.ZeroSide

open Kraken.X64

open Kraken.X64.Parser
open X86WP
open ConLecheX86.Prove.Cap16.ZeroSide
open ConLecheX86.F2.Flush.ZeroSide.Side

namespace ConLecheX86.Hand.Flush.ZeroSideE8.Side

def bE8 : Program := ⸨prog|
  leaq 37748736(%r14), %rdi
  movl $16777216, %esi
  callq cap_zero_seen
  leaq 520093696(%r14), %rdi
  movl $16777216, %esi
  callq cap_zero_seen⸩

end ConLecheX86.Hand.Flush.ZeroSideE8.Side
