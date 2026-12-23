import ConLecheX86.Hand.Flush.ZeroSideE7Code

open Kraken.X64

open Kraken.X64.Parser
open X86WP
open ConLecheX86.Prove.Cap16.ZeroSide
open ConLecheX86.F2.Flush.ZeroSide.Side
open ConLecheX86.Hand.Flush.ZeroSideE7.Side

namespace ConLecheX86.Hand.Flush.ZeroSideE8.Side

def bE8 : Program := ⸨prog|
  leaq 37748736(%r14), %rdi
  movl $16777216, %esi
  callq cap_zero_words
  leaq 520093696(%r14), %rdi
  movl $16777216, %esi
  callq cap_zero_words⸩

end ConLecheX86.Hand.Flush.ZeroSideE8.Side
