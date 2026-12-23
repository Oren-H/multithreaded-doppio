import ConLecheX86.F2.Flush.ZeroSide

open Kraken.X64

open Kraken.X64.Parser
open X86WP
open ConLecheX86.Prove.Cap16.ZeroSide
open ConLecheX86.F2.Flush.ZeroSide.Side

namespace ConLecheX86.Hand.Flush.ZeroSideE7.Side

def bE7 : Program := ⸨prog|
  leaq 276824064(%r14), %rdi
  movq $0, 256(%rdi)
  leaq 281018368(%r14), %rdi
  movl $16777216, %esi
  callq cap_zero_words⸩

end ConLecheX86.Hand.Flush.ZeroSideE7.Side
