import ConLecheX86.Hand.Flush.ZeroSideLXCode
import ConLecheX86.Hand.Flush.ZeroSideE8Code

open Kraken.X64

open Kraken.X64.Parser
open X86WP
open ConLecheX86.Prove.Cap16.ZeroSide
open ConLecheX86.F2.Flush.ZeroSide.Side
open ConLecheX86.Hand.Flush.ZeroSideLX.Side
open ConLecheX86.Hand.Flush.ZeroSideE8.Side

namespace ConLecheX86.Hand.Flush.ZeroSideLX8.Side

def bE7b : Program := ⸨prog|
  leaq 276824064(%r14), %rdi
  movq $0, 768(%rdi)
  leaq 297795584(%r14), %rdi
  movl $4194304, %esi
  callq cap_zero_seen⸩

end ConLecheX86.Hand.Flush.ZeroSideLX8.Side
