import ConLecheX86.Hand.Flush.ZeroSideLX8Code

open Kraken.X64

open Kraken.X64.Parser
open X86WP
open ConLecheX86.Prove.Cap16.ZeroSide
open ConLecheX86.F2.Flush.ZeroSide.Side
open ConLecheX86.Hand.Flush.ZeroSideE7.Side
open ConLecheX86.Hand.Flush.ZeroSideLX.Side
open ConLecheX86.Hand.Flush.ZeroSideE8.Side
open ConLecheX86.Hand.Flush.ZeroSideLX8.Side

namespace ConLecheX86.Hand.Flush.ZeroSidePW.Side

def bLV : Program := ⸨prog|
  leaq 2490368(%r14), %rdi
  movl $147456, %esi
  callq cap_zero_words⸩

def bPW : Program := ⸨prog|
  movq 1576(%r14), %rdi
  movl $16777216, %esi
  callq cap_zero_words⸩

def b1PW : Program := ⸨prog|
  movq $0, 1560(%r14)
  movq $1, 552(%r14)
  movq $0, 576(%r14)
  movq $0, 1520(%r14)
  movq $0, 1584(%r14)
  addl $1, 532(%r14)
  jb cap_zero_side__wrap⸩

def codePW : Program := b0LXa ++ bLX ++ b0LXb ++ bE7 ++ bE7b ++ bE8 ++ bLV ++ bPW ++ b1PW ++ b2A ++ Side.b3

end ConLecheX86.Hand.Flush.ZeroSidePW.Side
