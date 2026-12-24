import ConLecheX86.Hand.Flush.ZeroSideLX8Code

open Kraken.X64

open Kraken.X64.Parser
open X86WP
open ConLecheX86.Prove.Cap16.ZeroSide
open ConLecheX86.F2.Flush.ZeroSide.Side
open ConLecheX86.Hand.Flush.ZeroSideLX.Side
open ConLecheX86.Hand.Flush.ZeroSideE8.Side
open ConLecheX86.Hand.Flush.ZeroSideLX8.Side

namespace ConLecheX86.Hand.Flush.ZeroSidePW.Side

def bE7N : Program := ⸨prog|
  leaq 276824064(%r14), %rdi
  movq $0, 256(%rdi)
  movq $0, 58265664(%r14)
  movq $0, 58265672(%r14)
  leaq 281018368(%r14), %rdi
  movl $16777216, %esi
  callq cap_zero_seen⸩

def bLV : Program := ⸨prog|
  leaq 2490368(%r14), %rdi
  movl $151552, %esi
  callq cap_zero_seen⸩

def bFM : Program := ⸨prog|
  leaq 2850816(%r14), %rdi
  movl $262144, %esi
  callq cap_zero_seen⸩

def bPW : Program := ⸨prog|
  movq 1576(%r14), %rdi
  movl $16777216, %esi
  callq cap_zero_seen
  leaq 56623104(%r14), %rdi
  movl $1081344, %esi
  callq cap_zero_seen⸩

/-- The table of the states met before (`wm_run`), at the base word `S_ASK_BASE`'s value, `C_ASK_BYTES` bytes. -/
def bAsk : Program := ⸨prog|
  movq 3688(%r14), %rdi
  movl $33554432, %esi
  callq cap_zero_seen⸩

def b1PW : Program := ⸨prog|
  movq $0, 1560(%r14)
  movq $1, 552(%r14)
  movq $0, 576(%r14)
  movq $0, 1520(%r14)
  movq $0, 1584(%r14)
  addl $1, 532(%r14)
  jb cap_zero_side__wrap⸩

def b2N : Program := ⸨prog|
cap_zero_side__pins:
  movq $0, 3672(%r14)
  movq $0, 848(%r14)
  movq $0, 856(%r14)
  movq 2048(%r14), %rax
  movq %rax, 72(%r14)
  movq 2192(%r14), %rax
  movq %rax, 80(%r14)
  movq %rax, 88(%r14)
  subq $3, 88(%r14)
  addq $1, 2096(%r14)
  addq $8, %rsp
  retq⸩

def codePW : Program := b0LXa ++ bLX ++ b0LXb ++ bE7N ++ bE7b ++ bE8 ++ bLV ++ bFM ++ bPW ++ bAsk ++ b1PW ++ b2N ++ Side.b3

end ConLecheX86.Hand.Flush.ZeroSidePW.Side
