import ConLecheX86.Hand.Flush.ZeroSideLXCode
import ConLecheX86.Hand.Flush.ZeroSideE8Code

open Kraken.X64

open Kraken.X64.Parser
open X86WP
open ConLecheX86.Prove.Cap16.ZeroSide
open ConLecheX86.F2.Flush.ZeroSide.Side
open ConLecheX86.Hand.Flush.ZeroSideE7.Side
open ConLecheX86.Hand.Flush.ZeroSideLX.Side
open ConLecheX86.Hand.Flush.ZeroSideE8.Side

namespace ConLecheX86.Hand.Flush.ZeroSideLX8.Side

/-- The pins block `cap_zero_side__pins` with the arena limit's second word: `Side.b2` with
`movq %rax, 88(%r14); subq $3, 88(%r14)` after `movq %rax, 80(%r14)`. -/
def b2A : Program := ⸨prog|
cap_zero_side__pins:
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

/-- (Z8b): the second count word (the u64 at `S + W_LPUD + LPUD2_N`) := 0, then the side table at `S + W_LPU2`,
`C_LPU2_BYTES` bytes. -/
def bE7b : Program := ⸨prog|
  leaq 276824064(%r14), %rdi
  movq $0, 768(%rdi)
  leaq 297795584(%r14), %rdi
  movl $4194304, %esi
  callq cap_zero_words⸩

end ConLecheX86.Hand.Flush.ZeroSideLX8.Side
