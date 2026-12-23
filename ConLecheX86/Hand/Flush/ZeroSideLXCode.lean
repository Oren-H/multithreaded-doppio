import ConLecheX86.Hand.Flush.ZeroSideE7Code

open Kraken.X64

open Kraken.X64.Parser
open X86WP
open ConLecheX86.Prove.Cap16.ZeroSide
open ConLecheX86.F2.Flush.ZeroSide.Side
open ConLecheX86.Hand.Flush.ZeroSideE7.Side

namespace ConLecheX86.Hand.Flush.ZeroSideLX.Side

def b0LXa : Program := ⸨prog|
cap_zero_side:
  subq $8, %rsp
  movq 880(%r14), %rdi
  movq 560(%r14), %rsi
  shrq $3, %rsi
  addq $1, %rsi
  shlq $3, %rsi
  callq cap_zero_words
  movq 888(%r14), %rdi
  movq 2152(%r14), %rsi
  shlq $5, %rsi
  callq cap_zero_words
  movq 896(%r14), %rdi
  movq 592(%r14), %rsi
  shrq $5, %rsi
  addq $1, %rsi
  shlq $5, %rsi
  callq cap_zero_words
  movq 904(%r14), %rdi
  movq 608(%r14), %rsi
  shrq $4, %rsi
  addq $1, %rsi
  shlq $4, %rsi
  callq cap_zero_words
  movq 912(%r14), %rdi
  movq 624(%r14), %rsi
  shrq $4, %rsi
  addq $1, %rsi
  shlq $4, %rsi
  callq cap_zero_words
  movq 920(%r14), %rdi
  movq 640(%r14), %rsi
  shrq $4, %rsi
  addq $1, %rsi
  shlq $4, %rsi
  callq cap_zero_words
  movq 1480(%r14), %rdi
  movq 656(%r14), %rsi
  shrq $5, %rsi
  addq $1, %rsi
  shlq $5, %rsi
  callq cap_zero_words
  movq 1488(%r14), %rdi
  movl $67108864, %esi
  callq cap_zero_words⸩

/-- (ZL): the level memo's area, at the base word's value, `C_LX_BYTES` bytes. -/
def bLX : Program := ⸨prog|
  movq 3632(%r14), %rdi
  movl $33554432, %esi
  callq cap_zero_words⸩

def b0LXb : Program := ⸨prog|
  movq 1496(%r14), %rdi
  movq 1504(%r14), %rsi
  addq $8, %rsi
  callq cap_zero_words
  movq 1536(%r14), %rdi
  movq 1544(%r14), %rsi
  addq $8, %rsi
  callq cap_zero_words⸩

end ConLecheX86.Hand.Flush.ZeroSideLX.Side
