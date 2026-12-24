import ConLecheX86.Prove.F1.Line
import ConLecheX86.Prove.F1.PsStrSpec
import ConLecheX86.Prove.F1.ValBase

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.F1.PsStr

open ConLecheX86.Prove.F1

def b1 : Program := ⸨prog|
ps_str__fnext:
  addq $1, %rdx⸩

def b2 : Program := ⸨prog|
ps_str__fast:
  movzbl (%rdx), %eax
  movzbl (%r8,%rax), %ecx
  testl %ecx, %ecx
  je ps_str__fnext
  cmpl $1, %ecx
  jne ps_str__fother
  movq %rdx, %rax
  subq %rdi, %rax
  movq %rdi, (%rsi)
  movq %rax, 8(%rsi)
  addq $1, %rdx
  retq⸩

def b3 : Program := ⸨prog|
ps_str__fother:
  cmpl $4, %ecx
  je ps_str__utf8
  cmpl $2, %ecx
  jne cl_exhausted
  movq 1616(%r14), %r10
  xorl %r9d, %r9d
  movl $1, %r11d
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq $268435456, %rcx
  ja cl_exhausted
  movq %rdi, %rcx
  jmp ps_str__ctest⸩

/-- The ghost values of a call: the cursor and the bytes from it on, the slot and its two old words, `S`, the
base of STRBUF and its bytes. -/
structure StrArgs where
  p : BitVec 64
  L : List (BitVec 8)
  sl : BitVec 64
  w0 : BitVec 64
  w1 : BitVec 64
  S : BitVec 64
  base : BitVec 64
  buf : List (BitVec 8)

/-- What a return gives in the registers: con-leche's `parseStringRest` of the line reads the string `str` and
leaves the line after `n` bytes (no LF among them), `rdx = p + n`, `rax` the UTF-8 size of `str`. -/
def StrOut (x : StrArgs) (rax rdx : BitVec 64) (n : Nat) (str : String) : Prop :=
  ConLeche.Json.parseStringRest (line x.L) = some (str, (line x.L).drop n) ∧ n ≤ x.L.length ∧
    0x0A#8 ∉ x.L.take n ∧ rdx = x.p + BitVec.ofNat 64 n ∧ rax = BitVec.ofNat 64 str.utf8ByteSize

variable [XHost]

/-- The address of the table `ps_str__cls` (a label of the text's `.rodata`), as `leaq ps_str__cls(%rip)`
computes it. -/
abbrev clsAddr : BitVec 64 := (Kraken.Labels.label! "ps_str__cls").toBitVec

end ConLecheX86.Prove.F1.PsStr
