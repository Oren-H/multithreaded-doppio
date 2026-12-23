import ConLecheX86.Prove.F1.Line
import ConLecheX86.Prove.F1.PsStrSpec
import ConLecheX86.Prove.F1.ValBase

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.F1.PsStrC16

open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PsStr

/-- The ghost values of a call: the cursor and the bytes from it on, the slot and its two old words, `S`, the
base of STRBUF and its bytes, and STRBUF's size `cap` (the state word `S_STRBUF_BYTES` at `S + 2176`). -/
structure StrArgs where
  p : BitVec 64
  L : List (BitVec 8)
  sl : BitVec 64
  w0 : BitVec 64
  w1 : BitVec 64
  S : BitVec 64
  base : BitVec 64
  buf : List (BitVec 8)
  cap : Nat

/-- What a return gives in the registers: con-leche's `parseStringRest` of the line reads the string `str` and
leaves the line after `n` bytes (no LF among them), `rdx = p + n`, `rax` the UTF-8 size of `str`. -/
def StrOut (x : StrArgs) (rax rdx : BitVec 64) (n : Nat) (str : String) : Prop :=
  ConLeche.Json.parseStringRest (line x.L) = some (str, (line x.L).drop n) ∧ n ≤ x.L.length ∧
    0x0A#8 ∉ x.L.take n ∧ rdx = x.p + BitVec.ofNat 64 n ∧ rax = BitVec.ofNat 64 str.utf8ByteSize

def StrWhere (x : StrArgs) (n : Nat) (str : String) (ptr : BitVec 64) (buf' : List (BitVec 8)) : Prop :=
  (ptr = x.p ∧ buf' = x.buf ∧ n = str.utf8ByteSize + 1 ∧ 0x5C#8 ∉ x.L.take n ∧
    bytesU (x.L.take str.utf8ByteSize) = str.toUTF8.toList) ∨
  (ptr = x.base ∧ buf'.length = x.cap ∧ bytesU (buf'.take str.utf8ByteSize) = str.toUTF8.toList ∧
    buf'.drop str.utf8ByteSize = x.buf.drop str.utf8ByteSize)

/-- The pure fact of a return: the string read and where its bytes are. -/
def StrRes (x : StrArgs) (rax rdx ptr : BitVec 64) (buf' : List (BitVec 8)) : Prop :=
  ∃ n str, StrOut x rax rdx n str ∧ StrWhere x n str ptr buf'

variable [XHost]

/-- The address of the table `ps_str__cls` (a label of the text's `.rodata`), as `leaq ps_str__cls(%rip)`
computes it. -/
abbrev clsAddr : BitVec 64 := (Kraken.Labels.label! "ps_str__cls").toBitVec

/-- The contract. STRBUF is `cap` bytes, `cap` read from the word at `S + 2176` (lent read-only, like the base at
`S + 1616`); `cap ≤ 2^28` covers both layouts (C_STRBUF = 2^28, C_STRBUF_SM = 2^25). -/
def psStrC : Contract StrArgs where
  pre x _ := (x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((x.S + 1616#64) ↦₆₄ᵣ x.base) ∗
    ((x.S + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗ (x.sl ↦₆₄* [x.w0, x.w1]) ∗ (x.base ↦ₛ x.buf)
  args x t := t.regs.rdi.toBitVec = x.p ∧ t.regs.rsi.toBitVec = x.sl ∧ t.regs.r14.toBitVec = x.S ∧
    LineInv x.L ∧ x.buf.length = x.cap ∧ x.cap ≤ 2 ^ 28
  post x _ s := ∃∗ ptr : BitVec 64, ∃∗ buf' : List (BitVec 8),
    ⌜StrRes x s.regs.rax.toBitVec s.regs.rdx.toBitVec ptr buf'⌝ ∗
    ((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((x.S + 1616#64) ↦₆₄ᵣ x.base) ∗
      ((x.S + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗ (x.sl ↦₆₄* [ptr, s.regs.rax.toBitVec]) ∗ (x.base ↦ₛ buf'))
  res x _ s := ∃ n str, StrOut x s.regs.rax.toBitVec s.regs.rdx.toBitVec n str
  ends _ t a s := GiveUpAt t a s
  acc x _ := X86WP.RdOK x.p x.L.length ∧ X86WP.RdOK clsAddr 512 ∧ X86WP.RdOK (x.S + 1616#64) 8 ∧
    X86WP.WrOK x.sl 16 ∧ X86WP.WrOK x.base x.cap ∧ X86WP.RdOK (x.S + 2176#64) 8

end ConLecheX86.Prove.F1.PsStrC16
