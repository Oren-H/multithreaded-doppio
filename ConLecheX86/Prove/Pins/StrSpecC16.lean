import ConLecheX86.Prove.Pins.StrSpec
import ConLecheX86.Prove.F1.PsStrC16

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PsStr (clsBytes)
open ConLecheX86.Prove.F1.PsStrC16 (clsAddr)

namespace ConLecheX86.Prove.Pins.StrC16

/-- The ghost values of a call: `Str.Args` and STRBUF's size `cap` (the word at `S + 2176`). -/
structure Args extends ConLecheX86.Prove.Pins.Str.Args where
  cap : Nat

/-- The string at the cursor as M6 reads it: `Str.StrAt`. -/
def StrAt (x : Args) (rax rdx : BitVec 64) : Prop := ConLecheX86.Prove.Pins.Str.StrAt x.toArgs rax rdx

variable [X86WP.XHost]

def cells (x : Args) (w0 w1 : BitVec 64) (buf : List (BitVec 8)) : SepProp :=
  (x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((x.S + 1616#64) ↦₆₄ᵣ x.base) ∗
    ((x.S + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗ ((x.S + 864#64) ↦₆₄* [w0, w1]) ∗ (x.base ↦ₛ buf)

def pnStrC : Contract Args where
  pre x _ := cells x x.w0 x.w1 x.buf
  args x t := t.regs.rdi.toBitVec = x.p ∧ t.regs.r14.toBitVec = x.S ∧ LineInv x.L ∧ x.buf.length = x.cap ∧
    x.cap ≤ 2 ^ 28 ∧ 0 < x.cap
  post x _ s := cells x (x.p + 1#64) s.regs.rax.toBitVec x.buf
  res x _ s := StrAt x s.regs.rax.toBitVec s.regs.rdx.toBitVec
  ends _ t a s := GiveUpAt t a s
  acc x _ := X86WP.RdOK x.p x.L.length ∧ X86WP.RdOK clsAddr 512 ∧ X86WP.RdOK (x.S + 1616#64) 8 ∧
    X86WP.WrOK (x.S + 864#64) 16 ∧ X86WP.WrOK x.base x.cap ∧ X86WP.RdOK (x.S + 2176#64) 8

end ConLecheX86.Prove.Pins.StrC16
