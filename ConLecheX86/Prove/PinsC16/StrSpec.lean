import ConLecheX86.Prove.Pins.StrSpec
import ConLecheX86.Prove.Pins.StrSpecC16

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsStr

namespace ConLecheX86.Prove.PinsC16.Str

export ConLecheX86.Prove.Pins.StrC16 (Args StrAt cells pnStrC)

end ConLecheX86.Prove.PinsC16.Str

namespace ConLecheX86.Prove.PinsC16.SArr
open ConLecheX86.Prove.PinsC16.Str

variable [X86WP.XHost]

def pnSArrC : Contract Str.Args where
  pre x _ := Str.cells x x.w0 x.w1 x.buf
  args x t := pnStrC.args x t
  post x _ _ := ∃∗ w0' : BitVec 64, ∃∗ w1' : BitVec 64, Str.cells x w0' w1' x.buf
  res x _ s := ∃ n, n ≤ (line x.L).length ∧ s.regs.rax.toBitVec = x.p + BitVec.ofNat 64 n
  ends _ t a s := GiveUpAt t a s
  acc x t := pnStrC.acc x t

end ConLecheX86.Prove.PinsC16.SArr
