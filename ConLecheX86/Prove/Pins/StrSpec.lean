import ConLecheX86.Prove.F1.PsStr
import ConLecheX86.M6.Pins

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsStr

namespace ConLecheX86.Prove.Pins.Str

/-- The ghost values of a call. -/
structure Args where
  p : BitVec 64
  L : List (BitVec 8)
  S : BitVec 64
  w0 : BitVec 64
  w1 : BitVec 64
  base : BitVec 64
  buf : List (BitVec 8)

/-- The string at the cursor as M6 reads it (`rdStr` on the rest of the line), where it ends, its bytes. -/
def StrAt (x : Args) (rax rdx : BitVec 64) : Prop :=
  ∃ n str, ConLecheX86.Model.Pins.rdStr (line x.L) = some (str, (line x.L).drop n) ∧ n ≤ x.L.length ∧
    0x0A#8 ∉ x.L.take n ∧ rdx = x.p + BitVec.ofNat 64 n ∧ rax = BitVec.ofNat 64 str.utf8ByteSize ∧
    bytesU ((x.L.drop 1).take str.utf8ByteSize) = str.toUTF8.toList

variable [X86WP.XHost]

end ConLecheX86.Prove.Pins.Str

namespace ConLecheX86.Prove.Pins.SArr

open ConLecheX86.Prove.Pins.Str

variable [X86WP.XHost]

end ConLecheX86.Prove.Pins.SArr
