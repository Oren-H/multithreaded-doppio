/-
bytes_flips.lean: a test of the decoder of Leap/Bytes/Decode.lean on the code section of the binary of record.

For every instruction of the text it changes each bit of the instruction's bytes in turn (one bit at a time) and
asks the decoder again. A change is ACCEPTED when the decoder still reads the same instruction with the same
length, so that the theorem `Leap.Bytes.text_is_code` would hold of the changed section too. The test prints how
many changes there are, how many are accepted, and the accepted ones by the place of the changed bit. An accepted
change should be a bit that a processor ignores or the other encoding of the same instruction; any other line in
the output is a fault of the decoder.

The test proves nothing and nothing rests on it. It is here because the decoder is trusted and a reader may want to
see how closely the theorem holds the bytes.

usage, from the top of the repository, after `lake build Leap.Bytes`:

    lake env lean checker/maker/bytes_flips.lean
-/
import Leap.Asm
import Leap.Bytes.Walk
import Leap.Bytes.Labels
import Leap.Bytes.Binary.Text

open Leap.Bytes

namespace BytesFlips

def flipBit (bs : List Nat) (j b : Nat) : List Nat :=
  bs.mapIdx fun k x => if k == j then x ^^^ (1 <<< b) else x

/-- The place of bit `b` of byte `j` in the instruction at the front of `w`. -/
def place (w : List Nat) (j b : Nat) : String := Id.run do
  let a := w.toArray
  let mut i := 0
  if a[i]! == 0x66 then
    if j == i then return "the prefix 66"
    i := i + 1
  if 0x40 ≤ a[i]! && a[i]! < 0x50 then
    if j == i then return s!"REX.{["B", "X", "R", "W"].getD b "(high bits)"}"
    i := i + 1
  let mut two := false
  if a[i]! == 0x0f then
    if j == i then return "the opcode escape 0F"
    i := i + 1
    two := true
  if j == i then return s!"bit {b} of the opcode"
  let op := a[i]!
  i := i + 1
  if j == i then
    if two && 0x90 ≤ op && op < 0xa0 && 3 ≤ b && b < 6 then return "the register field of ModRM of a setcc"
    return s!"bit {b} of ModRM"
  if j == i + 1 && a[i]! / 64 != 3 && a[i]! % 8 == 4 then
    if 6 ≤ b && a[i + 1]! / 8 % 8 == 4 then return "the scale of a SIB byte with no index"
    return s!"bit {b} of SIB"
  return "a displacement or an immediate"

def run : IO Unit := do
  let L := Binary.labels
  let s := Binary.text
  let mut o := 0
  let mut instrs := 0
  let mut changes := 0
  let mut accepted := 0
  let mut places : Std.HashMap String Nat := {}
  for d in ConLecheX86.Text.Version5.code do
    if let .instr i := d then
      let w := s.bytes o 15
      let some (dec, n) := decode w | throw <| IO.userError s!"offset {o}: the decoder reads no instruction"
      unless @resolve L ⟨s.at o, s.at (o + n)⟩ i == some dec do
        throw <| IO.userError s!"offset {o}: the decoder does not read the instruction of the text"
      instrs := instrs + 1
      for j in [0:n] do
        for b in [0:8] do
          changes := changes + 1
          if decode (flipBit w j b) == some (dec, n) then
            accepted := accepted + 1
            let k := place w j b
            places := places.insert k (places.getD k 0 + 1)
      o := o + n
  IO.println s!"bytes_flips: {instrs} instructions, {o} bytes, {changes} changes of one bit"
  IO.println s!"bytes_flips: refused {changes - accepted}, accepted {accepted}:"
  for (k, v) in places.toArray.qsort (fun a b => a.1 < b.1) do
    IO.println s!"bytes_flips:   {v}\t{k}"

end BytesFlips

#eval BytesFlips.run
