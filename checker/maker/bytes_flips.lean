/-
bytes_flips.lean: a test of the decoder of Doppio/Bytes/Decode.lean on the executable sections of the binary.

For every instruction it changes each bit of the instruction's bytes in turn (one bit at a time) and asks the
decoder again. A change is ACCEPTED when the decoder still reads the same instruction with the same length, so that
the theorem about the section would hold of the changed section too. The test prints, for each section, how many
changes there are, how many are accepted, and the accepted ones by the place of the changed bit. An accepted change
should be a bit that a processor ignores or the other encoding of the same instruction; any other line in the output
is a fault of the decoder.

The sections: `.hand.text` against the checker's text; and `.text`, the start code against its text and then the six
routines of `checker/start/os.s` as the decoder reads them.

The test proves nothing and nothing rests on it. It is here because the decoder is trusted and a reader may want to
see how closely the theorems hold the bytes.

usage, from the top of the repository, after checker/bytes-layer.sh:

    lake env lean checker/maker/bytes_flips.lean
-/
import Lean
import Doppio.Bytes.Walk
import Doppio.Bytes.Binary.Data
import Doppio.Bytes.Binary.Symbols
import Doppio.Bytes.Binary.Texts

open Kraken.X64 Doppio.Bytes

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

/-- What the test counts in one section. -/
structure Count where
  instrs : Nat := 0
  changes : Nat := 0
  accepted : Nat := 0
  places : Std.HashMap String Nat := {}

/-- The changes of one bit of the instruction `dec` of `n` bytes at the front of `w`. -/
def Count.instr (c : Count) (w : List Nat) (dec : Decoded) (n : Nat) : Count := Id.run do
  let mut c := { c with instrs := c.instrs + 1 }
  for j in [0:n] do
    for b in [0:8] do
      c := { c with changes := c.changes + 1 }
      if decode (flipBit w j b) == some (dec, n) then
        let k := place w j b
        c := { c with accepted := c.accepted + 1, places := c.places.insert k (c.places.getD k 0 + 1) }
  return c

/-- The instructions of the text `ds` over the section `s` from the offset `o`: the offset after them. -/
def text (L : Kraken.Labels) (s : Section) (ds : Program) (o : Nat) (c : Count) : IO (Nat × Count) := do
  let mut o := o
  let mut c := c
  for d in ds do
    if let .instr i := d then
      let w := s.bytes o 15
      let some (dec, n) := decode w | throw <| IO.userError s!"offset {o}: the decoder reads no instruction"
      unless @resolve L ⟨s.at o, s.at (o + n)⟩ i == some dec do
        throw <| IO.userError s!"offset {o}: the decoder does not read the instruction of the text"
      c := c.instr w dec n
      o := o + n
  return (o, c)

/-- The instructions the decoder reads from the offset `o` to the end of the section `s`. -/
partial def rest (s : Section) (o : Nat) (c : Count) : IO (Nat × Count) := do
  if o ≥ s.size then return (o, c)
  let w := s.bytes o 15
  let some (dec, n) := decode w | throw <| IO.userError s!"offset {o}: the decoder reads no instruction"
  rest s (o + n) (c.instr w dec n)

def report (what : String) (o : Nat) (c : Count) : IO Unit := do
  IO.println s!"bytes_flips: {what}: {c.instrs} instructions, {o} bytes, {c.changes} changes of one bit"
  IO.println s!"bytes_flips: refused {c.changes - c.accepted}, accepted {c.accepted}:"
  for (k, v) in c.places.toArray.qsort (fun a b => a.1 < b.1) do
    IO.println s!"bytes_flips:   {v}\t{k}"

/-- The program that the abbreviation `c` of `Texts.lean` stands for. -/
unsafe def evalText (c : Lean.Name) : Lean.MetaM Program := do
  let some v := (← Lean.getEnv).find? c >>= (·.value?) | throwError "bytes_flips: {c} has no value"
  Lean.Meta.evalExpr Program (.const ``Program []) v

unsafe def runUnsafe : Lean.MetaM Unit := do
  let (o, c) ← text Binary.labels Binary.text (← evalText ``Binary.checkerCode) 0 {}
  report ".hand.text" o c
  let (o, c) ← text Binary.labels Binary.startText (← evalText ``Binary.startCode) 0 {}
  let (o, c) ← rest Binary.startText o c
  report ".text" o c

@[implemented_by runUnsafe] opaque run : Lean.MetaM Unit

end BytesFlips

#eval BytesFlips.run
