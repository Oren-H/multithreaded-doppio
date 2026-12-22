import ConLecheX86.M6.PinsScan

namespace ConLecheX86.Hand.PinTie

open ConLeche ConLecheX86.Model ConLecheX86.Model.Pins

/-- The 8-byte little-endian form of a length. -/
def le8 (n : Nat) : List UInt8 := (List.range 8).map fun k => UInt8.ofNat (n / 256 ^ k)

/-- The little-endian value of a byte list. -/
def leNat : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leNat bs

/-- `scanDump`'s body on the bytes of one slice. -/
def scanDumpL (bs : List UInt8) : Option PDump := do
  let ls ← splitLines bs
  match ls with
  | l0 :: l1 :: ls =>
    if l0 != lit "\x7b" then none
    if l1 != lit "\"format\":\"con-leche-natop-pins/4\"," then none
    let (tc, ls) ← rdHeader none ls
    let tc ← tc
    let ops ← rdOps (ls.length + 1) ls
    pure ⟨tc, ops⟩
  | _ => none

/-- One variant from the bytes of its slice. -/
def variantL (bs : List UInt8) : Option NatOpPinSet := do setE (← scanDumpL bs)

theorem variantE_eq (buf : ByteArray) (lo len : Nat) :
    variantE buf lo len = variantL (buf.extract lo (lo + len)).toList := rfl

/-- A pin buffer of five slices, each after its 8-byte little-endian length. -/
def buf5 (d0 d1 d2 d3 d4 : List UInt8) : List UInt8 :=
  le8 d0.length ++ d0 ++ le8 d1.length ++ d1 ++ le8 d2.length ++ d2 ++ le8 d3.length ++ d3 ++ le8 d4.length ++ d4

end ConLecheX86.Hand.PinTie
