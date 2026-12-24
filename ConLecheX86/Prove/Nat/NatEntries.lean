import ConLecheX86.Prove.Nat.NatNode

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Nat.Node

variable [XHost]

/-- Non-empty ASCII digits (bytes 48..57). -/
def Digits (ds : List UInt8) : Prop := ds ≠ [] ∧ ∀ d ∈ ds, 48 ≤ d.toNat ∧ d.toNat ≤ 57

end ConLecheX86.Prove.Nat.Node
