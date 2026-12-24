import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.Store.GenView
import ConLecheX86.M3a.RedBase
import ConLecheX86.M4b.Shim
import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.Prove.F11.G0.Contracts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Pins

/-! ## `ib_name_nodup` -/

export ConLecheX86.Prove.F11.G0 (NArgs StackMem nameNodupC)

variable (V : KView) [XHost]

/-! ## The reserved names' H slots -/

/-- The handle in slot `j` of the H area. -/
abbrev hslot (hs : List (BitVec 32)) (j : Nat) : Nat := (hs.getD j 0#32).toNat

end ConLecheX86.Prove.F11.Pins
