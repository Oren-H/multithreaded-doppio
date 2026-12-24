import ConLecheX86.Prove.F9.PinsC.Iface

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.Walk (MemoOK)

namespace ConLecheX86.Prove.F9.PinsC

/-- The memo kind of `subst_const_all`. -/
abbrev kSall : Nat := 15

variable [XHost]

end ConLecheX86.Prove.F9.PinsC
