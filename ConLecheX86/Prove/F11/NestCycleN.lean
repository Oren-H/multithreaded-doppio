import ConLecheX86.Prove.F11.NestC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Nest

open ConLecheX86.Prove.F11

variable [XHost]

variable (T : TierI)

/-- The stack need of each of the seven (`P` pos, `D` fields, `S` ctors, `F` frame, `N` cont_new, `K` cont_key,
`C` cont). -/
structure CycleNd where
  nP : Nat
  nD : Nat
  nS : Nat
  nF : Nat
  nN : Nat
  nK : Nat
  nC : Nat

end ConLecheX86.Prove.F11.Nest
