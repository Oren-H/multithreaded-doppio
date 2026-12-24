import ConLecheX86.Prove.F11.Iota.Contracts
import ConLecheX86.Prove.F11.View
import ConLecheX86.Prove.F11.TierKeep
import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.Store.Acc
import ConLecheX86.M3a.RedBase
import X86WP.Heap.Store
import X86WP.Mech.Contract

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Iota.PartsOf

variable [XHost] (T : TierI)

/-- `lift_loose(rdi e, rsi n, rdx c)`'s arguments. -/
structure LLA where
  e : Handle
  n : Nat
  c : Nat

/-- `ib_drop_vars(rdi n, rsi e)`'s arguments. -/
structure DVA where
  n : Nat
  e : Handle

end ConLecheX86.Prove.F11.Iota.PartsOf
