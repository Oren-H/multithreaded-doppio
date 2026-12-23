import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.M3a.WhnfCore
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.ReduceProjC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

section Contract

variable [XHost] (V : KView)

/-- **`reduce_proj` at rank `n`**: `reduceProjCoreH fe sn i c`. It asks nothing of the knot: `_K` is there for the
form of its neighbours. -/
def rpC (_K : EnvV → Nat → Bool → KnotH) (n : Nat) : Contract (KArgs V RPArgs) :=
  rmC V { regs := RPArgs.regs, res := resOH } (fun x fe _ => reduceProjCoreHF2 fe x.sn x.i x.c) n

end Contract

end ConLecheX86.F2.Prove.F7
