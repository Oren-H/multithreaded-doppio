import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.IotaBCallees

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.IotaB
open_if_ns ConLecheX86.Prove.F7.IotaB
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open_if_ns ConLecheX86.F2.Prove.F7

/-! ## Arguments -/

section Sigs

variable [XHost]

end Sigs

/-! ## The knot form with one more entry clause on the ghost (`rmCA`) and its call rule -/

section RmCA

variable (V : KView) [XHost]

end RmCA

/-! ## The callees' contracts -/

section Callees

variable (V : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

/-- **`inst_list`** in the knot form at `fuelTop`: `instListH e vs d`, `vs` the cells reversed. -/
def instListK (nd : Nat) : Contract (KArgs V ConLecheX86.Prove.F7.IotaB.RangeA) :=
  rmC V (ConLecheX86.Prove.F7.IotaB.rangeSig nd) (fun x _ _ => instListHF2 x.e (hs x.vs).reverse x.d) fuelTop

/-- **`defeq_list`** at rank `n`: `defEqListH fe e (K fe n e) d as bs`. -/
def defeqListK (n : Nat) : Contract (KArgs V ConLecheX86.Prove.F7.IotaB.PairA) :=
  rmC V ConLecheX86.Prove.F7.IotaB.pairSig (fun x fe e => defEqListH fe e (K fe n e) x.d (hs x.as) (hs x.bs)) n

end Callees

section CalleesEnv

variable (W : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

end CalleesEnv

end ConLecheX86.F2.Prove.F7.IotaB
