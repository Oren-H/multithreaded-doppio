import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.M3c.Iface
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7.M2c
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.M2c

open_if_ns ConLecheX86.F2.Prove.F7

/-- `st_mk_const(rdi n, rsi us)`: a name handle and a level-list handle. -/
structure NU where
  n : Handle
  us : Handle

def NU.regs (σ : RState) (x : NU) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.n ∧ t.regs.rsi.toBitVec.toNat = x.us ∧ (σ.store.decodeN x.n).isSome ∧
    (σ.store.decodeLs x.us).isSome

section KForm

variable [XHost] (V : KView)

/-- **`st_mk_const(rdi n, rsi us)` in the knot form at `fuelTop`**: `mkConstH n us` (M1's intern of
`.const n us`), `rax` the handle; stack need `nd`. -/
def mkConstK (nd : Nat) : Contract (KArgs V NU) :=
  rmC V { regs := NU.regs, res := resH, need := nd } (fun x _ _ => mkConstHF2 x.n x.us) fuelTop

end KForm

end ConLecheX86.F2.Prove.F7.M2c
