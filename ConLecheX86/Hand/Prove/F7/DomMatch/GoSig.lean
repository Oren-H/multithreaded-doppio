import ConLecheX86.Hand.Prove.F7.DomMatch.Sig

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-- The registers of a direct call of `dom_match_go` at cursor `0`: `e` in `rdi`, `t` in `rsi`, the cursor `0` in
`rdx`, the range's top in `r10` and its length `k ≥ 1` in `r11`; `e`, `t` and every entry of the range decode. -/
def DMA.goRegs (σ : RState) (x : DMA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.e ∧ t.regs.rsi.toBitVec.toNat = x.t ∧ t.regs.rdx.toBitVec.toNat = 0 ∧
    t.regs.r10.toBitVec = x.top ∧ t.regs.r11.toBitVec.toNat = x.cs.length ∧ 1 ≤ x.cs.length ∧
    4 * x.cs.length ≤ x.top.toNat ∧ (σ.store.decodeE x.e).isSome ∧ (σ.store.decodeE x.t).isSome ∧
    ∀ v ∈ x.cs, (σ.store.decodeE v.toNat).isSome

section Form

variable [XHost] (V : KView)

/-- **A direct call of `dom_match_go` at cursor `0` in the knot form** (`fuelTop`; need `nd`): `domMatchCallH e
args t`, a read of the store, with the one-sided result `resHit`. -/
def domMatchGoK (nd : Nat) : Contract (KArgs V DMA) :=
  rmC V { regs := DMA.goRegs, res := resHit, xcells := DMA.xcells, xacc := DMA.xacc, need := nd }
    (fun x _ _ => domMatchCallH x.e x.args x.t) fuelTop

end Form

end ConLecheX86.F2.Prove.F7
