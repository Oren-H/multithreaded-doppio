import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.U5
import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.F2.Prove.F7.InstLrC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Hand.Prove.F7.ProjLazy

open ConLecheX86.F2.Prove.F7 (KView KArgs rmC)
open ConLecheX86.Prove.F7 (LiveE)

/-- The arguments of `proj_lazy`: the projected term, the structure name (a name handle of the store), the field
index, the depth. -/
structure PL where
  pe : Handle
  sn : Handle
  i : Nat
  d : Nat

/-- `proj_lazy(rdi pe, rsi sn, rdx i, rcx d)`: the four arguments by value, `sn` a name of the store, `pe` a live
expression of the stored range 0. -/
def PL.regs (σ : RState) (x : PL) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.pe ∧ t.regs.rsi.toBitVec.toNat = x.sn ∧ t.regs.rdx.toBitVec.toNat = x.i ∧
    t.regs.rcx.toBitVec.toNat = x.d ∧ (σ.store.decodeN x.sn).isSome ∧ LiveE σ.store x.pe ∧ σ.store.lbr x.pe = 0

section Contract

/-- **`proj_lazy` at rank `f`**: `projLazyOHF2`. The model names neither the knot `K` nor the rank. -/
noncomputable def plC [XHost] (W : KView) (_K : EnvV → Nat → Bool → KnotH) (L : Lim2) (npl f : Nat) :
    Contract (KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) :=
  rmC (ConLecheX86.F2.Prove.F7.KView.withEnv W) { regs := PL.regs, res := ConLecheX86.Prove.F7.resOH, need := npl }
    (fun x fe e => ConLecheX86.Hand.Model.ProjLazy.projLazyOHF2 L (ConLecheX86.F2.Prove.F7.InstLr.lrH fe) fe e x.sn x.i x.pe) f

end Contract

end ConLecheX86.Hand.Prove.F7.ProjLazy
