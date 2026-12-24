import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.InstLrC
import ConLecheX86.F2.Prove.F7.AsksK
import ConLecheX86.Hand.Prove.F7.ConstInstC
import ConLecheX86.Hand.Prove.F7.ProjLazySeenC

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.Hand.Prove.F7.AsksC

variable (V : ConLecheX86.F2.Prove.F7.KView) [XHost]

def asksSeenK (ns : Nat) : Contract (ConLecheX86.F2.Prove.F7.KArgs V Handle) :=
  ConLecheX86.F2.Prove.F7.rmC V
    { regs := ConLecheX86.Prove.F7.Whnf.eRegs,
      res := fun a _ s => s.regs.rax.toBitVec.toNat = a ∧ a < 2 ^ 32,
      need := ns }
    (fun h _ _ => ConLecheX86.Hand.Model.ProjLazy.askSeenH h) ConLecheX86.Prove.F7.fuelTop

def asksConstInstK : Contract (ConLecheX86.F2.Prove.F7.KArgs V ConLecheX86.Hand.Prove.F7.ConstInst.CI) :=
  ConLecheX86.F2.Prove.F7.rmC V { regs := ConLecheX86.Hand.Prove.F7.ConstInst.CI.regs, res := ConLecheX86.Prove.F7.resH, need := 80 }
    (fun x fe _ => asks (ConLecheX86.Hand.Model.ProjLazy.constInstHF2 fe x.k x.tm)) ConLecheX86.Prove.F7.fuelTop

def asksRangeMcK (nd : Nat) : Contract (ConLecheX86.F2.Prove.F7.KArgs V ConLecheX86.Prove.F7.RangeA) :=
  ConLecheX86.F2.Prove.F7.rmC V
    { regs := ConLecheX86.Prove.F7.RangeA.regs, res := ConLecheX86.Prove.F7.resH, xcells := ConLecheX86.Prove.F7.RangeA.xcells, xacc := ConLecheX86.Prove.F7.RangeA.xacc,
      need := nd }
    (fun x _ _ => do let st ← get; asksIf (deepT st.store x.e) (Red.instRevRangeF2 x.e x.args 0 x.cs.length x.d)) ConLecheX86.Prove.F7.fuelTop

open ConLecheX86.F2.Prove.F7.InstLr (LrA lrSig lrH) in
noncomputable def asksInstLrK : Contract (ConLecheX86.F2.Prove.F7.KArgs V LrA) :=
  { ConLecheX86.F2.Prove.F7.rmC V lrSig (fun x fe _ => asks (lrH fe x.L x.t x.args)) ConLecheX86.Prove.F7.fuelTop with
    args := fun a t => (ConLecheX86.F2.Prove.F7.rmC V lrSig (fun x fe _ => asks (lrH fe x.L x.t x.args)) ConLecheX86.Prove.F7.fuelTop).args a t ∧ a.a.fits a.fe a.σ }

end ConLecheX86.Hand.Prove.F7.AsksC
