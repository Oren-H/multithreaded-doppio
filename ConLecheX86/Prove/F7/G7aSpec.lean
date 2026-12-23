import ConLecheX86.Prove.F7.KArm
import ConLecheX86.Prove.F7.KCallX
import ConLecheX86.Prove.F7.KWalk
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.F7.EnvKView
import ConLecheX86.Prove.Env.Contracts
import ConLecheX86.M3a.Shared
import ConLecheX86.M3a.Iota
import ConLecheX86.M3c.Defeq
import ConLecheX86.M3c.DefeqRead
import ConLecheX86.M3c.PropPW

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.Prove.F7

/-! ## Arguments and results -/

/-- `prop_pw(rdi e)`: one expression handle. -/
structure HE where
  e : Handle

/-- `former_never_zero(rdi C, rsi base, rdx vs, rcx nv)`: the inductive's CREC `C` with its list base, the `nv`
level handles `usL` at `vs` (KWalk's `KLoc`: a caller's buffer for
`iota_case_at`'s call, an L_LIST's payload in the arena, or an environment area); ghost: the inductive's decoded record. -/
structure FNZB where
  C : BitVec 64
  base : BitVec 64
  vs : KLoc
  usL : List Handle
  cvT : CValH
  caps : IndCapsH

def FNZB.regs (σ : RState) (x : FNZB) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.C ∧ t.regs.rsi.toBitVec = x.base ∧ t.regs.rdx.toBitVec = x.vs.addr t.regs.r15.toBitVec ∧
    t.regs.rcx.toBitVec.toNat = x.usL.length ∧ (∀ v ∈ x.usL, (σ.store.decodeL v).isSome) ∧
    LiveE σ.store x.cvT.type

/-- The caller's cells of `vs` (a buffer's; none for a list in the image). -/
def FNZB.xcells (x : FNZB) : SepProp := x.vs.cells

/-- Their access facts. -/
def FNZB.xacc [XHost] (x : FNZB) : Prop := x.vs.acc

/-! ## The caller's facts about the image (`rmCX`'s `xi`) -/

section Facts

variable [XHost] (W : KView)

/-- `former_never_zero`'s `C` and its `vs`: the `nv` handles `usL` lie at `vs`. -/
def FNZB.xi (x : FNZB) (xi : KImg (KView.withEnv W)) : Prop :=
  CRecAt xi.env (.indInfo x.cvT x.caps) x.C x.base ∧ x.vs.Holds xi.img xi.env x.usL.length x.usL

end Facts

/-! ## The contracts -/

section Contracts

variable [XHost] (V : KView) (W : KView) (K : EnvV → Nat → Bool → KnotH)

def formerNeverZeroC (n : Nat) : Contract (KArgs (KView.withEnv W) FNZB) :=
  rmCX (KView.withEnv W) { regs := FNZB.regs, res := resB, xcells := FNZB.xcells, xacc := FNZB.xacc } (FNZB.xi W)
    (fun x fe e => formerNeverZeroH fe e (K fe n e) x.cvT x.caps x.usL) n

end Contracts

end ConLecheX86.Prove.F7
