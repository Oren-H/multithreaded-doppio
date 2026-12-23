import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.M4b.BlockTail
import ConLecheX86.M4b.Positivity
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Drv.ReduceMembersSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.ReduceMembers
open_if_ns ConLecheX86.Prove.F11.Drv.ReduceMembers
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.ReduceMembers

/-! ## The seven pins -/

/-- The seven names of con-leche's `declinedAtDefinition` with their slots in the H area, in the order of the
compares. -/
def declPins : List (ConLeche.Name × Nat) :=
  [(ConLeche.stringOfByteArrayName, 100), (ConLeche.listNilName, 19), (ConLeche.listConsName, 20),
   (ConLeche.boolName, 42), (ConLeche.byteArrayMkName, 95), (ConLeche.arrayMkName, 97), (ConLeche.uint8OfNatName, 99)]

def PinsLaw (T : TierI) : Prop :=
  ∀ fe st hs, T.V.hOK fe st hs → ∀ q ∈ declPins, q.2 < hs.length ∧ ∀ s : RState, st.Ext s.store → s.store.WF2 →
    (@internNameF2 RState T.I q.1) s = .ok ((hs.getD q.2 0#32).toNat, s)

/-! ## The callees' forms -/

section Callees

variable [XHost] (T : TierI)

/-- **`ib_pi_result(edi e) → rax`**: Shim's `piResult coreWalkFuel e`, the state unchanged, `rax` the residual handle. -/
def piResultG (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.Drv.ReduceMembers.PiA) :=
  rmC T.V { regs := fun σ x t => (t.regs.rdi.toBitVec.setWidth 32).toNat = x.e ∧ LiveE σ.store x.e,
            res := fun v _ s => s.regs.rax.toBitVec.toNat = v, need := nd }
    (fun x _ _ => @piResult RState T.I coreWalkFuel x.e) fuelTop

end Callees

/-! ## The contract of `ib_reduce_members` -/

variable [XHost] (T : TierI)

/-- **The contract of `ib_reduce_members`**: M4b's `reduceMembers mode fe p0.nP p0.members` at `T.I`, its answer
in the new records (`RMOut`), the argument records untouched; or a give-up. -/
def rmIC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Drv.ReduceMembers.RMA) :=
  ibC T (ConLecheX86.Prove.F11.Drv.ReduceMembers.rmSig nd) (fun x fe => @reduceMembersF2 RState T.I x.mode fe x.p.nP x.p.members)

end ConLecheX86.F2.Prove.F11.Drv.ReduceMembers
