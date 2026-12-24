import ConLecheX86.Prove.F11.Drv.PassRecG
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.TierXW
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.Prove.F11.Drv.PassSpecE

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Drv
open_if_ns ConLecheX86.Prove.F11.Drv
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv

variable [XHost] (T : TierI)

/-- **`ibCPS` with the out that sees the exit image**: the same entry facts `0 < rb` and
`rl - rb = 2 ^ 30`. -/
abbrev ibXCPS {α β : Type} (sig : ISig α β)
    (xout : α → β → MachineData → BitVec 64 → BitVec 64 → KImg T.V → Store → SepProp)
    (m : α → EnvV → RM β) : Contract (IArgs T α) :=
  ibXWC T sig xout (fun _ => emp) m (fun a => RbPos T a ∧ RbSize T a ∧ NoneOpen T a)

def passICE (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (PR : ConLecheX86.Prove.F11.Drv.PassViewE) (PL : PassLive) (PS : PassShapeB) (nd : Nat) :
    Contract (IArgs T PassA) :=
  ibXCPS T { regs := fun σ x t => PassA.regs σ x t ∧ PS σ.store x.R x.b x.block x.pa x.p,
             res := fun q σ' _ => G2.ShapeLive σ'.store q.p ∧ PL σ'.store q,
             xcells := fun x => ROCells x.R ∗ x.b.cells, xacc := fun x => ROAcc x.R ∧ x.b.acc,
             out := fun _ _ _ _ _ => emp,
             view := fun _ _ q => q.env1, need := 64 + nd }
    (fun x q s rt rt' x' st => PR (L.img x'.env) st x.R x.b x.block s.regs.rax.toBitVec q rt rt')
    (fun x fe => @ConLecheX86.Model.Ind.checkBlockPassOnceF2 RState T.I x.mode fe x.p x.isRec)

end ConLecheX86.F2.Prove.F11.Drv
