import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.OvlPushKeep
import ConLecheX86.Prove.F11.Nest.EnvKeep
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G2.ConsEnvKeep

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11.Leaf
open ConLecheX86.Prove.Env (EnvImg EnvGeom)
open ConLecheX86.Prove.F11.Nest (EnvPfxKeep)

namespace ConLecheX86.F2.Prove.F11.G2
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G2

variable (T : TierI) [XHost]

/-! ## The bridge from a native post -/

/-! ## The row's contract, with the exit fact -/

def consEC (L : EnvLink T.V) (nd : Nat) : Contract (IArgs T ShA) :=
  ibEC T (consSig nd) (fun x _ => @bumpLGenN RState T.I (x.p.ctorGroups.foldl (fun n cg => n + cg.2.length) 0))
    (fun _ => True) (fun a _ _ x' => EnvPfxKeep (L.img a.x.env) (L.img x'.env))

/-! ## The two writing callees, with the conjunct they must carry -/

def crecMakeECK (L : EnvLink T.V) (CR : T.V.Env → BitVec 64 → CInfoH → Prop) (nd : Nat) :
    Contract (IArgs T CmA) :=
  ibEC T { regs := fun σ x t => (t.regs.rdi.toBitVec.setWidth 32).toNat = 0 ∧ t.regs.rsi.toBitVec = x.D ∧
             DescAt x.b x.R x.W x.dw x.c ∧ CInfoLive σ.store x.c ∧ x.b.top ≤ x.b.bw.length,
           res := fun _ _ _ => True,
           xcells := fun x => (x.D ↦₆₄* x.dw) ∗ x.b.cells ∗ ROCells x.R ∗ WRCells x.W,
           xacc := fun x => RdOK x.D (8 * x.dw.length) ∧ x.b.acc ∧ ROAcc x.R ∧ WRAcc x.W,
           out := fun _ _ _ rt rt' => ⌜rt' = rt⌝,
           need := nd }
    (fun _ _ => pure ()) (fun _ => True)
    (fun a _ s x' => CR x'.env s.regs.rax.toBitVec a.a.c ∧ EnvPfxKeep (L.img a.x.env) (L.img x'.env))

def ovlPushECK (L : EnvLink T.V) (CR : T.V.Env → BitVec 64 → CInfoH → Prop) (nd : Nat) :
    Contract (IArgs T OvA) :=
  ovlPushICK T CR (fun e e' => EnvPfxKeep (L.img e) (L.img e')) nd

end ConLecheX86.F2.Prove.F11.G2
