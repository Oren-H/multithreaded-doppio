import ConLecheX86.Prove.F11.G4T.FCallees
import ConLecheX86.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.Nest.Contracts
import ConLecheX86.Prove.F11.G4T.LocOf
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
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
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.FSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G4T.FSpec
open_if_ns ConLecheX86.Prove.F11.G4T.FSpec
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T

/-- **A constant the view finds has a live type** (a fact of the knot view `V`, like `Leaf.EnvLink`): wherever its
environment invariant holds, every constant `findV` returns has its type a live expression node. `ib_family_telescope`
asks `LiveE` of the IND CREC's type (`Leaf.ftSig`); its callers `ib_class_former_ty` and `ib_target_outside_inst` find
that CREC with `env_find` and have no other source: `ISig.regs` does not see the view `fe`, and neither `EnvRep` nor
`KView.withEnv`'s `NamesOK` says it. -/
def FoundLive (V : ConLecheX86.F2.Prove.F7.KView) : Prop :=
  ∀ fe st im (e : V.Env), V.envOK fe st im e → ∀ n c, EnvV.findV st fe n = some c → LiveE st c.cv.type

section Contracts

variable [XHost] (T : TierI)

/-! ## `ib_target_ctor_at(rdi M, rsi c) -> rax h` -/

def ctorAtC (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nI : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G4T.FSpec.CtA) :=
  ibEC T (ConLecheX86.Prove.F11.G4T.FSpec.ctSig nI) (fun x _ => @targetCtorAtF2 RState T.I x.M x.c.1) (fun a => L.img a.x.env = a.a.E)
    (fun a _ _ x' => x'.env = a.x.env)

/-! ## `ib_class_former_ty(rdi p, rsi M) -> rax h` -/

/-- **The contract of `ib_class_former_ty`**: M4b's `classFormerTy mode fe p.formers M`. -/
def formerTyC (mode : ConLeche.CheckMode) (nB nF nI : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G4T.FSpec.FyA) :=
  ibC T (ConLecheX86.Prove.F11.G4T.FSpec.fySig nB nF nI) (fun x fe => @classFormerTyF2 RState T.I mode fe x.p.formers x.M)

/-! ## `ib_target_outside_inst(rdi I, rsi us, rdx ds, rcx nds) -> rax nIdx, rdx s` -/

def outsideInstC (mode : ConLeche.CheckMode) (nF nI nP : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G4T.FSpec.OiA) :=
  ibEC T (ConLecheX86.Prove.F11.G4T.FSpec.oiSig nF nI nP) (fun x fe => @targetOutsideInstF2 RState T.I mode fe x.I x.us x.ds) (fun _ => True)
    (fun a _ _ x' => x'.env = a.x.env)

end Contracts

end ConLecheX86.F2.Prove.F11.G4T.FSpec
