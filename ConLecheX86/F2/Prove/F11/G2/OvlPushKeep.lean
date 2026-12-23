import ConLecheX86.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Nest.EForm

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11.Leaf

namespace ConLecheX86.F2.Prove.F11.G2
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G2

section Keep

variable (T : TierI) [XHost]

def ovlPushICK (CR : T.V.Env → BitVec 64 → CInfoH → Prop) (KP : T.V.Env → T.V.Env → Prop) (nd : Nat) :
    Contract (IArgs T OvA) :=
  ibEC T { regs := fun σ x t => t.regs.rdi.toBitVec = x.r ∧ (∃ v, σ.store.node? x.c.cv.name = some (.n v)) ∧
              PushOK σ.store x.c,
            res := fun _ _ _ => True,
            out := fun _ _ _ rt rt' => ⌜rt' = rt⌝,
            view := fun x fe _ => fe.pushOvl x.c,
            need := nd }
    (fun _ _ => @bumpLGen RState T.I) (fun a => CR a.x.env a.a.r a.a.c) (fun a _ _ x' => KP a.x.env x'.env)

end Keep

end ConLecheX86.F2.Prove.F11.G2
