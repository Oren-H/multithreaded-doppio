import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.Prove.F11.Blk.CrecMakeForms

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11.G2
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecOK ListAt listWords crecSize c5Of kindOf tableAt
  tableWords AgreeBelow)

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Blk

/-! ## The descriptor's sources -/

/-! ## Area 0 -/

section Area0

variable [XHost]

@[reducible] def envTier (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)) : TierI :=
  ⟨ConLecheX86.F2.Prove.F7.KView.withEnv W, K, I, hI, hN⟩

/-- The area-0 form over `Dsc`, with `Area0Facts` added to its entry facts. -/
def cm0 (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)) (Dsc : Blk → RO → WR → List (BitVec 64) → CInfoH → Prop)
    (nd : Nat) : Contract (IArgs (envTier W K I hI hN) CmA) :=
  { ibXC (envTier W K I hI hN) (ConLecheX86.Prove.F11.Blk.cmSig Dsc nd) (fun _ _ => pure ())
      (fun a _ s x' => ConLecheX86.Prove.F11.Blk.CR0 x'.env s.regs.rax.toBitVec a.a.c) with
    args := fun a t => (ibXC (envTier W K I hI hN) (ConLecheX86.Prove.F11.Blk.cmSig Dsc nd) (fun _ _ => pure ())
      (fun a _ s x' => ConLecheX86.Prove.F11.Blk.CR0 x'.env s.regs.rax.toBitVec a.a.c)).args a t ∧ ConLecheX86.Prove.F11.Blk.Area0Facts a.x.env a.a.b }

/-- **`ib_crec_make(edi 0, rsi D) → rax` in the F11 form, GENERAL descriptor** (`ib_install`'s, REC with rules and
one fire, IND's word 6 free): the form of the area-0 proof. -/
abbrev crecMakeGIC (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)) (nd : Nat) : Contract (IArgs (envTier W K I hI hN) CmA) :=
  cm0 W K I hI hN ConLecheX86.Prove.F11.Blk.DescAtG nd

abbrev crecMake0IC (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)) (nd : Nat) : Contract (IArgs (envTier W K I hI hN) CmA) :=
  cm0 W K I hI hN DescAt nd

end Area0

section Area1

variable [XHost]

end Area1

end ConLecheX86.F2.Prove.F11.Blk
