import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.Prove.F9.PinsC.NatOpGuardIface
import ConLecheX86.M4a.WalksLink
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.PinsC.Bridge

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Model.Arms
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F1.Decl (DeclRd)

namespace ConLecheX86.F2.Prove.F9.PinsC
open_if_ns ConLecheX86.Prove.F9.PinsC
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC

variable [XHost] (A : ArmsI)

/-- The arms' state with its store replaced (what a store step of a concrete callee does to the state). -/
def withSt (σ : DS A.C) (st : Store) : DS A.C := { σ with core := A.C.withStore σ.core st }

/-- **The view holds of some heap.** `split` and `PinsVI`'s `pv` / `splitR` ask it: at an instance whose view carries
its own pure part (the whole view's `⌜PureW ..⌝`, armsWhole), the facts they give (`QRep`, the store's `WF`) hold only
of a state and a layout whose view holds of a memory. A
caller takes it from its pre's memory (`held_of_sat`, `wpS_held`). -/
def VHeld (S B : BitVec 64) (σ : DS A.C) (g : A.G) : Prop := ∃ h : X86WP.Heap.Heap, (A.V S B σ g).holds h

/-- **The entries' view of the concrete cells**. -/
structure PinsCI (T : Tables2) : Prop where
  split : ∀ (S B : BitVec 64) (σ : DS A.C) (g : A.G) (lo : BitVec 64), A.LoOK g lo → VHeld A S B σ g →
    ∃ (x : QX T) (F : SepProp), (A.V S B σ g ⊢ QCells x ∗ F) ∧
      x.S = S ∧ x.B = B ∧ x.st = stO A σ ∧ x.V = A.fv σ g ∧ x.lo = lo ∧ QRep x ∧
      (A.Acc S B → QAcc x) ∧
      (∀ x' : QX T, CheckStep x x' → QRep x' →
        ∃ g', (QCells x' ∗ F ⊢ A.V S B σ g') ∧ A.Grows σ g σ g' ∧ A.fv σ g' = A.fv σ g ∧ A.LoOK g' lo) ∧
      (∀ x' : QX T, MakeStep x x' → QRep x' →
        ∃ g', (QCells x' ∗ F ⊢ A.V S B (withSt A σ x'.st) g') ∧ A.Grows σ g (withSt A σ x'.st) g' ∧
          A.fv (withSt A σ x'.st) g' = A.fv σ g ∧ A.LoOK g' lo)
  /-- a live handle is a node of the store. -/
  live_mp : ∀ (σ : DS A.C) (h : Handle), A.LiveH σ h → ∃ ent, (stO A σ).nodes[h]? = some ent
  live_mpr : ∀ (σ : DS A.C) (h : Handle), (stO A σ).WF2 → (∃ ent, (stO A σ).nodes[h]? = some ent) → A.LiveH σ h
  res : ∀ (S B : BitVec 64) (σ : DS A.C) (g : A.G), VHeld A S B σ g → ∀ env : Env,
    EnvOKV (stO A σ) (A.fv σ g) env → (A.fv σ g).ovl = [] → ConLecheX86.Link.ResOK env (stO A σ)

def defeqDC : Contract (AArgs A ConLecheX86.Prove.F9.PinsC.DArgs) :=
  amC A
    { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a.a ∧ t.regs.rsi.toBitVec.toNat = x.a.b ∧
        t.regs.rdx.toBitVec.toNat = x.a.d ∧
        (A.LiveH x.σ x.a.a ∧ ((A.C.store x.σ.core).decodeE x.a.a).isSome) ∧
        (A.LiveH x.σ x.a.b ∧ ((A.C.store x.σ.core).decodeE x.a.b).isSome)
      res := resZ, need := 0 }
    (fun x => liftC A.C (A.C.defeq (fvx A x) x.a.d x.a.a x.a.b) x.σ)

end ConLecheX86.F2.Prove.F9.PinsC
