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
open ConLecheX86.Prove.F1.Decl (DeclAcc)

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

/-- A memory that satisfies a pre holding the view: the view holds. -/
theorem vheld_of {S B : BitVec 64} {σ : DS A.C} {g : A.G} {m : Mem 64} {P Rest : SepProp} (hm : m ⊨ P)
    (hP : P ⊢ A.V S B σ g ∗ Rest) : VHeld A S B σ g :=
  ConLecheX86.Prove.F9.PinsC.held_of_sat hm hP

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

/-- **`amC` with extra cells `X`** (kept unchanged; lent read only by the caller: `dm_cert_check`'s statement record,
`nat_op_tbl`). -/
def amXC {α β : Type} (sig : ASig A α β) (X : α → SepProp) (XAcc : α → Prop)
    (m : AArgs A α → Except Exit (β × DS A.C)) : Contract (AArgs A α) where
  pre x t := (ACells A x.S x.B x.d x.σ x.g ∗ X x.a) ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ sig.regs x t ∧
    A.LoOK x.g x.lo ∧ x.lo.toNat + sig.need ≤ t.regs.rsp.toBitVec.toNat
  post x t s := ∃∗ v : β, ∃∗ p : DS A.C × A.G, ⌜m x = .ok (v, p.1) ∧ sig.res v p.1 s ∧ A.Grows x.σ x.g p.1 p.2⌝ ∗
    ((ACells A x.S x.B x.d p.1 p.2 ∗ X x.a) ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
  ends _ t a s := GiveUpAt t a s
  acc x t := (A.Acc x.S x.B ∧ DeclAcc x.S x.d) ∧ XAcc x.a ∧ StackArea x.lo t.regs.rsp.toBitVec

/-- `natOpC`'s signature. -/
def natOpSig : ASig A RecK Unit :=
  { regs := fun x t => regsK A x t ∧
      ∃ cvF2 v h, x.a.r = .defnDecl cvF2 v h ∧ natOpNamesH (fvx A x).wk cvF2.name = true
    res := resU, need := calleeNeed }

/-- `natOpC`'s model. -/
def natOpM (x : AArgs A RecK) : Except Exit (Unit × DS A.C) :=
  match defnCI x.a.r with
  | some ciF2 => ConLecheX86.Model.Arms.liftC A.C (A.K.natOpArmH (fvx A x).wk (fvx A x) ciF2) x.σ
  | none => .error .exhausted

def natOpXC : Contract (AArgs A RecK) := amXC A (natOpSig A) ConLecheX86.Prove.F9.PinsC.TblX ConLecheX86.Prove.F9.PinsC.TblAcc (natOpM A)

/-- `divModC`'s signature. -/
def divModSig : ASig A RecK Unit :=
  { regs := fun x t => regsK A x t ∧
      ∃ cvF2 v h, x.a.r = .defnDecl cvF2 v h ∧ natDivModNamesH (fvx A x).wk cvF2.name = true
    res := resU, need := calleeNeed }

/-- `divModC`'s model. -/
def divModM (x : AArgs A RecK) : Except Exit (Unit × DS A.C) :=
  match defnCI x.a.r with
  | some ciF2 => ConLecheX86.Model.Arms.pinC A.C
      (A.K.divModPinH x.σ.pins x.σ.pst x.σ.inl (fvx A x).wk (fvx A x) ciF2) x.σ
  | none => .error .exhausted

def divModXC : Contract (AArgs A RecK) := amXC A (divModSig A) ConLecheX86.Prove.F9.PinsC.TblX ConLecheX86.Prove.F9.PinsC.TblAcc (divModM A)

def defeqDC : Contract (AArgs A ConLecheX86.Prove.F9.PinsC.DArgs) :=
  amC A
    { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a.a ∧ t.regs.rsi.toBitVec.toNat = x.a.b ∧
        t.regs.rdx.toBitVec.toNat = x.a.d ∧
        (A.LiveH x.σ x.a.a ∧ ((A.C.store x.σ.core).decodeE x.a.a).isSome) ∧
        (A.LiveH x.σ x.a.b ∧ ((A.C.store x.σ.core).decodeE x.a.b).isSome)
      res := resZ, need := 0 }
    (fun x => liftC A.C (A.C.defeq (fvx A x) x.a.d x.a.a x.a.b) x.σ)

def inferDC : Contract (AArgs A ConLecheX86.Prove.F9.PinsC.IArgs) :=
  amC A
    { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a.e ∧ t.regs.rsi.toBitVec = 0#64 ∧
        t.regs.rdx.toBitVec.toNat = x.a.d ∧ (A.LiveH x.σ x.a.e ∧ ((A.C.store x.σ.core).decodeE x.a.e).isSome)
      res := fun v σ' s => s.regs.rax.toBitVec.toNat = v ∧ (A.LiveH σ' v ∧ ((A.C.store σ'.core).decodeE v).isSome),
      need := 0 }
    (fun x => liftC A.C (A.C.infer (fvx A x) x.a.d x.a.e) x.σ)

end ConLecheX86.F2.Prove.F9.PinsC
