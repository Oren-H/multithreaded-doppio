import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.PinsV
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp

open X86WP (XHost)

open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store

open_if_ns ConLecheX86.Prove.Env

open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

open ConLecheX86.Model.Arms

open_if_ns ConLecheX86.F2.Prove.F9.Arms

open ConLecheX86.Prove.Exit (GiveUpAt)

open ConLecheX86.Prove.F1.Decl (DeclAcc)

namespace ConLecheX86.F2.Prove.F9.PinsC.C16

open_if_ns ConLecheX86.Prove.F9.PinsC.C16

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.C16

variable [XHost] (A : ArmsIR)

def withPinR (σ : DS A.C) (st : Store) (ps : Pins.PinSt) : DS A.C :=
  { σ with core := A.C.withStore σ.core st, pst := ps }

def PinsDSOKR (σ : DS A.C) : Prop :=
  σ.pins = Pins.pinsOfBuf σ.pst.buf ∧ PinInv (stOR A σ) σ.pst ∧ InlineOK (stOR A σ) σ.inl.1 σ.inl.2 ∧
    (stOR A σ).WF2

structure PinsVIR (T : Tables2) (W : BitVec 64) : Prop where
  pv : ∀ (S B : BitVec 64) (σ : DS A.C) (g : A.G) (lo : BitVec 64) (k : Nat), A.LoOK g lo → VHeldR A S B σ g →
    ∃ (x : F2.Prove.PinsC16.VarArgs) (F : SepProp), (A.V S B σ g ⊢ PVCells S B x ∗ F) ∧
      x.st = stOR A σ ∧ x.ps = σ.pst ∧ x.anonH = σ.inl.1 ∧ x.lzH = σ.inl.2 ∧ x.k = k ∧ x.W = W ∧
      PVOK x ∧ PinsDSOKR A σ ∧ (A.Acc S B → PVAcc S B x) ∧
      (∀ (st' : Store) (w' : WholeImg2) (ps' : Pins.PinSt) (recs' : List (BitVec 64)) (pb' : List (BitVec 8))
          (g' : ConLecheX86.Prove.PinsC16.DumpG) (r : Option Pins.PinSetH),
        Pins.pnVariantF2 x.anonH x.lzH k x.st x.ps = .ok (r, st', ps') →
        PVOK (pvAfter x st' w' ps' recs' pb' g') → WGrow2 x.w w' → ConLecheX86.Prove.PinsC16.DumpKeep x.g g' →
        F2.Compose.Bridge.FreshFrom x.st st' w'.img → F2.Prove.Pins.WGeo x.w w' →
        (ConLecheX86.Model.Store.PadsOK2 x.st x.w.img.us → ConLecheX86.Model.Store.PadsOK2 st' w'.img.us) →
        ∃ gA, (PVCells S B (pvAfter x st' w' ps' recs' pb' g') ∗ F ⊢ A.V S B (withPinR A σ st' ps') gA) ∧
          A.Grows σ g (withPinR A σ st' ps') gA ∧ A.fv (withPinR A σ st' ps') gA = A.fv σ g ∧ A.LoOK gA lo)
  splitR : ∀ (S B : BitVec 64) (σ : DS A.C) (g : A.G) (lo : BitVec 64), A.LoOK g lo → VHeldR A S B σ g →
    ∃ (x : QX T) (recs : List (BitVec 64)) (F : SepProp), (A.V S B σ g ⊢ QCells x ∗ (W ↦₆₄* recs) ∗ F) ∧
      ConLecheX86.Prove.F9.PinsC.C16.PinRecsOK σ.pst recs ∧ W.toNat + 8388608 < 2 ^ 64 ∧ (A.Acc S B → WrOK W (8 * 2048)) ∧
      x.S = S ∧ x.B = B ∧ x.st = stOR A σ ∧ x.V = A.fv σ g ∧ x.lo = lo ∧ QRep x ∧
      (A.Acc S B → QAcc x) ∧
      (∀ x' : QX T, CheckStep x x' → QRep x' →
        ∃ g', (QCells x' ∗ (W ↦₆₄* recs) ∗ F ⊢ A.V S B σ g') ∧ A.Grows σ g σ g' ∧ A.fv σ g' = A.fv σ g ∧
          A.LoOK g' lo) ∧
      (∀ x' : QX T, MakeStep x x' → QRep x' →
        ∃ g', (QCells x' ∗ (W ↦₆₄* recs) ∗ F ⊢ A.V S B (withStR A σ x'.st) g') ∧
          A.Grows σ g (withStR A σ x'.st) g' ∧ A.fv (withStR A σ x'.st) g' = A.fv σ g ∧ A.LoOK g' lo)

def dmTpCheckCR (W : BitVec 64) : Contract (AArgsR A ConLecheX86.Prove.F9.PinsC.C16.TCArgs) :=
  amCR A
    { regs := fun x t => t.regs.rdi.toBitVec = ConLecheX86.Prove.F9.PinsC.C16.blkAddr W x.a.k x.a.f ∧ x.a.k < 8 ∧ x.a.f < 11 ∧
        x.σ.pst.parsed[x.a.k]? = some x.a.q
      res := resZ, need := ConLecheX86.Prove.F9.PinsC.C16.dmNeed }
    (fun x => liftC A.C (NatPins.checkTypePinsHF2 A.C (fvxR A x) (ConLecheX86.Prove.F9.PinsC.C16.tpsOf x.a.q x.a.f)) x.σ)

def flOfR {α : Type} (x : AArgsR A α) : Bool × Bool × Bool :=
  (natLitH (stOR A x.σ) (fvxR A x) (fvxR A x).wk, ConLecheX86.Model.litFlagsH (stOR A x.σ) (fvxR A x) (fvxR A x).wk)

noncomputable def dmCertCheckMR (x : AArgsR A DCArgs) : Except Exit (Bool × DS A.C) :=
  liftC A.C (do
    if ← NatPins.divModCertGuardH A.C (fvxR A x) (flOfR A x) (dcHyps x.a) x.a.eq.toNat x.a.sp then
      let ap ← NatPins.certAppliedHF2 A.C x.a.sp (dcHyps x.a)
      let tp ← A.C.infer (fvxR A x) 4 ap
      A.C.defeq (fvxR A x) 4 tp x.a.eq.toNat
    else pure false) x.σ

noncomputable def dmCertCheckCR : Contract (AArgsR A DCArgs) :=
  amXCR A
    { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a.sp ∧ t.regs.rsi.toBitVec = x.a.Q ∧ x.a.hy.length = 2 ∧
        x.a.nh ≤ 2 ∧ ExprNode (stOR A x.σ) x.a.sp ∧ (∀ h ∈ dcHyps x.a, ExprNode (stOR A x.σ) h) ∧
        ExprNode (stOR A x.σ) x.a.eq.toNat
      res := resZ, need := ConLecheX86.Prove.F9.PinsC.C16.dmNeed }
    ConLecheX86.Prove.F9.PinsC.C16.DCOwn (fun a => RdOK a.Q 16) (dmCertCheckMR A)

end ConLecheX86.F2.Prove.F9.PinsC.C16
