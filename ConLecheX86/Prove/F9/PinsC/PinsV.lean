import ConLecheX86.Prove.F9.PinsC.Bridge
import ConLecheX86.Prove.F9.PinsC.DmGuardsIface
import ConLecheX86.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.Prove.Pins.Spec
import ConLecheX86.M6.PinsLink

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Model.Arms ConLecheX86.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F1.Decl (DeclAcc)

namespace ConLecheX86.Prove.F9.PinsC

variable [XHost] (A : ArmsI)

/-! ## The pin state inside the view -/

def withPin (σ : DS A.C) (st : Store) (ps : Pins.PinSt) : DS A.C :=
  { σ with core := A.C.withStore σ.core st, pst := ps }

/-- `pn_variant`'s cells (`pnVariantC.pre` at `r14 = S`, `r15 = B`). -/
def PVCells (S B : BitVec 64) (x : ConLecheX86.Prove.Pins.VarArgs) : SepProp :=
  ConLecheX86.Prove.Pins.PinWords S x.p x.ps ∗ (x.p ↦ᵣ ConLecheX86.Prove.Pins.bitsOf x.ps.buf) ∗
    (x.W ↦₆₄* x.recs) ∗ ((x.W + 2097152#64) ↦ₛ x.pb) ∗ WholeCells B S x.w ∗
    ConLecheX86.Prove.Pins.DumpCellsV S x.W x.g

theorem pvCells_pre (x : ConLecheX86.Prove.Pins.VarArgs) (t : MachineData) :
    ConLecheX86.Prove.Pins.pnVariantC.pre x t = PVCells t.regs.r14.toBitVec t.regs.r15.toBitVec x := rfl

theorem pvCells_preE (x : ConLecheX86.Prove.Pins.VarArgs) (t : MachineData) :
    ConLecheX86.Prove.Pins.pnVariantEC.pre x t = PVCells t.regs.r14.toBitVec t.regs.r15.toBitVec x := rfl

/-- `pn_variant`'s pure arguments besides `rdi` (`pnVariantC.args` without its first conjunct). -/
def PVOK (x : ConLecheX86.Prove.Pins.VarArgs) : Prop :=
  ConLecheX86.Prove.Pins.StoreOK x.st x.w x.anonH x.lzH ∧ ConLecheX86.Prove.Pins.PinOK x.p x.ps x.recs ∧
    x.pb.length = 4194304 ∧ x.W.toNat + 8388608 < 2 ^ 64 ∧ ConLecheX86.Prove.Pins.DumpOK x.g ∧
    ConLecheX86.Prove.Pins.StoreEnvOK x.st x.w (ConLecheX86.Prove.Pins.envOf x.W x.g)

/-- `pn_variant`'s access facts (`pnVariantC.acc`). -/
def PVAcc (S B : BitVec 64) (x : ConLecheX86.Prove.Pins.VarArgs) : Prop :=
  RdOK x.p x.ps.buf.size ∧ WrOK x.W (8 * 2048) ∧ WrOK (x.W + 2097152#64) 4194304 ∧ WholeAcc B S x.w ∧
    ConLecheX86.Prove.Pins.DumpAcc S x.W x.g

/-- The ghost after a return of `pn_variant`. -/
def pvAfter (x : ConLecheX86.Prove.Pins.VarArgs) (st' : Store) (w' : WholeImg) (ps' : Pins.PinSt)
    (recs' : List (BitVec 64)) (pb' : List (BitVec 8)) (g' : ConLecheX86.Prove.Pins.DumpG) :
    ConLecheX86.Prove.Pins.VarArgs :=
  { x with st := st', w := w', ps := ps', recs := recs', pb := pb', g := g' }

/-- **The pin invariants of a state**: the
pin list is the view of the buffer, every parsed variant decodes to its element (`PinInv`), the inline handles,
the store's `WF`. -/
def PinsDSOK (σ : DS A.C) : Prop :=
  σ.pins = Pins.pinsOfBuf σ.pst.buf ∧ PinInv (stO A σ) σ.pst ∧ InlineOK (stO A σ) σ.inl.1 σ.inl.2 ∧
    (stO A σ).WF

def PinRecsOK (ps : Pins.PinSt) (recs : List (BitVec 64)) : Prop :=
  recs.length = 2048 ∧ ps.parsed.size ≤ 8 ∧
    ∀ k (hk : k < ps.parsed.size), ConLecheX86.Prove.Pins.RecOK recs (256 * k) ps.parsed[k]

def blkAddr (W : BitVec 64) (k f : Nat) : BitVec 64 := W + BitVec.ofNat 64 (2048 * k + 128 + 128 * f)

/-- **`div_mod_pin`'s view of the pin state** (discharged by the concrete instance of `ArmsI`, beside `PinsCI`).
`pv`'s closure takes the two facts `pnVariantEC`'s post adds to `pnVariantC`'s (the made nodes' cache words are 0,
`FreshFrom`; T_GEN's and the bvar table's places kept, `WGeo`): the whole view's closing layout needs both. -/
structure PinsVI (T : Tables) (W : BitVec 64) : Prop where
  pv : ∀ (S B : BitVec 64) (σ : DS A.C) (g : A.G) (lo : BitVec 64) (k : Nat), A.LoOK g lo → VHeld A S B σ g →
    ∃ (x : ConLecheX86.Prove.Pins.VarArgs) (F : SepProp), (A.V S B σ g ⊢ PVCells S B x ∗ F) ∧
      x.st = stO A σ ∧ x.ps = σ.pst ∧ x.anonH = σ.inl.1 ∧ x.lzH = σ.inl.2 ∧ x.k = k ∧ x.W = W ∧
      PVOK x ∧ PinsDSOK A σ ∧ (A.Acc S B → PVAcc S B x) ∧
      (∀ (st' : Store) (w' : WholeImg) (ps' : Pins.PinSt) (recs' : List (BitVec 64)) (pb' : List (BitVec 8))
          (g' : ConLecheX86.Prove.Pins.DumpG) (r : Option Pins.PinSetH),
        Pins.pnVariant x.anonH x.lzH k x.st x.ps = .ok (r, st', ps') →
        PVOK (pvAfter x st' w' ps' recs' pb' g') → WGrow x.w w' → ConLecheX86.Prove.Pins.DumpKeep x.g g' →
        ConLecheX86.Compose.Bridge.FreshFrom x.st st' w'.img → ConLecheX86.Prove.Pins.WGeo x.w w' →
        ∃ gA, (PVCells S B (pvAfter x st' w' ps' recs' pb' g') ∗ F ⊢ A.V S B (withPin A σ st' ps') gA) ∧
          A.Grows σ g (withPin A σ st' ps') gA ∧ A.fv (withPin A σ st' ps') gA = A.fv σ g ∧ A.LoOK gA lo)
  splitR : ∀ (S B : BitVec 64) (σ : DS A.C) (g : A.G) (lo : BitVec 64), A.LoOK g lo → VHeld A S B σ g →
    ∃ (x : QX T) (recs : List (BitVec 64)) (F : SepProp), (A.V S B σ g ⊢ QCells x ∗ (W ↦₆₄* recs) ∗ F) ∧
      PinRecsOK σ.pst recs ∧ W.toNat + 8388608 < 2 ^ 64 ∧ (A.Acc S B → WrOK W (8 * 2048)) ∧
      x.S = S ∧ x.B = B ∧ x.st = stO A σ ∧ x.V = A.fv σ g ∧ x.lo = lo ∧ QRep x ∧
      (A.Acc S B → QAcc x) ∧
      (∀ x' : QX T, CheckStep x x' → QRep x' →
        ∃ g', (QCells x' ∗ (W ↦₆₄* recs) ∗ F ⊢ A.V S B σ g') ∧ A.Grows σ g σ g' ∧ A.fv σ g' = A.fv σ g ∧
          A.LoOK g' lo) ∧
      (∀ x' : QX T, MakeStep x x' → QRep x' →
        ∃ g', (QCells x' ∗ (W ↦₆₄* recs) ∗ F ⊢ A.V S B (withSt A σ x'.st) g') ∧
          A.Grows σ g (withSt A σ x'.st) g' ∧ A.fv (withSt A σ x'.st) g' = A.fv σ g ∧ A.LoOK g' lo)

/-! ## `dm_tp_check` -/

structure TCArgs where
  k : Nat
  f : Nat
  q : Pins.PinSetH

/-- The type pins of op `f` of a variant. -/
def tpsOf (q : Pins.PinSetH) (f : Nat) : List (Handle × Handle) := q.typePins.getD f []

def dmNeed : Nat := 1024

def dmTpCheckC (W : BitVec 64) : Contract (AArgs A TCArgs) :=
  amC A
    { regs := fun x t => t.regs.rdi.toBitVec = blkAddr W x.a.k x.a.f ∧ x.a.k < 8 ∧ x.a.f < 11 ∧
        x.σ.pst.parsed[x.a.k]? = some x.a.q
      res := resZ, need := dmNeed }
    (fun x => liftC A.C (NatPins.checkTypePinsH A.C (fvx A x) (tpsOf x.a.q x.a.f)) x.σ)

/-! ## `dm_cert_check` -/

/-- The literal guards' flags at the state (`litFlagsH`'s answer, CrGlue's `litFlagsH_eq`). -/
def flOf {α : Type} (x : AArgs A α) : Bool × Bool × Bool :=
  (natLitH (stO A x.σ) (fvx A x) (fvx A x).wk, ConLecheX86.Model.litFlagsH (stO A x.σ) (fvx A x) (fvx A x).wk)

/-- **`dm_cert_check`'s model**: one step of `checkDivModCertsH` (the guard, `certAppliedH`'s makes, `infer` and
`defeq` at depth 4). -/
def dmCertCheckM (x : AArgs A DCArgs) : Except Exit (Bool × DS A.C) :=
  liftC A.C (do
    if ← NatPins.divModCertGuardH A.C (fvx A x) (flOf A x) (dcHyps x.a) x.a.eq.toNat x.a.sp then
      let ap ← NatPins.certAppliedH A.C x.a.sp (dcHyps x.a)
      let tp ← A.C.infer (fvx A x) 4 ap
      A.C.defeq (fvx A x) 4 tp x.a.eq.toNat
    else pure false) x.σ

/-- The statement record at `Q`, OWNED (read-write cells): `nh`, the two hypothesis slots, the equation. The caller
(`div_mod_pin`) keeps it in its own stack frame, so it cannot lend it read only across the call (the kept post holds
`A.V`'s read-only cells); `dm_cert_check` gets it owned and hands it back unchanged, and lends it read only
(`DCCells`) to `dm_cert_guard`. -/
def DCOwn (a : DCArgs) : SepProp :=
  (a.Q ↦₃₂ BitVec.ofNat 32 a.nh) ∗ X86WP.Heap.pointsToWords32 (a.Q + 4#64) a.hy ∗ ((a.Q + 12#64) ↦₃₂ a.eq)

def dmCertCheckC : Contract (AArgs A DCArgs) :=
  amXC A
    { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a.sp ∧ t.regs.rsi.toBitVec = x.a.Q ∧ x.a.hy.length = 2 ∧
        x.a.nh ≤ 2 ∧ ExprNode (stO A x.σ) x.a.sp ∧ (∀ h ∈ dcHyps x.a, ExprNode (stO A x.σ) h) ∧
        ExprNode (stO A x.σ) x.a.eq.toNat
      res := resZ, need := dmNeed }
    DCOwn (fun a => RdOK a.Q 16) (dmCertCheckM A)

end ConLecheX86.Prove.F9.PinsC
