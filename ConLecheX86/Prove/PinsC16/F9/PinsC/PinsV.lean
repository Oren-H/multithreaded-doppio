import ConLecheX86.Prove.F9.PinsC.Bridge
import ConLecheX86.Prove.F9.PinsC.DmGuardsIface
import ConLecheX86.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.Prove.PinsC16.Spec
import ConLecheX86.M6.PinsLink
import ConLecheX86.Prove.F9.PinsC.PinsV

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Model.Arms ConLecheX86.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F1.Decl (DeclAcc)

namespace ConLecheX86.Prove.F9.PinsC.C16

variable [XHost] (A : ArmsI)

/-! ## The pin state inside the view -/

def PinRecsOK (ps : Pins.PinSt) (recs : List (BitVec 64)) : Prop :=
  recs.length = 2048 ∧ ps.parsed.size ≤ 8 ∧
    ∀ k (hk : k < ps.parsed.size), ConLecheX86.Prove.Pins.RecOK recs (256 * k) ps.parsed[k]

def blkAddr (W : BitVec 64) (k f : Nat) : BitVec 64 := W + BitVec.ofNat 64 (2048 * k + 128 + 128 * f)

/-! ## `dm_tp_check` -/

structure TCArgs where
  k : Nat
  f : Nat
  q : Pins.PinSetH

/-- The type pins of op `f` of a variant. -/
def tpsOf (q : Pins.PinSetH) (f : Nat) : List (Handle × Handle) := q.typePins.getD f []

def dmNeed : Nat := 1024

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

end ConLecheX86.Prove.F9.PinsC.C16
