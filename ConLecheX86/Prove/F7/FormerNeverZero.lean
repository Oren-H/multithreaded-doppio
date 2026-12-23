import ConLecheX86.Prove.F7.FnzBase
import ConLecheX86.Prove.F7.FnzModel
import ConLecheX86.Prove.F7.FnzFrame
import ConLecheX86.Prove.F7.KWalk
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F7.FormerNeverZero

open ConLecheX86.Prove.F7.FormerSortLoop
  (zext32 wpS_ent end_any tag_val tag_of tag_ne live_of_decode forall_kids2 ld_lo ld_hi)
open ConLecheX86.Prove.F7.FnzBase (CRest crec_cells EnvState crec_where lsnode)
open ConLecheX86.Prove.F7.FnzFrame (sub40_toNat frame40 FrameCells FrameS frame_rel40 t_of_s40 ret_mem40)

section Proof

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-! ## The cut table -/

omit [XHost] in
/-- A 32-bit load of a word's LOW half is the field `fld w 0 32`. -/
theorem lo32_read {w : BitVec 64} {v : Nat} (h : ConLecheX86.Prove.Store.fld w 0 32 = v) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = v := by
  simp only [ConLecheX86.Prove.Store.fld] at h
  simp only [BitVec.toNat_setWidth]
  have := w.isLt
  omega

omit [XHost] in
/-- A 32-bit load of a word's HIGH half is the field `fld w 32 32`. -/
theorem hi32_read {w : BitVec 64} {v : Nat} (h : ConLecheX86.Prove.Store.fld w 32 32 = v) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32))).toNat = v := by
  simp only [ConLecheX86.Prove.Store.fld] at h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
  have := w.isLt
  omega

/-- The signature of `former_never_zero`, as `formerNeverZeroC` gives it. -/
def sigFNZ : KSig FNZB Bool :=
  { regs := FNZB.regs, res := resB, xcells := FNZB.xcells, xacc := FNZB.xacc }

/-- Its model function at rank `n`. -/
def modelFNZ (n : Nat) : FNZB → EnvV → Bool → RM Bool :=
  fun y fe e => formerNeverZeroH fe e (K fe n e) y.cvT y.caps y.usL

/-- Its outcomes are `rmC`'s (`rmCX.outcome_eq`, by `rfl`). -/
theorem outcomeCL (n d : Nat) (a : KArgs (KView.withEnv W) FNZB) (F : SepProp) (ra : Int64)
    (t : MachineData) (st : MachineState) :
    (formerNeverZeroC W K n).Outcome d a F ra t st =
      (rmC (KView.withEnv W) sigFNZ (modelFNZ K n) n).Outcome d a F ra t st := rfl

inductive Cut where
  | entry
  | res (cur : Handle)
  | resend (r : Handle) (v : NodeE)
  | walk (r : Handle) (v : NodeE)

/-- What holds at the walk's loop head besides the memory: the frame, the four pinned registers, and the model
fact that the walk has not changed `piResultS` of the type. -/
def ResPre (n : Nat) (x : KArgs (KView.withEnv W) FNZB) (t : MachineData) (cur : Handle) (s : MachineData) :
    Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec = x.a.C ∧ s.regs.rbp.toBitVec = x.a.base ∧
  s.regs.r12.toBitVec = x.a.vs.addr t.regs.r15.toBitVec ∧ s.regs.r13.toBitVec.toNat = x.a.usL.length ∧
  s.regs.rax.toBitVec.toNat = cur ∧
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.φ ≤ n ∧ x.φ ≤ fuelTop ∧
  Red.piResultS x.σ.store x.a.cvT.type = Red.piResultS x.σ.store cur ∧ LiveE x.σ.store cur ∧
  KRep (KView.withEnv W) x.fe x.x x.σ ∧ KAcc (KView.withEnv W) x.S x.B x.x ∧
  FNZB.xi W x.a x.x ∧ x.a.vs.acc ∧ LiveE x.σ.store x.a.cvT.type ∧
  (∀ w ∈ x.a.usL, (x.σ.store.decodeL w).isSome)

/-- What holds where the walk has stopped (`former_never_zero__resend`): `rax` is the node `r` the model's
`piResultS` reads, `rcx` its tag, and `r` is not a `forallE` node. -/
def ResendPre (n : Nat) (x : KArgs (KView.withEnv W) FNZB) (t : MachineData) (r : Handle) (v : NodeE)
    (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec = x.a.C ∧ s.regs.rbp.toBitVec = x.a.base ∧
  s.regs.r12.toBitVec = x.a.vs.addr t.regs.r15.toBitVec ∧ s.regs.r13.toBitVec.toNat = x.a.usL.length ∧
  s.regs.rax.toBitVec.toNat = r ∧ s.regs.rcx.toBitVec.toNat = tagOf (.e v) ∧
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.φ ≤ n ∧ x.φ ≤ fuelTop ∧
  Red.piResultS x.σ.store x.a.cvT.type = some r ∧ x.σ.store.viewE? r = some v ∧
  (∀ a b, v ≠ .forallE a b) ∧
  KRep (KView.withEnv W) x.fe x.x x.σ ∧ KAcc (KView.withEnv W) x.S x.B x.x ∧
  FNZB.xi W x.a x.x ∧ x.a.vs.acc ∧ LiveE x.σ.store x.a.cvT.type ∧
  (∀ w ∈ x.a.usL, (x.σ.store.decodeL w).isSome)

def WalkPre (n : Nat) (x : KArgs (KView.withEnv W) FNZB) (t : MachineData) (r : Handle) (v : NodeE)
    (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec = x.a.C ∧ s.regs.rbp.toBitVec = x.a.base ∧
  s.regs.r12.toBitVec = x.a.vs.addr t.regs.r15.toBitVec ∧ s.regs.r13.toBitVec.toNat = x.a.usL.length ∧
  s.regs.rax.toBitVec.toNat = r ∧ s.regs.rcx.toBitVec.toNat = tagOf (.e v) ∧
  (∃ q0 : Nat,
    s.regs.rdi.toBitVec = (KLoc.env x.a.base (2 * q0 + 1)).addr t.regs.r15.toBitVec ∧
    s.regs.r8.toBitVec.toNat = x.a.cvT.lps.length ∧
    (KLoc.env x.a.base (2 * q0 + 1)).Holds x.x.img x.x.env
      (min x.a.cvT.lps.length x.a.usL.length) x.a.cvT.lps) ∧
  s.regs.rsi.toBitVec = x.a.vs.addr t.regs.r15.toBitVec ∧
  s.regs.rdx.toBitVec.toNat = min x.a.cvT.lps.length x.a.usL.length ∧
  x.a.vs.Holds x.x.img x.x.env (min x.a.cvT.lps.length x.a.usL.length) x.a.usL ∧
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.φ ≤ n ∧ x.φ ≤ fuelTop ∧
  Red.piResultS x.σ.store x.a.cvT.type = some r ∧ x.σ.store.viewE? r = some v ∧
  (∀ a b, v ≠ .forallE a b) ∧ (∀ u, v ≠ .sort u) ∧
  KRep (KView.withEnv W) x.fe x.x x.σ ∧ KAcc (KView.withEnv W) x.S x.B x.x ∧
  FNZB.xi W x.a x.x ∧ x.a.vs.acc ∧ LiveE x.σ.store x.a.cvT.type ∧
  (∀ w ∈ x.a.usL, (x.σ.store.decodeL w).isSome)

def cuts (n : Nat) (x : KArgs (KView.withEnv W) FNZB) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts Cut where
  lab
    | .entry => "former_never_zero"
    | .res _ => "former_never_zero__res"
    | .resend .. => "former_never_zero__resend"
    | .walk .. => "former_never_zero__walk"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (formerNeverZeroC W K n).args x s ∧
        (formerNeverZeroC W K n).acc x s
    | .res cur => ResPre W n x t cur
    | .resend r v => ResendPre W n x t r v
    | .walk r v => WalkPre W n x t r v
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((KCells (KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ x.a.vs.cells ∗
          memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .res _ => fun _ => SepProp.Satisfies (FrameCells ra t ∗
        ((KCells (KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ x.a.vs.cells ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat)) ∗ R))
    | .resend .. => fun _ => SepProp.Satisfies (FrameCells ra t ∗
        ((KCells (KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ x.a.vs.cells ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat)) ∗ R))
    | .walk .. => fun _ => SepProp.Satisfies (FrameCells ra t ∗
        ((KCells (KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ x.a.vs.cells ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .res cur => fun _ => cur + 4
    | .resend .. => fun _ => 2
    | .walk .. => fun _ => 1

/-! ## The entry: the guard, the four pushes, the arguments, `eax := cvT.type` -/

/-! ## The walk `former_never_zero__res`: `piResultS` of the type, one `forallE` body at a time -/

end Proof

end ConLecheX86.Prove.F7.FormerNeverZero
