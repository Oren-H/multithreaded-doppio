import ConLecheX86.F2.Prove.F7.Infer.GuardOpened
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Infer.Guard
open_if_ns ConLecheX86.Prove.F7.Infer.Guard ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7 ConLecheX86.Prove

open ConLecheX86.Prove.F7.Infer

/-! ## The cut table -/

section Machine
variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The phase weight of the measures (every inner measure is below `2^32`). -/
def PW : Nat := 17179869184

/-- The saved registers, the return cell and the four argument words of the frame (`t` the entry, `b = rsp - 88`
the locals' base), the depth `r8` at `b + 40`; `[b + 32, b + 40)` and `[b + 48, b + 56)` free. -/
def FrameG (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 88#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ ((t.regs.rsp.toBitVec - 80#64) ↦₆₄ t.regs.rsi.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 72#64) ↦₆₄ t.regs.rdx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 64#64) ↦₆₄ t.regs.rcx.toBitVec) ∗
    memRegion (t.regs.rsp.toBitVec - 56#64) 8 ∗ ((t.regs.rsp.toBitVec - 48#64) ↦₆₄ t.regs.r8.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 8

/-- What every cut after the entry carries of the entry (`t`), the ghost `y`, and the structure's record. -/
structure GFix (n : Nat) (y : KArgs (KView.withEnv W) GArg) (t : MachineData) (o : Nat) (cvT : CValH)
    (caps : IndCapsH) : Prop where
  S : t.regs.r14.toBitVec = y.S
  B : t.regs.r15.toBitVec = y.B
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  room : y.lim.toNat ≤ t.regs.rsp.toBitVec.toNat
  area : StackArea y.lo t.regs.rsp.toBitVec
  lo : y.lo.toNat + cStackSlack ≤ y.lim.toNat
  top : y.φ ≤ fuelTop
  rank : y.φ ≤ n
  regs : GArg.regs y.σ y.a t
  rep : KRep (KView.withEnv W) y.fe y.x y.σ
  tab : TableAt (envOf y.x) y.a.tb y.a.A y.a.C (envOf y.x).eb
  ilt : y.a.i < y.a.tb.numFields
  types : GuardTypes y.fe y.σ.store
  ctor : GuardC3 y.σ.store y.a
  acc : KAcc (KView.withEnv W) y.S y.B y.x
  hC : y.a.C = (envOf y.x).eb + BitVec.ofNat 64 (8 * o)
  found : y.fe.findV y.σ.store y.a.tb.structName = some (.indInfo cvT caps)
  crec : CRecOK (envOf y.x).ews (envOf y.x).et o (.indInfo cvT caps)

/-- `FrameG` after `movq %rax, 32(%rsp)` (the guard sort's level handle `g` at `t.rsp - 56`). -/
def FrameG2 (ra : Int64) (t : MachineData) (g : Nat) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 88#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ ((t.regs.rsp.toBitVec - 80#64) ↦₆₄ t.regs.rsi.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 72#64) ↦₆₄ t.regs.rdx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 64#64) ↦₆₄ t.regs.rcx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 56#64) ↦₆₄ BitVec.ofNat 64 g) ∗ ((t.regs.rsp.toBitVec - 48#64) ↦₆₄ t.regs.r8.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 8

/-- The cuts. -/
inductive Cut where
  | entry
  | gres (o : Nat) (cvT : CValH) (caps : IndCapsH) (h : Handle)
  /-- the pi walk's end `h` (not a `forallE`; its node `v`, tag in `rcx`) -/
  | gresend (o : Nat) (cvT : CValH) (caps : IndCapsH) (h : Handle) (v : NodeE)
  /-- the structure's type ends in a non-sort `r`: the former's path -/
  | gformer (o : Nat) (cvT : CValH) (caps : IndCapsH) (r : Handle)
  /-- the guard sort found (`g` decoding to `gs` at `σ1`): the constructor's type next -/
  | grows (o : Nat) (cvT : CValH) (caps : IndCapsH) (σ1 : RState) (x1 : KImg (KView.withEnv W)) (φ1 : Nat)
      (g : Handle) (gs : Level)
  /-- the early return (`infer_guard__gok`): the model has answered `.ok ((), σ1)` -/
  | gok (o : Nat) (cvT : CValH) (caps : IndCapsH) (σ1 : RState) (x1 : KImg (KView.withEnv W)) (φ1 : Nat)

/-- The model of `infer_guard` at the ghost `y`. -/
noncomputable def gM (n : Nat) (y : KArgs (KView.withEnv W) GArg) : RM Unit :=
  checkProjGuardHF2 (K y.fe n y.e) y.fe y.a.D (y.a.tb.entryH y.a.i) y.a.us

/-- What every cut after the entry has of the registers. -/
def GRegs (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88#64 ∧ s.df = false ∧ Kept t s ∧ s.regs.r14 = t.regs.r14 ∧
    s.regs.r15 = t.regs.r15 ∧ s.regs.r12 = t.regs.r12

def cuts (n : Nat) (y : KArgs (KView.withEnv W) GArg) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut W) where
  lab
    | .entry => "infer_guard"
    | .gres .. => "infer_guard__gres"
    | .gresend .. => "infer_guard__gresend"
    | .gformer .. => "infer_guard__gformer"
    | .grows .. => "infer_guard__grows"
    | .gok .. => "infer_guard__gok"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs = t.regs ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (guardC2 W K n).args y s ∧
        (guardC2 W K n).acc y s
    | .gres o cvT caps h => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88#64 ∧ s.df = false ∧
        Kept t s ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.regs.r12 = t.regs.r12 ∧
        GFix W n y t o cvT caps ∧ s.regs.rax.toBitVec.toNat = h ∧ LiveE y.σ.store h ∧
        Red.piResultS y.σ.store cvT.type = Red.piResultS y.σ.store h
    | .gresend o cvT caps h v => fun s => GRegs t s ∧ GFix W n y t o cvT caps ∧
        s.regs.rax.toBitVec.toNat = h ∧ s.regs.rcx.toBitVec.toNat = tagOf (.e v) ∧ y.σ.store.viewE? h = some v ∧
        (∀ a b, v ≠ .forallE a b) ∧ Red.piResultS y.σ.store cvT.type = some h
    | .gformer o cvT caps r => fun s => GRegs t s ∧ GFix W n y t o cvT caps ∧
        Red.piResultS y.σ.store cvT.type = some r ∧
        ∃ v, y.σ.store.viewE? r = some v ∧ ∀ u, v ≠ .sort u
    | .grows o cvT caps σ1 x1 φ1 g gs => fun s => GRegs t s ∧ GFix W n y t o cvT caps ∧
        gM W K n y y.σ = checkProjRowsHF2 (K y.fe n y.e) y.fe y.a.D (y.a.tb.entryH y.a.i) y.a.us gs σ1 ∧
        σ1.store.decodeL g = some gs ∧ g < 2 ^ 32 ∧ Level.zeronessOf gs ≠ .never ∧
        KRep (KView.withEnv W) y.fe x1 σ1 ∧ KGeom (KView.withEnv W) y.x x1 ∧ y.σ.store.Ext σ1.store ∧ φ1 ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ1.store y.x.img x1.img
    | .gok o cvT caps σ1 x1 φ1 => fun s => GRegs t s ∧ GFix W n y t o cvT caps ∧ gM W K n y y.σ = .ok ((), σ1) ∧
        KRep (KView.withEnv W) y.fe x1 σ1 ∧ KGeom (KView.withEnv W) y.x x1 ∧ y.σ.store.Ext σ1.store ∧ φ1 ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ1.store y.x.img x1.img
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((guardC2 W K n).pre y t.noMem ∗ R))
    | .gres .. | .gresend .. | .gformer .. => fun _ => SepProp.Satisfies (FrameG ra t ∗
        ((KCells (KView.withEnv W) y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗
          memRegion y.lo ((t.regs.rsp.toBitVec - 88#64).toNat - y.lo.toNat)) ∗ R))
    | .gok _ _ _ _ x1 φ1 => fun _ => SepProp.Satisfies (FrameG ra t ∗
        ((KCells (KView.withEnv W) y.S y.B x1 ∗ KnotWords y.S y.lim φ1 y.e ∗
          memRegion y.lo ((t.regs.rsp.toBitVec - 88#64).toNat - y.lo.toNat)) ∗ R))
    | .grows _ _ _ _ x1 φ1 g _ => fun _ => SepProp.Satisfies (FrameG2 ra t g ∗
        ((KCells (KView.withEnv W) y.S y.B x1 ∗ KnotWords y.S y.lim φ1 y.e ∗
          memRegion y.lo ((t.regs.rsp.toBitVec - 88#64).toNat - y.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 8 * PW
    | .gres _ _ _ h => fun _ => 7 * PW + h
    | .gresend .. => fun _ => 6 * PW + 1
    | .gformer .. => fun _ => 6 * PW
    | .grows .. => fun _ => 5 * PW
    | .gok .. => fun _ => 0

end Machine

end ConLecheX86.F2.Prove.F7.Infer.Guard
