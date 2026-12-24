import ConLecheX86.F2.Prove.F9.PinsC.ByteOpTests
import ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertifyModel
import ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertifyCode
import ConLecheX86.F2.Prove.F9.PinsC.NatOpCertify
import ConLecheX86.Hand.F2.Prove.F9.ArmsByteR

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Link (gN gE)
open ConLecheX86.Model.Builtin ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.F9.PinsC.NatOpCertify (CoreLaws FrameOK EqnAreaS getD_of_lt)

namespace ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC

/-! ## The slots -/

/-- The slot of the pinned type of the `o`-th byte array operation. -/
def tySlot : Nat → Nat
  | 0 => 1699
  | 1 => 1700
  | _ => 1698

/-- **What `byte_op_certify` reads from the table of built-in handles**, as facts of the table's ghost run: four names,
the operations' pinned types, their equations' areas; and the operations' names in the list of well-known names. -/
structure ByteFacts : Prop where
  uint8 : gN gH 98 = some uint8Name
  mod : gN gH 35 = some natModName
  bitVec : gN gH 1701 = some bitVecName
  fin : gN gH 1702 = some finName
  ty : ∀ o, o < 3 → gE gH (tySlot o) = some (byteOpTy (byteOpNames.getD o .anonymous))
  eqn : ∀ o, o < 3 → EqnArea gH (eqnBase (7 + o)) (byteOpEquations 0 (byteOpNames.getD o .anonymous))
  wk : ∀ o, o < 3 → (WkN.byteOpNames.getD o default).name = byteOpNames.getD o .anonymous

/-- The equations' area of the `o`-th operation in a store that the table's slots stand for. -/
theorem ByteFacts.area (hB : ByteFacts) {st : Store} {hs : List (BitVec 32)} (h : PinsOK st hs) (hc0 : st.ctx = []) {o : Nat}
    (ho : o < 3) : (byteOpEquations 0 (byteOpNames.getD o .anonymous)).length ≤ 7 ∧
      EqnAreaS st hs (eqnBase (7 + o)) (byteOpEquations 0 (byteOpNames.getD o .anonymous)) := by
  obtain ⟨h7, hc, hd⟩ := dec_eqnArea h hc0 (hB.eqn o ho)
  refine ⟨h7, hc, fun e he => ?_⟩
  generalize byteOpEquations 0 (byteOpNames.getD o .anonymous) = L at hc hd he ⊢
  have hq : L[e]? = some (L.getD e (default, default)) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he, Option.getD_some]
  exact hd e _ hq

/-! ## The cut table -/

variable [XHost] (A : ArmsIR) (F : Wk → EnvV → CInfoH → WM A.C.CS Unit)

/-- A test of the environment that the entry's view stands for came out true. -/
def EnvT (x : AArgsR A (RecK × Nat)) (φ : Env → Bool) : Prop :=
  ∃ env, (fvxR A x).decode (stOR A x.σ) = some env ∧ φ env = true

def preTower (o : Nat) (env : Env) : Bool :=
  if o = 1 then byteArraySupported env
  else natLitSupported env && uint8TyOk (env.find? uint8Name) && (env.find? natModName).isSome

/-- Both environment tests of the check. -/
def envOk (N : Name) (env : Env) : Bool := byteOpGuard env N && byteOpTowerOk env N

/-- The ghost facts kept through the tests: the state is the entry's, its layout grown. -/
structure Mid (x : AArgsR A (RecK × Nat)) (cv : CValH) (N : Name) (g : A.G) : Prop where
  o3 : x.a.2 < 3
  nN : N = byteOpNames.getD x.a.2 .anonymous
  wf : (stOR A x.σ).WF
  dN : (stOR A x.σ).decodeN cv.name = some N
  grows : A.Grows x.σ x.g x.σ g
  lo : A.LoOK g x.lo
  fv : A.fv x.σ g = fvxR A x

structure Keep (x : AArgsR A (RecK × Nat)) (cv : CValH) (N : Name) (σ : DS A.C) (g : A.G) : Prop where
  o3 : x.a.2 < 3
  nN : N = byteOpNames.getD x.a.2 .anonymous
  wf : (stOR A x.σ).WF
  dN : (stOR A x.σ).decodeN cv.name = some N
  envs : EnvT A x (envOk N)
  lps : cv.lps = []
  ty : (stOR A x.σ).decodeE cv.type = some (byteOpTy N)
  core : σ = { x.σ with core := σ.core }
  grows : A.Grows x.σ x.g σ g
  lo : A.LoOK g x.lo
  fv : A.fv σ g = fvxR A x

/-- The registers between the prologue and the epilogue that no block changes. -/
def BaseRegs (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec + 104#64 = t.regs.rsp.toBitVec ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s

/-- The registers at both loop heads. -/
def HeadRegs (x : AArgsR A (RecK × Nat)) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec + 104#64 = t.regs.rsp.toBitVec ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s ∧ s.regs.rbx.toBitVec = x.d.db + BitVec.ofNat 64 (32 * x.a.1.k) ∧
    s.regs.r12.toBitVec = x.S + BitVec.ofNat 64 (14336 + 64 * (7 + x.a.2))

inductive Cut (St G : Type)
  | entry
  | ofnat (g : G) (fw : List (BitVec 64))
  | tower (g : G) (fw : List (BitVec 64))
  | stored (g : G) (fw : List (BitVec 64))
  | typ (g : G) (fw : List (BitVec 64))
  | subst (σ : St) (g : G) (ps : List (Handle × Handle)) (fw : List (BitVec 64))
  | cert (σ1 σ : St) (g : G) (ps : List (Handle × Handle)) (e : Nat) (fw : List (BitVec 64))

/-- **The cut table**: `N` is the operation's name, `L` the list of its equations. -/
def cuts (x : AArgsR A (RecK × Nat)) (cv : CValH) (v : Handle) (N : Name) (L : List (Expr × Expr)) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts (Cut (DS A.C) A.G) where
  lab
    | .entry => "byte_op_certify"
    | .ofnat .. => "byte_op_certify__ofnat"
    | .tower .. => "byte_op_certify__tower"
    | .stored .. => "byte_op_certify__stored"
    | .typ .. => "byte_op_certify__type"
    | .subst .. => "byte_op_certify__subst"
    | .cert .. => "byte_op_certify__cert"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8
    | .ofnat g fw => fun s => BaseRegs t s ∧ s.regs.rbx.toBitVec = BitVec.ofNat 64 x.a.1.k ∧
        s.regs.r12.toBitVec = BitVec.ofNat 64 x.a.2 ∧ Mid A x cv N g ∧ fw.length = 9 ∧ x.a.2 = 2
    | .tower g fw => fun s => BaseRegs t s ∧ s.regs.rbx.toBitVec = BitVec.ofNat 64 x.a.1.k ∧
        s.regs.r12.toBitVec = BitVec.ofNat 64 x.a.2 ∧ Mid A x cv N g ∧ fw.length = 9 ∧ x.a.2 ≠ 0 ∧
        EnvT A x (preTower x.a.2)
    | .stored g fw => fun s => BaseRegs t s ∧ s.regs.rbx.toBitVec = BitVec.ofNat 64 x.a.1.k ∧
        s.regs.r12.toBitVec = BitVec.ofNat 64 x.a.2 ∧ Mid A x cv N g ∧ fw.length = 9 ∧ EnvT A x (envOk N)
    | .typ g fw => fun s => BaseRegs t s ∧ s.regs.rbx.toBitVec = x.d.db + BitVec.ofNat 64 (32 * x.a.1.k) ∧
        s.regs.r13.toBitVec = BitVec.ofNat 64 (14336 + 64 * (7 + x.a.2)) ∧ Mid A x cv N g ∧ fw.length = 9 ∧
        EnvT A x (envOk N) ∧ cv.lps = [] ∧
        (stOR A x.σ).decodeE (s.regs.rax.toBitVec.setWidth 32).toNat = some (byteOpTy N)
    | .subst σ g ps fw => fun s => HeadRegs A x t s ∧ Keep A x cv N σ g ∧
        s.regs.rbp.toBitVec = BitVec.ofNat 64 ps.length ∧
        s.regs.r13.toBitVec = BitVec.ofNat 64 L.length ∧
        ps.length ≤ L.length ∧
        SubInvL A.C L cv.name v x.σ.core ps.length ps σ.core ∧
        (∀ p ∈ ps, (A.LiveH σ p.1 ∧ ((A.C.store σ.core).decodeE p.1).isSome) ∧
          (A.LiveH σ p.2 ∧ ((A.C.store σ.core).decodeE p.2).isSome)) ∧ FrameOK fw ps ∧
        (∃ w, (stOR A σ).node? v = some (.e w))
    | .cert σ1 σ g ps e fw => fun s => HeadRegs A x t s ∧ Keep A x cv N σ g ∧
        s.regs.rbp.toBitVec = BitVec.ofNat 64 e ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 ps.length ∧
        e ≤ ps.length ∧ ps.length ≤ 7 ∧
        NatPins.natEqsH.goF2 A.C cv.name v L x.σ.core = .ok (ps, σ1.core) ∧
        CertInvD A.C (fvxR A x) 3 ps σ1.core e σ.core ∧
        (∀ p ∈ ps, (A.LiveH σ p.1 ∧ ((A.C.store σ.core).decodeE p.1).isSome) ∧
          (A.LiveH σ p.2 ∧ ((A.C.store σ.core).decodeE p.2).isSome)) ∧ FrameOK fw ps
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((byteOpCR A F).pre x t.noMem ∗ R))
    | .ofnat g fw => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 104#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 96#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 88#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 80#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄* fw) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗
        (ACellsR A x.S x.B x.d x.σ g ∗ R))
    | .tower g fw => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 104#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 96#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 88#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 80#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄* fw) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗
        (ACellsR A x.S x.B x.d x.σ g ∗ R))
    | .stored g fw => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 104#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 96#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 88#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 80#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄* fw) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗
        (ACellsR A x.S x.B x.d x.σ g ∗ R))
    | .typ g fw => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 104#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 96#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 88#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 80#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄* fw) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗
        (ACellsR A x.S x.B x.d x.σ g ∗ R))
    | .subst σ g _ fw => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 104#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 96#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 88#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 80#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄* fw) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗
        (ACellsR A x.S x.B x.d σ g ∗ R))
    | .cert _ σ g _ _ fw => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 104#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 96#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 88#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 80#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄* fw) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗
        (ACellsR A x.S x.B x.d σ g ∗ R))
  meas
    | .entry => fun _ => 100
    | .ofnat .. => fun _ => 95
    | .tower .. => fun _ => 90
    | .stored .. => fun _ => 80
    | .typ .. => fun _ => 70
    | .subst _ _ ps _ => fun _ => 20 - ps.length
    | .cert _ _ _ _ e _ => fun _ => 8 - e

end ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify
