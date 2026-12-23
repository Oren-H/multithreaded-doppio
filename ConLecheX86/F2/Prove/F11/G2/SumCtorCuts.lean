import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Compose.Bridge.OpenPisEC
import ConLecheX86Text.F2
import ConLecheX86.Prove.F11.G2.SumCtorCuts
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G2.SumCtor
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2

open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Leaf
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F11.G2.SumCtor (b0 b1 b2 b4 b5 b6 am_get_bind am_bind_ok am_bind_inv am_pure_inv am_pure_eq
  am_unwrap am_fail_ne viewApp_eq viewFVarTy_eq etag tagOf_eq tagOf_none getAppFn_ro getAppArgs_ro fvarTypeD_fvar
  structDomsB_ok zx wpS_ent' roAcc_rd ro_agree sms sc St)

def b3 : Program := ⸨prog|
ib_check_sum_ctor__doms:
  movl 8(%r12), %eax
  cmpq %rax, %rbx
  je ib_check_sum_ctor__doms_done
  movq 16(%rsp), %rax
  movl (%rax,%rbx,4), %eax
  movl 12(%r15,%rax,4), %edi
  callq consts_resolve
  testl %eax, %eax
  je cl_decline
  incq %rbx
  jmp ib_check_sum_ctor__doms⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_check_sum_ctor := by rfl

/-! ## The model, step by step -/

section Model

variable {σ : Type} [I : IndCtx σ]

/-! ### The two resolution loops, one element at a time -/

/-- What the field-domain loop has done after `j` fields. -/
def DoneF (fe : EnvV) (xs : List Handle) (s0 : σ) (j : Nat) (sj : σ) : Prop :=
  ∀ s', fieldDomsResolveF2 fe (xs.drop j) sj = .ok (true, s') → fieldDomsResolveF2 fe xs s0 = .ok (true, s')

theorem DoneF.zero (fe : EnvV) (xs : List Handle) (s0 : σ) : DoneF fe xs s0 0 s0 := by
  intro s' h; simpa using h

theorem DoneF.step {fe : EnvV} {xs : List Handle} {s0 sj sk : σ} {j : Nat} (hj : j < xs.length)
    (hd : DoneF fe xs s0 j sj) {i ty : Handle} (hv : (I.store sj).viewE? xs[j] = some (.fvar i ty))
    (hc : constsResolveFFastF2 fe ty sj = .ok (true, sk)) : DoneF fe xs s0 (j + 1) sk := by
  intro s' h
  apply hd
  rw [List.drop_eq_getElem_cons hj]
  rw [fieldDomsResolveF2.eq_2]
  rw [am_bind_ok (fvarTypeD_fvar hv), am_bind_ok hc]
  exact h

theorem DoneF.last {fe : EnvV} {xs : List Handle} {s0 sn : σ} (hd : DoneF fe xs s0 xs.length sn) :
    fieldDomsResolveF2 fe xs s0 = .ok (true, sn) :=
  hd sn (by rw [List.drop_length]; rfl)

/-- What the index loop has done after `j` index arguments. -/
def DoneI (fe : EnvV) (xs : List Handle) (s0 : σ) (j : Nat) (sj : σ) : Prop :=
  ∀ s', idxArgsResolveF2 fe (xs.drop j) sj = .ok (true, s') → idxArgsResolveF2 fe xs s0 = .ok (true, s')

theorem DoneI.zero (fe : EnvV) (xs : List Handle) (s0 : σ) : DoneI fe xs s0 0 s0 := by
  intro s' h; simpa using h

theorem DoneI.step {fe : EnvV} {xs : List Handle} {s0 sj sk : σ} {j : Nat} (hj : j < xs.length)
    (hd : DoneI fe xs s0 j sj) (hc : constsResolveFFastF2 fe xs[j] sj = .ok (true, sk)) :
    DoneI fe xs s0 (j + 1) sk := by
  intro s' h
  apply hd
  rw [List.drop_eq_getElem_cons hj]
  rw [idxArgsResolveF2.eq_2]
  rw [am_bind_ok hc]
  exact h

theorem DoneI.last {fe : EnvV} {xs : List Handle} {s0 sn : σ} (hd : DoneI fe xs s0 xs.length sn) :
    idxArgsResolveF2 fe xs s0 = .ok (true, sn) :=
  hd sn (by rw [List.drop_length]; rfl)

/-! ### The whole run -/

/-- **The model's run of `checkSumCtor`, step by step** (the text's order). -/
theorem model_run {mode : ConLeche.CheckMode} {fe : EnvV} {T : Handle} {lps : List Handle} {nP nIdx : Nat}
    {resSort : Handle} {isProp large : Bool} {cvC : CValH} {nF : Nat} {cvTa : CValH}
    {σ0 σ1 σ3 σ4 σ5 σ6 σ7 σ8 σ9 σ12 σ13 σf : σ} {ds : List Handle} {cbody : Handle}
    {cq tq xq : List Handle × Handle} {us hd : Handle} {xargs : List Handle}
    (h1 : Ind.checkConstantVal mode fe cvC false false false σ0 = .ok ((), σ1))
    (h2 : stripPis (nP + nF) cvC.type σ1 = .ok (some (ds, cbody), σ1))
    (h3 : structCtorResidOkMkF2 T lps nP nF nIdx cbody σ1 = .ok (true, σ3))
    (h4 : openPisAtFvarsFF2 nP cvC.type 0 σ3 = .ok (some cq, σ4))
    (h5 : openPisAtFvarsFF2 nP cvTa.type 0 σ4 = .ok (some tq, σ5))
    (h6 : Leaf.structDomsM mode fe 0 cq.1 tq.1 nP σ5 = .ok (true, σ6))
    (h7 : openPisAtFvarsFF2 nF cq.2 nP σ6 = .ok (some xq, σ7))
    (h8 : paramLevelsMkF2 lps σ7 = .ok (us, σ8))
    (h9 : internEF2 (.const T us) σ8 = .ok (hd, σ9))
    (h10 : getAppFn coreWalkFuel xq.2 σ9 = .ok (hd, σ9))
    (h11 : getAppArgs coreWalkFuel xq.2 σ9 = .ok (xargs, σ9))
    (h12 : xargs.take nP = cq.1) (h12' : xargs.length = nP + nIdx)
    (h13 : fieldDomsResolveF2 fe xq.1 σ9 = .ok (true, σ12))
    (h14 : idxArgsResolveF2 fe (xargs.drop nP) σ12 = .ok (true, σ13))
    (h15 : checkStructFieldSortsIF2 mode fe isProp large resSort nP xq.1 (xargs.drop nP) nF σ13 = .ok ((), σf)) :
    checkSumCtorMkF2 mode fe fe T lps nP nIdx resSort isProp large cvC nF cvTa σ0 = .ok ((), σf) := by
  obtain ⟨tdoms, σa, h6a, h6b⟩ := am_bind_inv h6
  have h6c := structDomsB_ok mode fe 0 cq.1 tdoms nP σa σ6 h6b
  unfold checkSumCtorMkF2
  rw [am_bind_ok h1, am_bind_ok h2]
  rw [am_bind_ok (am_unwrap (ds, cbody) _ σ1)]
  dsimp only
  rw [am_bind_ok h3]
  simp only [↓reduceIte]
  rw [am_bind_ok h4, am_bind_ok (am_unwrap cq _ σ4), am_bind_ok h5, am_bind_ok (am_unwrap tq _ σ5), am_bind_ok h6a,
    am_bind_ok h6c, am_bind_ok h7, am_bind_ok (am_unwrap xq _ σ7), am_bind_ok h8, am_bind_ok h9, am_bind_ok h10,
    am_bind_ok h11]
  rw [ite_eq_left (by rw [h12, h12']; simp)]
  rw [am_bind_ok h13]
  simp only [↓reduceIte]
  rw [am_bind_ok h14]
  simp only [↓reduceIte]
  exact h15

end Model

/-! ## The cut table -/

section Proof

variable [XHost] (T : TierI)

/-- **The model's run up to the spine** (`model_run`'s steps 1-11 and its length facts): the constant check, the
strip, the result shape, the three opened telescopes, the domains, the family's head, the residual's head and
arguments. -/
def PreM {σ : Type} [IndCtx σ] (mode : ConLeche.CheckMode) (fe : EnvV) (T : Handle) (lps : List Handle)
    (nP nIdx : Nat) (cvC : CValH) (nF : Nat) (cvTa : CValH) (σ0 : σ) (cq xq : List Handle × Handle) (hd : Handle)
    (σ9 : σ) (xargs : List Handle) : Prop :=
  ∃ (σ1 σ3 σ4 σ5 σ6 σ7 σ8 : σ) (ds : List Handle) (cbody : Handle) (tq : List Handle × Handle) (us : Handle),
    Ind.checkConstantVal mode fe cvC false false false σ0 = .ok ((), σ1) ∧
    stripPis (nP + nF) cvC.type σ1 = .ok (some (ds, cbody), σ1) ∧
    structCtorResidOkMkF2 T lps nP nF nIdx cbody σ1 = .ok (true, σ3) ∧
    openPisAtFvarsFF2 nP cvC.type 0 σ3 = .ok (some cq, σ4) ∧
    openPisAtFvarsFF2 nP cvTa.type 0 σ4 = .ok (some tq, σ5) ∧
    Leaf.structDomsM mode fe 0 cq.1 tq.1 nP σ5 = .ok (true, σ6) ∧
    openPisAtFvarsFF2 nF cq.2 nP σ6 = .ok (some xq, σ7) ∧
    paramLevelsMkF2 lps σ7 = .ok (us, σ8) ∧
    internEF2 (.const T us) σ8 = .ok (hd, σ9) ∧
    getAppFn coreWalkFuel xq.2 σ9 = .ok (hd, σ9) ∧
    getAppArgs coreWalkFuel xq.2 σ9 = .ok (xargs, σ9) ∧
    xargs.length = nP + nIdx ∧ cq.1.length = nP ∧ xq.1.length = nF ∧
    3 * (nP + nF) < 2 ^ 32

omit [XHost] in
/-- **The whole model run from `PreM`, the pins, the two resolution loops and the field sorts.** -/
theorem model_of_pre {σ : Type} [IndCtx σ] {mode : ConLeche.CheckMode} {fe : EnvV} {T : Handle}
    {lps : List Handle} {nP nIdx : Nat} {resSort : Handle} {isProp large : Bool} {cvC : CValH} {nF : Nat}
    {cvTa : CValH} {σ0 σ9 σ12 σ13 σf : σ} {cq xq : List Handle × Handle} {hd : Handle} {xargs : List Handle}
    (hp : PreM mode fe T lps nP nIdx cvC nF cvTa σ0 cq xq hd σ9 xargs) (hpins : xargs.take nP = cq.1)
    (h13 : fieldDomsResolveF2 fe xq.1 σ9 = .ok (true, σ12))
    (h14 : idxArgsResolveF2 fe (xargs.drop nP) σ12 = .ok (true, σ13))
    (h15 : checkStructFieldSortsIF2 mode fe isProp large resSort nP xq.1 (xargs.drop nP) nF σ13 = .ok ((), σf)) :
    checkSumCtorMkF2 mode fe fe T lps nP nIdx resSort isProp large cvC nF cvTa σ0 = .ok ((), σf) := by
  obtain ⟨σ1, σ3, σ4, σ5, σ6, σ7, σ8, ds, cbody, tq, us, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hl, -, -⟩ := hp
  exact model_run h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hpins hl h13 h14 h15

/-- The ghost of a loop head: the straight part's results, the loop index, the model state, the image, the fuel
word. -/
structure G (T : TierI) where
  st : St
  j : Nat
  σ : RState
  x : KImg T.V
  φ : Nat

inductive Cut (T : TierI) | entry | pins (g : G T) | doms (g : G T) | idx (g : G T)

/-- **The facts every loop head shares** (registers, records, model, image). -/
def Base (nd : Nat) (a : IArgs T SumA) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 88#64 ∧
    s.regs.rbp.toBitVec = MsAddr g.st.hdr a.a.i ∧ s.regs.r12.toBitVec = CsAddr g.st.hdr g.st.e a.a.j ∧
    s.regs.r13.toBitVec.toNat = a.a.p.nP ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (sumC T nd).args a s0 ∧ (sumC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    InRO a.a.R a.a.pa g.st.hdr ∧ ShapeHdr a.a.R a.a.b a.a.p g.st.hdr ∧
    InRO a.a.R (MsAddr g.st.hdr a.a.i) g.st.e ∧ g.st.e.length = 5 ∧ (hi32 g.st.e 1).toNat = (sms a.a).nIdx ∧
    InRO a.a.R (CsAddr g.st.hdr g.st.e a.a.j) g.st.cw ∧ g.st.cw.length = 3 ∧ (lo32 g.st.cw 1).toNat = (sc a.a).2 ∧
    @PreM RState T.I a.a.mode a.fe (sms a.a).cvT.name a.a.p.lps a.a.p.nP (sms a.a).nIdx (sc a.a).1 (sc a.a).2 (sms a.a).cvT a.σ
      g.st.cq g.st.xq g.st.hd g.st.σ9 g.st.xargs ∧
    (∀ f ∈ g.st.xq.1, ∃ i ty, g.st.σ9.store.viewE? f = some (.fvar i ty) ∧ LiveE g.st.σ9.store ty) ∧
    (∀ f ∈ g.st.cq.1, LiveE g.st.σ9.store f) ∧ (∀ h ∈ g.st.xargs, LiveE g.st.σ9.store h) ∧
    a.σ.store.Ext g.st.σ9.store ∧ g.st.σ9.store.Ext g.σ.store ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat ≤ g.st.cqL.toNat ∧ g.st.cqL.toNat + 4 * a.a.p.nP ≤ g.st.xqL.toNat ∧
    g.st.xqL.toNat + 4 * (sc a.a).2 ≤ g.st.A.toNat ∧ g.st.A.toNat + 4 * (a.a.p.nP + (sms a.a).nIdx) ≤ g.st.rtN.toNat ∧
    IbRoomOK a.rb g.st.rtN a.rl ∧
    g.x.env = a.x.env

/-- **The memory of every loop head**: the return cell, the four pushed words, the seven locals (`c48` the cell at
`48(%rsp)`: free before the pins are done, `resSort` after), the image, the room with the three lists, the stack
below `rsp`, the frame. -/
def LoopMem (a : IArgs T SumA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) (c48 : SepProp) : SepProp :=
  ((s.regs.rsp.toBitVec + 88#64) ↦₆₄ ra.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 80#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.r13.toBitVec) ∗ c48 ∗
    ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ BitVec.ofNat 64 g.st.hd) ∗
    ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 g.st.xq.2) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ g.st.A) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ g.st.xqL) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ g.st.cqL) ∗
    (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 (a.a.isProp.toNat + 2 * a.a.p.large.toNat)) ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.st.rtN a.rl ∗
    ROCells a.a.R ∗ a.a.b.cells ∗
    memRegion a.rt (g.st.cqL.toNat - a.rt.toNat) ∗ IbList g.st.cqL (u32s g.st.cq.1) ∗
    memRegion (g.st.cqL + BitVec.ofNat 64 (4 * a.a.p.nP)) (g.st.xqL.toNat - (g.st.cqL.toNat + 4 * a.a.p.nP)) ∗
    IbList g.st.xqL (u32s g.st.xq.1) ∗
    memRegion (g.st.xqL + BitVec.ofNat 64 (4 * (sc a.a).2)) (g.st.A.toNat - (g.st.xqL.toNat + 4 * (sc a.a).2)) ∗
    IbList g.st.A (u32s g.st.xargs) ∗
    memRegion (g.st.A + BitVec.ofNat 64 (4 * (a.a.p.nP + (sms a.a).nIdx)))
      (g.st.rtN.toNat - (g.st.A.toNat + 4 * (a.a.p.nP + (sms a.a).nIdx))) ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

def PinsRegs (nd : Nat) (a : IArgs T SumA) (t s : MachineData) (g : G T) : Prop :=
  Base T nd a t s g ∧ s.regs.rbx.toBitVec = a.a.pa ∧ s.regs.rsi.toBitVec = g.st.A ∧
    s.regs.rdi.toBitVec = g.st.cqL ∧ s.regs.rcx.toBitVec.toNat = g.j ∧ g.j ≤ a.a.p.nP ∧
    (∀ i, i < g.j → g.st.xargs[i]? = g.st.cq.1[i]?) ∧ g.σ = g.st.σ9

def DomsRegs (nd : Nat) (a : IArgs T SumA) (t s : MachineData) (g : G T) : Prop :=
  Base T nd a t s g ∧ s.regs.rbx.toBitVec.toNat = g.j ∧ g.j ≤ (sc a.a).2 ∧ g.st.xargs.take a.a.p.nP = g.st.cq.1 ∧
    @DoneF RState T.I a.fe g.st.xq.1 g.st.σ9 g.j g.σ

def IdxRegs (nd : Nat) (a : IArgs T SumA) (t s : MachineData) (g : G T) : Prop :=
  Base T nd a t s g ∧ s.regs.rbx.toBitVec.toNat = g.j ∧ g.j ≤ (sms a.a).nIdx ∧
    g.st.xargs.take a.a.p.nP = g.st.cq.1 ∧
    ∃ σ12 : RState, @fieldDomsResolveF2 RState T.I a.fe g.st.xq.1 g.st.σ9 = .ok (true, σ12) ∧
      @DoneI RState T.I a.fe (g.st.xargs.drop a.a.p.nP) σ12 g.j g.σ

def cuts (nd : Nat) (a : IArgs T SumA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_check_sum_ctor"
    | .pins _ => "ib_check_sum_ctor__pins"
    | .doms _ => "ib_check_sum_ctor__doms"
    | .idx _ => "ib_check_sum_ctor__idx"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (sumC T nd).args a s ∧ (sumC T nd).acc a s
    | .pins g => fun s => PinsRegs T nd a t s g
    | .doms g => fun s => DomsRegs T nd a t s g
    | .idx g => fun s => IdxRegs T nd a t s g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((sumC T nd).pre a t.noMem ∗ R))
    | .pins g => fun s => SepProp.Satisfies (LoopMem T a R ra t s g (memRegion (s.regs.rsp.toBitVec + 48#64) 8))
    | .doms g => fun s => SepProp.Satisfies (LoopMem T a R ra t s g
        ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ BitVec.ofNat 64 a.a.p.resSort))
    | .idx g => fun s => SepProp.Satisfies (LoopMem T a R ra t s g
        ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ BitVec.ofNat 64 a.a.p.resSort))
  meas
    | .entry => fun _ => 2 ^ 64
    | .pins g => fun _ => 2 ^ 63 + (a.a.p.nP - g.j)
    | .doms g => fun _ => 2 ^ 62 + ((sc a.a).2 - g.j)
    | .idx g => fun _ => (sms a.a).nIdx - g.j

end Proof

end ConLecheX86.F2.Prove.F11.G2.SumCtor
