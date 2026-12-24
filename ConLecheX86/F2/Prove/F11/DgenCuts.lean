-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.Code.IbGenRecCheck
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.M4b.GenRec
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.DgenCtorsLink
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Dgen
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen

open_if_ns ConLecheX86.F2.Prove.F11

/-! ## The frame -/

/-- `n` 8-byte cells below `r`, lowest first, then `F`. -/
def downCells (r : BitVec 64) : Nat → SepProp → SepProp
  | 0, F => F
  | n + 1, F => memRegion (r - BitVec.ofNat 64 (8 * (n + 1))) 8 ∗ downCells r n F

theorem downCells_front (r : BitVec 64) (A : SepProp) :
    ∀ (n : Nat) (F : SepProp), downCells r n (A ∗ F) = A ∗ downCells r n F
  | 0, _ => rfl
  | n + 1, F => by
    simp only [downCells]
    rw [downCells_front r A n F, sepConj_left_comm]

/-- **The stack area at a frame of `n` words** (`[r - 8n, r)`, `r` the entry's `rsp`). -/
theorem frame_down {lo r : BitVec 64} :
    ∀ (n : Nat), lo.toNat + 8 * n ≤ r.toNat →
      memRegion lo (r.toNat - lo.toNat) =
        downCells r n (memRegion lo ((r - BitVec.ofNat 64 (8 * n)).toNat - lo.toNat))
  | 0, _ => by simp [downCells]
  | n + 1, h => by
    have hr := r.isLt
    rw [frame_down n (by omega)]
    have hs : (r - BitVec.ofNat 64 (8 * n)).toNat = r.toNat - 8 * n := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have h1 : lo.toNat + 8 ≤ (r - BitVec.ofNat 64 (8 * n)).toNat := by rw [hs]; omega
    rw [memRegion_split_below (n := 8) h1]
    have e1 : r - BitVec.ofNat 64 (8 * n) - BitVec.ofNat 64 8 = r - BitVec.ofNat 64 (8 * (n + 1)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have e2 : (r - BitVec.ofNat 64 (8 * n)).toNat - 8 - lo.toNat =
        (r - BitVec.ofNat 64 (8 * (n + 1))).toNat - lo.toNat := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [e1, e2, downCells_front]
    rfl

/-- The frame of `ib_gen_rec_check`: 15 cells (`[r - 120, r)`). -/
theorem frame15 {lo r : BitVec 64} (h : lo.toNat + 120 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      downCells r 15 (memRegion lo ((r - 120#64).toNat - lo.toNat)) :=
  frame_down 15 h

/-! ## The ghost arguments: `genRecC`'s `GenA` and three words the text reads -/

structure GA extends GenA where
  membA : BitVec 64
  msA : BitVec 64
  slotsA : BitVec 64

/-- The names the regions were first written with (`GenA`'s fields `nested`, `wR`, `wP`, `wT`, `wN`). -/
abbrev GA.nestedBit (x : GA) : Bool := x.nested
abbrev GA.rdA (x : GA) : BitVec 64 := x.wR
abbrev GA.pL (x : GA) : BitVec 64 := x.wP
abbrev GA.tblA (x : GA) : BitVec 64 := x.wT
abbrev GA.ntbl (x : GA) : BitVec 64 := x.wN

/-- The model's answer. -/
abbrev Ans := EnvV × List (CValH × TargetMajor × List Handle)

/-- The model of the function at the tier: M4b's `genRecCheck`. -/
noncomputable def model (T : TierI) (x : GA) (fe : EnvV) : RM Ans :=
  @genRecCheckF2 RState T.I x.mode fe x.p x.nested x.params x.tbl x.rd x.ms x.block

/-! ## The model's rest at each cut (success paths only: a `fail` of the model is a give-up of the text) -/

section Rest

variable (T : TierI) (x : GA) (fe : EnvV)

/-- After the elimination level: the prefix, the recursors, the pushes, the rules, the pops,
from `g0.prefixBinders = some pre` on. `cvRis` = `p.recs.map (.cvR)` (the value of `classStreamRecs`). -/
noncomputable def restRec (ms2 : List TargetMajor) (ctors : List (List ClassCtor)) (ftc : List Handle) (elim : Handle)
    (pre : List Handle) : RM Ans := do
  let g0 : ClassGen := ⟨x.p.nP, x.params, ms2, ftc, x.rd.slots, ctors, elim, []⟩
  let g := { g0 with pre := pre }
  let cvGs ← @classRecTysOkF2 RState T.I x.mode fe g x.p.k x.p.recs (x.p.recs.map (·.cvR)) x.rd.recCls
  let (feR, prevs) := classFeR x.p cvGs x.rd.recCls fe
  @bumpLGenN RState T.I prevs.length
  let pushed := cvGs.map (·.name)
  @flushCaches RState
  let out ← @classRecsRulesOkF2 RState T.I x.mode feR pushed g x.rd.recCls cvGs cvGs x.rd.recCls
  let fe2 := (prevs.foldr (fun (n, prev) acc => acc.popTemp n prev) feR).setFlags fe.natLit fe.strLit
  @bumpLGenN RState T.I (if prevs.isEmpty then 0 else 1)
  @flushCaches RState
  pure (fe2, out)

/-- The class generator before its prefix. -/
def g0Of (ms2 : List TargetMajor) (ctors : List (List ClassCtor)) (ftc : List Handle) (elim : Handle) :
    ClassGen :=
  ⟨x.p.nP, x.params, ms2, ftc, x.rd.slots, ctors, elim, []⟩

/-- From the formers' types on (the loop `fc` walks `ms2.mapM (classFormerTy ..)`). -/
def formersTysOf : List Handle := x.p.formers.map (·.type)

end Rest

/-- Everything of a run of the model from `σ` on that a cut's rest needs: `Done m σ σ0` = every successful run of
`m` from `σ` is the rest of a successful run of the whole model from the entry state `σ0`. -/
def Done (T : TierI) (x : GA) (fe : EnvV) (σ0 : RState) (m : RM Ans) (σ : RState) : Prop :=
  ∀ v σ', m σ = .ok (v, σ') → model T x fe σ0 = .ok (v, σ')

/-! ## The ghosts -/

section Ghosts

variable (T : TierI)

structure G where
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  j : Nat
  w : List (BitVec 64)
  ms2 : List TargetMajor := []
  ctors : List (List ClassCtor) := []
  ftc : List Handle := []
  elim : Handle := 0

inductive Cut | entry | any (g : G T) | guard (g : G T) | formers (g : G T) | ft (g : G T) | mc (g : G T)
  | cc (g : G T) | fc (g : G T) | ed (g : G T)

/-- The stage of a cut (for `Ph.prog` and `Ph.made`). -/
inductive K | any | guard | formers | ft | mc | cc | fc | ed
  deriving DecidableEq

end Ghosts

/-! ## The model's progress at each cut (`Prog`), from the last stage backwards -/

section Prog

variable (T : TierI) (a : IArgs T GA)

/-- At `ed` (the elimination level made): the classes and constructors made are linked to the input
(`CtorsLink`, DgenCtorsLink), and every `some pre` of the prefix continues to the model's rest. -/
def EdDone (ms2 : List TargetMajor) (ctors : List (List ClassCtor)) (ftc : List Handle) (elim : Handle)
    (σ : RState) : Prop :=
  CtorsLink a.a.ms a.a.tbl ms2 ctors ∧
  ∀ pre σ4, @ClassGen.prefixBindersF2 RState T.I (g0Of a.a ms2 ctors ftc elim) σ = .ok (some pre, σ4) →
    Done T a.a a.fe a.σ (restRec T a.a a.fe ms2 ctors ftc elim pre) σ4

/-- At `fc` after `j` classes (`ftc` their former types): the rest of the `mapM`, then the elimination level. -/
def FcDone (ms2 : List TargetMajor) (ctors : List (List ClassCtor)) (ftc : List Handle) (j : Nat) (σ : RState) :
    Prop :=
  ∀ rest σa elim σb,
    (ms2.drop j).mapM (@classFormerTyF2 RState T.I a.a.mode a.fe a.a.p.formers) σ = .ok (rest, σa) →
    @structElimLevelF2 RState T.I a.a.p.elim a.a.p.large σa = .ok (elim, σb) →
    EdDone T a ms2 ctors (ftc ++ rest) elim σb

/-- At `mc` / `cc` (MS' and CTORS made): when the minor count is the constructor count, the former types. -/
def CtorsDone (ms2 : List TargetMajor) (ctors : List (List ClassCtor)) (σ : RState) : Prop :=
  (a.a.rd.slots.filter ClassSlot.isMinor).length = (ctors.map List.length).sum → FcDone T a ms2 ctors [] 0 σ

/-- At `formers` / `ft`: the table entries and the constructors of the classes, then the count. -/
def FormersDone (σ : RState) : Prop :=
  ∀ ms2 σa ctors σb,
    @classesNfsF2 RState T.I a.a.mode a.fe a.a.p (formersTysOf a.a) a.a.tbl a.a.ms σ = .ok (ms2, σa) →
    @classesCtorsF2 RState T.I a.a.mode a.fe a.a.p (formersTysOf a.a) a.a.rd ms2 0 ms2 σa = .ok (ctors, σb) →
    CtorsDone T a ms2 ctors σb

/-- At `any` / `guard` (`p.large`): the guard holding, then the formers. -/
def GuardDone (σ : RState) : Prop :=
  ∀ σ3, @blockLargeElimAllowed RState T.I a.a.p (a.a.nestedBit || a.a.ms.any (·.member.isNone)) σ =
    .ok (true, σ3) → FormersDone T a σ3

/-- **The model's progress at a cut.** -/
def Prog : K → G T → Prop
  | .any, g => a.a.p.large = true ∧ GuardDone T a g.σ ∧ g.x.env = a.x.env
  | .guard, g => a.a.p.large = true ∧ GuardDone T a g.σ ∧ g.x.env = a.x.env
  | .formers, g => FormersDone T a g.σ ∧ g.x.env = a.x.env
  | .ft, g => FormersDone T a g.σ ∧ g.x.env = a.x.env
  | .mc, g => CtorsDone T a g.ms2 g.ctors g.σ
  | .cc, g => CtorsDone T a g.ms2 g.ctors g.σ
  | .fc, g => FcDone T a g.ms2 g.ctors g.ftc g.j g.σ ∧ g.ms2.length = a.a.ms.length
  | .ed, g => EdDone T a g.ms2 g.ctors g.ftc g.elim g.σ

/-! ### The laws of `Prog` along the edges with no model step (each by the definition) -/

theorem Prog.any_step (g : G T) (j : Nat) (h : Prog T a .any g) : Prog T a .any { g with j := j } := h
theorem Prog.any_guard (g g' : G T) (hσ : g'.σ = g.σ) (h : Prog T a .any g) (hx : g'.x = g.x := by rfl) :
    Prog T a .guard g' := by
  show _ ∧ GuardDone T a g'.σ ∧ g'.x.env = a.x.env; rw [hσ, hx]; exact h
theorem Prog.guard_formers (g g' : G T) (h : Prog T a .guard g)
    (hb : @blockLargeElimAllowed RState T.I a.a.p (a.a.nestedBit || a.a.ms.any (·.member.isNone)) g.σ =
      .ok (true, g'.σ)) (hx : g'.x = g.x := by rfl) : Prog T a .formers g' :=
  ⟨h.2.1 _ hb, by rw [hx]; exact h.2.2⟩
theorem Prog.formers_ft (g g' : G T) (hσ : g'.σ = g.σ) (h : Prog T a .formers g) (hx : g'.x = g.x := by rfl) :
    Prog T a .ft g' := by
  show FormersDone T a g'.σ ∧ g'.x.env = a.x.env; rw [hσ, hx]; exact h
theorem Prog.ft_step (g g' : G T) (hσ : g'.σ = g.σ) (h : Prog T a .ft g) (hx : g'.x = g.x := by rfl) :
    Prog T a .ft g' := by
  show FormersDone T a g'.σ ∧ g'.x.env = a.x.env; rw [hσ, hx]; exact h
theorem Prog.mc_step (g g' : G T) (hσ : g'.σ = g.σ) (h2 : g'.ms2 = g.ms2) (hc : g'.ctors = g.ctors)
    (h : Prog T a .mc g) : Prog T a .mc g' := by
  show CtorsDone T a g'.ms2 g'.ctors g'.σ; rw [hσ, h2, hc]; exact h
theorem Prog.mc_cc (g g' : G T) (hσ : g'.σ = g.σ) (h2 : g'.ms2 = g.ms2) (hc : g'.ctors = g.ctors)
    (h : Prog T a .mc g) : Prog T a .cc g' := by
  show CtorsDone T a g'.ms2 g'.ctors g'.σ; rw [hσ, h2, hc]; exact h
theorem Prog.cc_step (g g' : G T) (hσ : g'.σ = g.σ) (h2 : g'.ms2 = g.ms2) (hc : g'.ctors = g.ctors)
    (h : Prog T a .cc g) : Prog T a .cc g' := by
  show CtorsDone T a g'.ms2 g'.ctors g'.σ; rw [hσ, h2, hc]; exact h

end Prog

/-! ## The cuts -/

variable (T : TierI)

structure Ph where
  sig : ISig GA Ans
  /-- the records made in the room `[a.rt, g.rt)` by the cut (the rest of the room's new bytes any) -/
  made : K → IArgs T GA → G T → SepProp

variable [XHost]

/-- The contract (PLACEHOLDER form: `ibC` at `Ph.sig` over the model; `genRecC` replaces it). -/
noncomputable def C (P : Ph T) : Contract (IArgs T GA) := ibC T P.sig (model T)

/-- Every count the text walks is a u32. -/
def B : Nat := 2 ^ 33

/-- What every cut after the entry has: the frame's registers, the two fixed registers, the ghost's facts against the
entry, and the entry's facts (`s0`). -/
def Common (P : Ph T) (a : IArgs T GA) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 120#64 ∧
    s.regs.rbx.toBitVec = a.a.pa ∧ s.regs.rbp.toBitVec = a.a.rdA ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (C T P).args a s0 ∧ (C T P).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    g.w.length = 11 ∧ (g.w.getD 0 0#64).toNat = (if a.a.nestedBit then 1 else 0) ∧
    g.w.getD 1 0#64 = a.a.pL ∧ g.w.getD 2 0#64 = a.a.tblA ∧ g.w.getD 3 0#64 = a.a.ntbl ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl

/-- The number of classes and slots (u32 fields of RD) and members (`SH_K`). -/
def nCls (a : IArgs T GA) : Nat := a.a.ms.length
def nSlots (a : IArgs T GA) : Nat := a.a.rd.slots.length
def kM (a : IArgs T GA) : Nat := a.a.p.k

def CcGhost (a : IArgs T GA) (g : G T) : Prop :=
  g.ctors.length = nCls T a ∧ (g.ctors.map List.length).sum < 2 ^ 64 ∧ g.ms2.length = a.a.ms.length ∧
    (∀ M ∈ g.ms2, G4.P2.TmLiveD g.σ.store M) ∧ (∀ xs ∈ g.ctors, ∀ x ∈ xs, G4.P2.CctLive g.σ.store x) ∧
    (∀ h ∈ a.a.params, LiveE g.σ.store h)

/-- The registers of each cut besides `Common` (the cut table's invariants). -/
def Regs (a : IArgs T GA) : K → MachineData → G T → Prop
  | .any, s, g => g.j ≤ nCls T a ∧ s.regs.r12.toBitVec = a.a.msA + BitVec.ofNat 64 (64 * g.j) ∧
      s.regs.r13.toBitVec.toNat = nCls T a - g.j ∧ s.regs.rsi.toBitVec = g.w.getD 0 0#64 ∧
      ((a.a.ms.take g.j).any (·.member.isNone)) = false
  | .guard, s, _ => s.regs.rsi.toBitVec.toNat =
      (if a.a.nestedBit || a.a.ms.any (·.member.isNone) then 1 else 0)
  | .formers, _, _ => True
  | .ft, s, g => g.j ≤ kM T a ∧ s.regs.r12.toBitVec = a.a.membA + BitVec.ofNat 64 (40 * g.j) ∧
      s.regs.rcx.toBitVec = g.w.getD 4 0#64 + BitVec.ofNat 64 (4 * g.j) ∧
      s.regs.r13.toBitVec.toNat = kM T a - g.j
  | .mc, s, g => g.j ≤ nSlots T a ∧ s.regs.r12.toBitVec = a.a.slotsA + BitVec.ofNat 64 (24 * g.j) ∧
      s.regs.r13.toBitVec.toNat = nSlots T a - g.j ∧
      s.regs.rax.toBitVec.toNat = ((a.a.rd.slots.take g.j).filter ClassSlot.isMinor).length ∧
      CcGhost T a g
  | .cc, s, g => g.j ≤ nCls T a ∧ s.regs.r12.toBitVec = g.w.getD 6 0#64 + BitVec.ofNat 64 (8 * g.j) ∧
      s.regs.r13.toBitVec.toNat = nCls T a - g.j ∧
      s.regs.rcx.toBitVec.toNat = ((g.ctors.take g.j).map List.length).sum % 2 ^ 64 ∧
      s.regs.rax.toBitVec.toNat = (a.a.rd.slots.filter ClassSlot.isMinor).length ∧
      CcGhost T a g
  | .fc, s, g => g.j ≤ nCls T a ∧ s.regs.r13.toBitVec.toNat = g.j ∧ g.ftc.length = g.j ∧
      g.ctors.length = nCls T a ∧ (∀ h ∈ a.a.params, LiveE g.σ.store h) ∧ (∀ h ∈ g.ftc, LiveE g.σ.store h) ∧
      (∀ M ∈ g.ms2, G4.P2.TmLiveD g.σ.store M) ∧
      (∀ xs ∈ g.ctors, ∀ x ∈ xs, G4.P2.CctLive g.σ.store x)
  | .ed, s, g => (s.regs.rax.toBitVec.setWidth 32).toNat = g.elim ∧
      g.ms2.length = nCls T a ∧ g.ftc.length = nCls T a ∧ g.ctors.length = nCls T a ∧
      G4.P2.GLive g.σ.store (g0Of a.a g.ms2 g.ctors g.ftc g.elim)

/-- The memory of a cut after the entry: the return address and the four pushed registers, the 11 slots, the
core's cells, the room, the argument records, the records made (`Ph.made`), the room's other new bytes any (inside
`made`), the stack area below, the caller's frame. -/
def Mem (P : Ph T) (a : IArgs T GA) (R : SepProp) (ra : Int64) (t : MachineData) (k : K) (s : MachineData)
    (g : G T) : SepProp :=
  ((s.regs.rsp.toBitVec + 120#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 112#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 104#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 96#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 88#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄* g.w) ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗ P.sig.xcells a.a ∗
    P.made k a g ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

/-- The rank of a stage (the measure: stages in the text's order, a loop's remainder inside its stage). -/
def rank : K → Nat
  | .any => 8 | .guard => 7 | .formers => 6 | .ft => 5 | .mc => 4 | .cc => 3 | .fc => 2 | .ed => 1

/-- A loop's remainder (its counter's distance to the bound). -/
def rem (a : IArgs T GA) : K → G T → Nat
  | .any, g => nCls T a - g.j
  | .ft, g => kM T a - g.j
  | .mc, g => nSlots T a - g.j
  | .cc, g => nCls T a - g.j
  | .fc, g => nCls T a - g.j
  | _, _ => 0

def kOf : Cut T → Option (K × G T)
  | .entry => none
  | .any g => some (.any, g) | .guard g => some (.guard, g) | .formers g => some (.formers, g)
  | .ft g => some (.ft, g) | .mc g => some (.mc, g) | .cc g => some (.cc, g) | .fc g => some (.fc, g)
  | .ed g => some (.ed, g)

/-- **The cuts of `ib_gen_rec_check`.** -/
def cuts (P : Ph T) (a : IArgs T GA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_gen_rec_check" | .any _ => "ib_gen_rec_check__any" | .guard _ => "ib_gen_rec_check__guard"
    | .formers _ => "ib_gen_rec_check__formers" | .ft _ => "ib_gen_rec_check__ft" | .mc _ => "ib_gen_rec_check__mc"
    | .cc _ => "ib_gen_rec_check__cc" | .fc _ => "ib_gen_rec_check__fc" | .ed _ => "ib_gen_rec_check__ed"
  pre c := match kOf T c with
    | none => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (C T P).args a s.noMem ∧ (C T P).acc a s.noMem
    | some (k, g) => fun s => Common T P a t s g ∧ Regs T a k s g ∧ Prog T a k g
  mem c := match kOf T c with
    | none => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((C T P).pre a t.noMem ∗ R))
    | some (k, g) => fun s => SepProp.Satisfies (Mem T P a R ra t k s g)
  meas c := match kOf T c with
    | none => fun _ => 9 * B
    | some (k, g) => fun _ => rank k * B + rem T a k g

end ConLecheX86.F2.Prove.F11.Dgen
