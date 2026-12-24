import ConLecheX86.F2.Prove.F11.Iota.RecOfSeg
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F11.Iota.RecOfStart
import ConLecheX86.F2.Prove.F11.Iota.PartsAtForms
import ConLecheX86.F2.Prove.F11.Iota.RecOfMotWords
import ConLecheX86.Prove.F11.G2.Tele
import ConLecheX86.F2.Prove.F11.Iota.MinorsFromModel
import ConLecheX86.F2.Prove.F11.StreamNestedModel
import ConLecheX86.F2.Prove.F11.StreamNestedLem
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.Iota.RecOfMotJoin
import ConLecheX86.F2.Prove.F11.Iota.RecOfNoneRun
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.Iota.RecOfBase
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.PiChainRun
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamNestedOkCode
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenLemmas
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.GivenReads

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F11 (IArgs ibC ibWC IGeom IAt TierI)
open ConLecheX86.Prove.F11 (ISig IbRoom IbRoomOK IbRoomAcc ibAllocC round8 IbList)
open ConLecheX86.F2.Prove.F5.Spine (spineLenC2 spineFillC2 SpArgs FillArgs)
open ConLecheX86.F2.Prove.F11.Iota.RecOfC

open ConLecheX86.F2.Store.Given (wpS_rd rd_tag rd_unit acc_unit acc_unit0)
namespace ConLecheX86.F2.Prove.F11.Iota.RecOfMot
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open ConLecheX86.F2.Prove.F11.Iota.RecOf
open_if_ns ConLecheX86.Prove.F11.Iota.RecOfM
open_if_ns ConLecheX86.F2.Prove.F11.Iota.RecOfM
open_if_ns ConLecheX86.F2.Prove.F11.Iota

variable (T : TierI)

structure MG where
  σ1 : RState
  σ : RState
  x : KImg T.V
  φ : Nat
  rt2 : BitVec 64
  rt' : BitVec 64
  pre : List Handle
  rest : Handle
  doms : List Handle
  body : Handle
  hd : Handle
  kb : Nat

section Seam

variable [XHost]

def MotPre (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) (a : IArgs T IR) (t s : MachineData) (g : MG T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
  (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (iotaRecOfC T L nd).args a s0 ∧
    (iotaRecOfC T L nd).acc a s0) ∧
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  s.regs.rbx.toBitVec = a.rt ∧
  s.regs.r12.toBitVec.toNat = IR.rP a.a.ci ∧
  s.regs.r13.toBitVec.toNat = IR.mI a.a.ci - IR.rP a.a.ci ∧
  s.regs.rax.toBitVec.toNat = IR.rP a.a.ci + (IR.mI a.a.ci - IR.rP a.a.ci) - g.kb ∧
  IR.rP a.a.ci < 2 ^ 32 ∧ IR.mI a.a.ci - IR.rP a.a.ci < 2 ^ 32 ∧
  KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ g.x.env = a.x.env ∧ KAcc T.V a.S a.B g.x ∧
  a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧ IbRoomOK a.rb g.rt' a.rl ∧
  (@stripPis RState T.I (IR.rP a.a.ci) a.a.ci.cv.type : AM RState _) a.σ = .ok (some (g.pre, g.rest), g.σ1) ∧
  (@stripPis RState T.I (IR.mI a.a.ci - IR.rP a.a.ci + 1) g.rest : AM RState _) g.σ1 =
    .ok (some (g.doms, g.body), g.σ) ∧
  (@getAppFn RState T.I coreWalkFuel g.body : AM RState Handle) g.σ = .ok (g.hd, g.σ) ∧
  g.σ.store.viewE? g.hd = some (.bvar g.kb) ∧
  g.pre.length = IR.rP a.a.ci ∧ (∀ d ∈ g.pre, LiveE g.σ1.store d) ∧
  g.doms.length = IR.mI a.a.ci - IR.rP a.a.ci + 1 ∧ (∀ d ∈ g.doms, LiveE g.σ.store d) ∧
  g.rt2.toNat = a.rt.toNat + 56 + round8 (4 * g.pre.length) ∧
  g.rt'.toNat = g.rt2.toNat + round8 (4 * g.doms.length)

def MotMem (a : IArgs T IR) (R : SepProp) (ra : Int64) (t s : MachineData) (g : MG T) : SepProp :=
  ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    memRegion (s.regs.rsp.toBitVec + 32#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 24#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ g.rt2) ∗
    (s.regs.rsp.toBitVec ↦₆₄ a.rt) ∗
    (ConLecheX86.F2.Prove.F7.KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt' a.rl ∗
      ((a.rt ↦₆₄ (a.rt + 56#64)) ∗ ((a.rt + 8#64) ↦₆₄ BitVec.setWidth 64 (BitVec.ofNat 32 (IR.rP a.a.ci))) ∗
        memRegion (a.rt + 16#64) 8 ∗ memRegion (a.rt + 24#64) 8 ∗ memRegion (a.rt + 32#64) 8 ∗
        memRegion (a.rt + 40#64) 8 ∗ memRegion (a.rt + 48#64) 8) ∗
      (IbList (a.rt + 56#64) (u32s g.pre) ∗
        memRegion (a.rt + 56#64 + BitVec.ofNat 64 (4 * g.pre.length))
          (round8 (4 * g.pre.length) - 4 * g.pre.length)) ∗
      (IbList g.rt2 (u32s g.doms) ∗
        memRegion (g.rt2 + BitVec.ofNat 64 (4 * g.doms.length))
          (round8 (4 * g.doms.length) - 4 * g.doms.length)) ∗
      memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)

end Seam

/-! ## Exits with the memory opened -/

section Exits

variable {K : Int64 → MachineData → Prop} {l : Int64} {s : MachineData}

theorem exitS_conseq {M M' : DataMem → Prop} (hM : ∀ m, M m → M' m) (h : ExitS K l s M') : ExitS K l s M :=
  fun m hm => h m (hM m hm)

/-- Two opened lists at the front of an assertion. -/
theorem exitS_open2 {α β : Type} {A : α → SepProp} {B : β → SepProp} {p : α → Prop} {q : β → Prop}
    {Rest : SepProp} (h : ∀ x y, p x → q y → ExitS K l s (SepProp.Satisfies (A x ∗ (B y ∗ Rest)))) :
    ExitS K l s (SepProp.Satisfies ((∃∗ x, ⌜p x⌝ ∗ A x) ∗ ((∃∗ y, ⌜q y⌝ ∗ B y) ∗ Rest))) := by
  intro m ⟨hh, hp, hk⟩
  obtain ⟨h1, h2, hd, rfl, ⟨x, hx⟩, hq⟩ := hp
  obtain ⟨h3, h4, hd2, rfl, ⟨y, hy⟩, hr⟩ := hq
  have hx' : p x ∧ (A x).holds h1 := by
    have hx0 : (⌜p x⌝ ∗ A x).holds h1 := hx
    rw [pure_sepConj] at hx0; exact hx0
  have hy' : q y ∧ (B y).holds h3 := by
    have hy0 : (⌜q y⌝ ∗ B y).holds h3 := hy
    rw [pure_sepConj] at hy0; exact hy0
  exact h x y hx'.1 hy'.1 m ⟨_, ⟨h1, _, hd, rfl, hx'.2, ⟨h3, h4, hd2, rfl, hy'.2, hr⟩⟩, hk⟩

end Exits

/-! ## `minorsFrom` only reads -/

section ModelRO

variable [I : IndCtx RState] (hI : ILaw I)
include hI

omit hI in
/-- `viewBVar` only reads. -/
theorem viewBVar_state {h : Handle} {s s' : RState} {o : Option Nat}
    (hr : (viewBVar h : AM RState (Option Nat)) s = .ok (o, s')) : s' = s := by
  have e : (viewBVar h : AM RState (Option Nat)) s =
      .ok (match (IndCtx.store s).viewE? h with | some (.bvar i) => some i | _ => none, s) := by
    show (match (IndCtx.store s).viewE? h with | some (.bvar i) => pure (some i) | _ => pure none :
      AM RState _) s = _
    generalize (IndCtx.store s).viewE? h = o
    rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> rfl
  rw [e] at hr
  simp only [Except.ok.injEq, Prod.mk.injEq] at hr
  exact hr.2.symm

/-- **`isMinorAt` only reads**, at a position inside a live prefix. -/
theorem isMinorAt_state {pre : List Handle} {mot q : Nat} {σ σ' : RState} {b : Bool}
    (hq : q < pre.length) (hwf : σ.store.WF) (hl : ∀ d ∈ pre, LiveE σ.store d)
    (h : (isMinorAtF2 pre mot q : AM RState Bool) σ = .ok (b, σ')) : σ' = σ := by
  have e1 : (exprGetDF2 pre q : AM RState Handle) σ = .ok (pre[q], σ) := by
    unfold exprGetDF2; rw [List.getElem?_eq_getElem hq]; rfl
  unfold isMinorAtF2 at h
  rw [ConLecheX86.Prove.F11.G2.Tele.am_bind_run e1] at h
  obtain ⟨⟨n, bd⟩, σ1, h1, h2⟩ := ConLecheX86.Prove.F11.G2.Tele.am_bind_ok h
  obtain ⟨rfl, -, -⟩ := MinorsFrom.piTele_ok hI coreWalkFuel hwf (hl _ (List.getElem_mem hq)) h1
  obtain ⟨hd, σ2, h3, h4⟩ := ConLecheX86.Prove.F11.G2.Tele.am_bind_ok h2
  obtain rfl := StreamNested.getAppFn_state coreWalkFuel _ h3
  obtain ⟨t, σ3, h5, h6⟩ := ConLecheX86.Prove.F11.G2.Tele.am_bind_ok h4
  obtain ⟨rfl, -⟩ := ConLecheX86.Prove.F11.G2.Tele.tagOf_ok h5
  split at h6
  · obtain ⟨o, σ4, h7, h8⟩ := ConLecheX86.Prove.F11.G2.Tele.am_bind_ok h6
    rw [← viewBVar_state h7]
    cases o with
    | none => exact nomatch h8
    | some m =>
      try dsimp only at h8
      split at h8 <;> exact (ConLecheX86.Prove.F11.G2.Tele.am_pure_ok h8).2
  · exact (ConLecheX86.Prove.F11.G2.Tele.am_pure_ok h6).2

/-- **`minorsFrom` only reads**, over a live prefix. -/
theorem minorsFrom_state {pre : List Handle} {mot : Nat} {σ : RState} (hwf : σ.store.WF)
    (hl : ∀ d ∈ pre, LiveE σ.store d) :
    ∀ (n q : Nat), pre.length - q = n → ∀ {v : List Nat} {σ' : RState},
      (minorsFromF2 pre mot q : AM RState (List Nat)) σ = .ok (v, σ') → σ' = σ
  | 0, q, hn, v, σ', h => by
    rw [MinorsFrom.minorsFrom_ge (by lia) σ] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2.symm
  | n + 1, q, hn, v, σ', h => by
    rw [MinorsFrom.minorsFrom_lt (by lia)] at h
    obtain ⟨b, σ1, h1, h2⟩ := ConLecheX86.Prove.F11.G2.Tele.am_bind_ok h
    obtain rfl := isMinorAt_state hI (by lia) hwf hl h1
    obtain ⟨rest, σ2, h3, h4⟩ := ConLecheX86.Prove.F11.G2.Tele.am_bind_ok h2
    obtain rfl := minorsFrom_state hwf hl n (q + 1) (by lia) h3
    split at h4 <;> exact (ConLecheX86.Prove.F11.G2.Tele.am_pure_ok h4).2

end ModelRO

/-! ## Opening a callee's answer inside a `wpS` -/

section Opens

variable [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}

/-- The room words a callee hands back (`∃∗ ws, ⌜q ws⌝ ∗ RoomWords rt rt' ws`), opened. -/
theorem wpS_open_room {P F : SepProp} {q : List (BitVec 64) → Prop} {rt rt' : BitVec 64}
    (h : P ⊢ (∃∗ ws, ⌜q ws⌝ ∗ RoomWords rt rt' ws) ∗ F)
    (k : ∀ ws, q ws → rt'.toNat = rt.toNat + 8 * ws.length →
      wpS p Q E s (SepProp.Satisfies ((rt ↦₆₄* ws) ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := SepProp.Satisfies.mono h hm
  obtain ⟨h1, h2, hd, rfl, ⟨x, hx⟩, hf⟩ := hp
  have hx0 : (⌜q x⌝ ∗ (⌜rt'.toNat = rt.toNat + 8 * x.length⌝ ∗ (rt ↦₆₄* x))).holds h1 := hx
  rw [pure_sepConj, pure_sepConj] at hx0
  exact k x hx0.1 hx0.2.1 m ⟨_, ⟨h1, h2, hd, rfl, hx0.2.2, hf⟩, hk⟩

/-- The pure fact at the head of a callee's post (`memRegion ∗ ((⌜q⌝ ∗ X) ∗ F)`, the shape `xcallRe`'s return
leaves), taken out. -/
theorem wpS_post_pure {D F X : SepProp} {q : Prop}
    (k : q → wpS p Q E s (SepProp.Satisfies (D ∗ (X ∗ F)))) :
    wpS p Q E s (SepProp.Satisfies (D ∗ ((⌜q⌝ ∗ X) ∗ F))) := by
  intro m ⟨hh, hp, hk⟩
  obtain ⟨h1, h2, hd, rfl, hD, h3, h4, hd2, rfl, hqX, hF⟩ := hp
  have hx0 : (⌜q⌝ ∗ X).holds h3 := hqX
  rw [pure_sepConj] at hx0
  exact k hx0.1 m ⟨_, ⟨h1, _, hd, rfl, hD, ⟨h3, h4, hd2, rfl, hx0.2, hF⟩⟩, hk⟩

/-- An existential with a pure guard somewhere in the assertion, opened. -/
theorem wpS_open_pex {α : Type} {P F : SepProp} {q : α → Prop} {A : α → SepProp}
    (h : P ⊢ (∃∗ x, ⌜q x⌝ ∗ A x) ∗ F)
    (k : ∀ x, q x → wpS p Q E s (SepProp.Satisfies (A x ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := SepProp.Satisfies.mono h hm
  obtain ⟨h1, h2, hd, rfl, ⟨x, hx⟩, hf⟩ := hp
  have hx0 : (⌜q x⌝ ∗ A x).holds h1 := hx
  rw [pure_sepConj] at hx0
  exact k x hx0.1 m ⟨_, ⟨h1, h2, hd, rfl, hx0.2, hf⟩, hk⟩

theorem entails_of_eq' {P Q : SepProp} (h : P = Q) : P ⊢ Q := h ▸ entails_refl _

end Opens

/-! ## A constant's name -/

open ConLecheX86.F2.Prove.F11.StreamNested in
theorem const_n_lt {st : Store} (hwf : st.WF2) {h n us : Handle} (hv : st.viewE? h = some (.const n us)) :
    n < 2 ^ 32 := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf.toWF hv
  rw [ConLecheX86.Link.decodeE_of_view hwf.toWF hv] at hs
  have hd := ((opt2_isSome_iff _ _ _).1 hs).1
  have hne : st.viewN? n ≠ none := by
    intro h0; rw [Store.decodeN, h0] at hd; simp at hd
  unfold Store.viewN? at hne
  split at hne
  · exact (ConLecheX86.Prove.Store.handle_bounds hwf.toWF ‹_›).2
  · exact absurd rfl hne

section Split

variable [XHost]

set_option linter.unusedSectionVars false

/-- `MotMem` without its two lists. -/
def MotRest (a : IArgs T IR) (R : SepProp) (ra : Int64) (t s : MachineData) (g : MG T) : SepProp :=
  ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    memRegion (s.regs.rsp.toBitVec + 32#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 24#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ g.rt2) ∗
    (s.regs.rsp.toBitVec ↦₆₄ a.rt) ∗
    (ConLecheX86.F2.Prove.F7.KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt' a.rl ∗
      ((a.rt ↦₆₄ (a.rt + 56#64)) ∗ ((a.rt + 8#64) ↦₆₄ BitVec.setWidth 64 (BitVec.ofNat 32 (IR.rP a.a.ci))) ∗
        memRegion (a.rt + 16#64) 8 ∗ memRegion (a.rt + 24#64) 8 ∗ memRegion (a.rt + 32#64) 8 ∗
        memRegion (a.rt + 40#64) 8 ∗ memRegion (a.rt + 48#64) 8) ∗
      memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)

/-- `MotMem` with its two lists in front. -/
theorem motMem_split (a : IArgs T IR) (R : SepProp) (ra : Int64) (t s : MachineData) (g : MG T) :
    MotMem T a R ra t s g ⊢
      (IbList (a.rt + 56#64) (u32s g.pre) ∗
        memRegion (a.rt + 56#64 + BitVec.ofNat 64 (4 * g.pre.length))
          (round8 (4 * g.pre.length) - 4 * g.pre.length)) ∗
      ((IbList g.rt2 (u32s g.doms) ∗
        memRegion (g.rt2 + BitVec.ofNat 64 (4 * g.doms.length))
          (round8 (4 * g.doms.length) - 4 * g.doms.length)) ∗ MotRest T a R ra t s g) := by
  simp only [MotMem, MotRest]
  xent

/-- `MotMem` with its two lists opened as room words. -/
theorem motMem_words (a : IArgs T IR) (R : SepProp) (ra : Int64) (t s : MachineData) (g : MG T) :
    MotMem T a R ra t s g ⊢
      (∃∗ ws : List (BitVec 64), ⌜8 * ws.length = round8 (4 * g.pre.length) ∧
          ∀ j (hj : j < g.pre.length), segU32 ws j = g.pre[j] % 2 ^ 32⌝ ∗ ((a.rt + 56#64) ↦₆₄* ws)) ∗
      ((∃∗ ws : List (BitVec 64), ⌜8 * ws.length = round8 (4 * g.doms.length) ∧
          ∀ j (hj : j < g.doms.length), segU32 ws j = g.doms[j] % 2 ^ 32⌝ ∗ (g.rt2 ↦₆₄* ws)) ∗
        MotRest T a R ra t s g) :=
  entails_trans (motMem_split T a R ra t s g)
    (sepConj_mono (RecOfMotW.pad_words_hs _ _) (sepConj_mono_left (RecOfMotW.pad_words_hs _ _)))

end Split

section Region

variable [XHost] (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat)

set_option maxHeartbeats 8000000 in
theorem r_mot {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Iota.IotaRecOf.code k)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsl : spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hmf : (minorsFromC T 0).Meets 0 (Kraken.Labels.label! "ib_minors_from"))
    (h64 : 64 ≤ nd)
    (a : IArgs T IR) (R : SepProp) (ra : Int64) (t : MachineData) {n : Nat} (hn : 2 ^ 32 ≤ n)
    (g : MG T) (s : MachineData) {M : DataMem → Prop} (hpre : MotPre T L nd a t s g)
    (hM : ∀ m, M m → SepProp.Satisfies (MotMem T a R ra t s g) m) :
    ExitS (fun a' s' => Runs a' s' ((cuts2 T L nd a R ra t).Tgt ((iotaRecOfC T L nd).Outcome 0 a R ra t) n))
      (Kraken.Labels.label! "ib_iota_rec_of__mot") s M := by
  refine exitS_conseq (fun m hm => SepProp.Satisfies.mono (motMem_words T a R ra t s g) (hM m hm)) ?_
  refine exitS_open2 fun wsP wsD ⟨hwP8, hwPc⟩ ⟨hwD8, hwDc⟩ => ?_
  obtain ⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hrbx, hr12, hr13, hrax, hrP32,
    hn32, hrep, hgeo, hxenv, hka, hext, hφ, hext_pk, hroomok, hs1, hs2, hfn, hv, hplen, hplive, hdlen, hdlive, hrt2,
    hrt'⟩ := hpre
  obtain ⟨⟨-, -, -, -, hφt, hlim, hneed, hroom⟩, hw⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (80 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have htspN : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 72 := by
    have hne := hneed'
    have hlt := s.regs.rsp.toBitVec.isLt
    rw [htsp] at hne ⊢
    rw [BitVec.toNat_add] at hne ⊢
    simp only [BitVec.toNat_ofNat] at hne ⊢
    lia
  have hσ1 : g.σ1 = a.σ := @ConLecheX86.Prove.F11.G2.Tele.stripPis_state RState T.I _ _ _ _ _ hs1
  have hσ : g.σ = g.σ1 := @ConLecheX86.Prove.F11.G2.Tele.stripPis_state RState T.I _ _ _ _ _ hs2
  have hwf : g.σ.store.WF := hrep.1.wf
  have hwf1 : g.σ1.store.WF := by rw [← hσ]; exact hwf
  have hwf2 : g.σ.store.WF2 := hrep.1.wf2
  have hwf12 : g.σ1.store.WF2 := by rw [← hσ]; exact hwf2
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) (by lia)
  rw [htsp, show s.regs.rsp.toBitVec + 72#64 - 72#64 = s.regs.rsp.toBitVec from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hsr hsw
  have h56 : a.rt.toNat + 56 ≤ a.rl.toNat := by
    have := hroomok.le2; lia
  have hwr : WrOK a.rt 56 :=
    WrOK.within hra.2.2.2 (by
      have e : (a.rt - a.rt).toNat = 0 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [e]; lia)
  have hrdw : RdOK a.rt 56 := RdOK.of_wr hwr
  rw [← hrbx] at hwr hrdw
  have harea8 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have hb := harea.below (n := 80) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 from by
      rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hb
  have hlo' : s.regs.rsp.toBitVec - BitVec.ofNat 64 (s.regs.rsp.toBitVec.toNat - a.lo.toNat) = a.lo := by
    apply BitVec.eq_of_toNat_eq
    have h1 := s.regs.rsp.toBitVec.isLt; have h2 := a.lo.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have h15B : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB
  have hrt8 : a.rt.toNat % 8 = 0 := hroom.al_top
  have hrl := a.rl.isLt
  have hle2 := hroomok.le2
  have e56 : (s.regs.rbx.toBitVec + 56#64).toNat = a.rt.toNat + 56 := by rw [hrbx]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hwr16 : WrOK (a.rt + 16#64) 8 := hra.2.2.2.within (by
    have e : (a.rt + 16#64 - a.rt).toNat = 16 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e]; lia)
  have hwr24 : WrOK (a.rt + 24#64) 8 := hra.2.2.2.within (by
    have e : (a.rt + 24#64 - a.rt).toNat = 24 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e]; lia)
  have hrd8f : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := RdOK.within_wr hsw (by
    have e : (s.regs.rsp.toBitVec + 8#64 - s.regs.rsp.toBitVec).toNat = 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e]; lia)
  rw [← hrbx] at hwr16 hwr24
  simp only [MotRest, ← hrbx]
  xrun hk
  refine F2.Prove.F11.wpS_callKW T (F := ?FM) (by xtgt) hmf
    (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt', a.rl,
      ⟨s.regs.rbx.toBitVec + 56#64, wsP, (s.regs.rbx.toBitVec + 56#64).toNat, g.pre,
        IR.rP a.a.ci + (IR.mI a.a.ci - IR.rP a.a.ci) - g.kb⟩⟩ : IArgs T MF)
    ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf
    ?hret ?hend
  case hrep => exact hrep
  case hacc => exact hka
  case hroom => exact hroomok
  case hw => exact trivial
  case hdf => first | rfl | exact hdf
  case h14 => show s.regs.r14.toBitVec = a.S; rw [h14]; exact hS
  case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed =>
    show a.lo.toNat + (64 + 0) + 8 ≤ s.regs.rsp.toBitVec.toNat
    lia
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    lia
  case hracc =>
    exact room_acc_mono hra (by show a.rt.toNat ≤ g.rt'.toNat; lia)
      (by show g.rt'.toNat ≤ a.rl.toNat; exact hle2)
  case hxacc =>
    show RdOK (s.regs.rbx.toBitVec + 56#64) (8 * wsP.length)
    rw [hrbx]
    refine RdOK.within_wr hra.2.2.2 ?_
    have e : (a.rt + 56#64 - a.rt).toNat = 56 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e]; lia
  case harea => exact harea8
  case hmem =>
    delta IAt
    dsimp only [sigMF, sigMF0]
    try simp only [SepProp.emp_sepConj]
    xent
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · first
        | (simp only [← sepConj_assoc] at hm'; exact any_frame hm')
        | exact any_frame hm'
  case hregs =>
    dsimp only [sigMF, sigMF0, SegList, MFExtra]
    refine ⟨⟨rfl, ?_, ?_, ⟨fun _ => ⟨Nat.le_refl _, ?_, ?_⟩, fun j hj => ?_⟩, ?_⟩, fun _ => by simp, ?_⟩
    · show s.regs.r12.toBitVec.toNat = g.pre.length
      rw [hr12, hplen]
    · show s.regs.rax.toBitVec.toNat = _
      exact hrax
    · rw [e56]; lia
    · rw [e56]; have := hwP8; simp only [round8] at this; lia
    · rw [Nat.sub_self, Nat.zero_div, Nat.zero_add, hwPc j hj]
      exact Nat.mod_eq_of_lt (ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf12 (hplive _ (List.getElem_mem hj)))
    · intro d hd; rw [hσ]; exact hplive d hd
    · show g.pre.length < 2 ^ 32
      rw [hplen]; exact hrP32
  case hret =>
    intro s2 v σ2 x2 φ2 rt3 hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt3 hroom2 henv2
    delta IAt
    dsimp only [sigMF, sigMF0]
    try simp only [SepProp.emp_sepConj]
    refine wpS_open_room (F := ?FO) (by xent) fun wsM hwsM hrt3w => ?_
    have hI : ILaw T.I := ⟨T.store_eq, T.isEquivL_eq⟩
    have hM2' : (@minorsFromF2 RState T.I g.pre (IR.rP a.a.ci + (IR.mI a.a.ci - IR.rP a.a.ci) - g.kb) 0 :
        AM RState (List Nat)) g.σ = .ok (v, σ2) := hM2
    have hrdx2 : s2.regs.rdx.toBitVec.toNat = v.length := hres2
    have hrep2' : KRep T.V a.fe x2 σ2 := hrep2
    have hgeo2' : IGeom T g.x x2 := hgeo2
    have hka2' : KAcc T.V a.S a.B x2 := hka2
    have hφ2' : φ2 ≤ g.φ := hφ2
    have hrt3' : g.rt'.toNat ≤ rt3.toNat := hrt3
    have hroom2' : IbRoomOK a.rb rt3 a.rl := hroom2
    have henv2' : x2.env = g.x.env := henv2
    obtain ⟨hrax2, hwsMl, hsegM⟩ := hwsM
    have hrax2' : s2.regs.rax.toBitVec = g.rt' := hrax2
    have hσ2 : σ2 = g.σ := @minorsFrom_state T.I hI _ _ _ hwf (by rw [hσ, hσ1]; rw [hσ1] at hplive; exact hplive)
      _ 0 rfl _ _ hM2'
    have hr8D : 4 * g.doms.length ≤ round8 (4 * g.doms.length) := by unfold round8; lia
    have hmul : (s.regs.r13.toBitVec * 4#64).toNat = 4 * (IR.mI a.a.ci - IR.rP a.a.ci) := by
      rw [BitVec.toNat_mul, hr13]; simp only [BitVec.toNat_ofNat]; lia
    have haddr : (g.rt2 + s.regs.r13.toBitVec * 4#64 - g.rt2).toNat = 4 * (IR.mI a.a.ci - IR.rP a.a.ci) := by
      rw [show g.rt2 + s.regs.r13.toBitVec * 4#64 - g.rt2 = s.regs.r13.toBitVec * 4#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hmul]
    have hacc4 : RdOK (g.rt2 + s.regs.r13.toBitVec * 4#64) 4 := by
      refine RdOK.within_wr hra.2.2.2 ?_
      have e : (g.rt2 + s.regs.r13.toBitVec * 4#64 - a.rt).toNat =
          g.rt2.toNat + 4 * (IR.mI a.a.ci - IR.rP a.a.ci) - a.rt.toNat := by
        rw [BitVec.toNat_sub, BitVec.toNat_add, hmul]; have := a.rt.isLt; lia
      rw [e]; lia
    xnorm
    refine wpS_rdu' (a := g.rt2) (ws := wsD) (ea := g.rt2 + s.regs.r13.toBitVec * 4#64)
      (off := 4 * (IR.mI a.a.ci - IR.rP a.a.ci)) (by xent) haddr (by lia) (by lia) (fun hrd => ?_)
    xrun hk
    have hnI : IR.mI a.a.ci - IR.rP a.a.ci < g.doms.length := by lia
    have hdlv : LiveE g.σ.store g.doms[IR.mI a.a.ci - IR.rP a.a.ci] := hdlive _ (List.getElem_mem hnI)
    have hdom32 : g.doms[IR.mI a.a.ci - IR.rP a.a.ci] < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hdlv
    have hrdi : (BitVec.setWidth 64 (BitVec.setWidth 32
        (wsD.getD ((s.regs.r13.toBitVec * 4#64).toNat / 8) 0#64 >>>
          (8 * ((s.regs.r13.toBitVec * 4#64).toNat % 8))))).toNat = g.doms[IR.mI a.a.ci - IR.rP a.a.ci] := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hmul,
        ← segU32_off wsD (by lia : (4 * (IR.mI a.a.ci - IR.rP a.a.ci)) % 4 = 0),
        show 4 * (IR.mI a.a.ci - IR.rP a.a.ci) / 4 = IR.mI a.a.ci - IR.rP a.a.ci from by lia,
        hwDc _ hnI, Nat.mod_eq_of_lt hdom32]
    have hok2 : StoreImgOK2 g.σ.store x2.img := by rw [← hσ2]; exact hrep2'.1
    xcallRe hsl with (⟨g.σ.store, x2.img, g.doms[IR.mI a.a.ci - IR.rP a.a.ci]⟩ : SpArgs)
    case room => exact s.regs.rsp.toBitVec.toNat - a.lo.toNat
    case hroom => lia
    case hD => have := s.regs.rsp.toBitVec.isLt; lia
    case hmem =>
      simp only [Reg64s.get64, spineLenC2, ConLecheX86.Prove.F11.G4.P2.callEntry_r15']
      rw [hlo', ConLecheX86.F2.Prove.F11.StreamNested.kcells_at h15B]
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hargs => exact ⟨hok2, hdlv, hrdi⟩
    case hacc =>
      show RdOK s.regs.r15.toBitVec (4 * x2.img.us.length)
      rw [h15B]; exact hka2'.1.2.1
    case hstk =>
      simp only [Reg64s.get64]
      exact StackArea.guard (slack := 0) harea8 (by have := harea8.1; lia)
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s3 hres3
      obtain ⟨kk, hh, hnum, happ, hraxk, hrdxk, hlhd⟩ := hres3
      have hraxk' : s3.regs.rax.toBitVec.toNat = kk := hraxk
      have hrdxk' : s3.regs.rdx.toBitVec.toNat = hh := hrdxk
      simp only [Reg64s.get64, spineLenC2, ConLecheX86.Prove.F11.G4.P2.callEntry_r15']
      rw [hlo']
      obtain ⟨w3, hv3⟩ := Option.isSome_iff_exists.mp hlhd
      obtain ⟨hd1, hdw⟩ := F2.Prove.F11.viewE_span hok2.wf2 hok2.arena hv3
      have hd32 : hh < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hok2.wf2 hlhd
      have hdw3 : hh + 3 ≤ x2.img.us.length :=
        Nat.le_trans (Nat.add_le_add_left (StreamNested.units_e_ge w3) hh) hdw
      have hB3 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := by
        rw [h15B]; exact hka2'.1.2.1
      have hidx3 : s3.regs.rdx.toBitVec.toNat < x2.img.us.length := by rw [hrdxk']; lia
      have hidx31 : s3.regs.rdx.toBitVec.toNat + 3 ≤ x2.img.us.length := by rw [hrdxk']; lia
      have htag3 := F2.Prove.F11.viewE_tag hok2.arena hv3
      have hfl3 := F2.Prove.F11.viewE_fields hok2.arena hv3
      have hS14 : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
      have hσa : g.σ = a.σ := hσ.trans hσ1
      have hM2g : (@minorsFromF2 RState T.I g.pre (IR.rP a.a.ci + (IR.mI a.a.ci - IR.rP a.a.ci) - g.kb) 0 :
          AM RState (List Nat)) g.σ = .ok (v, g.σ) := by have h0 := hM2'; rw [hσ2] at h0; exact h0
      have hdomg : g.doms[IR.mI a.a.ci - IR.rP a.a.ci]? = some g.doms[IR.mI a.a.ci - IR.rP a.a.ci] :=
        List.getElem?_eq_getElem hnI
      have hfn2 : (@getAppFn RState T.I coreWalkFuel g.doms[IR.mI a.a.ci - IR.rP a.a.ci] : AM RState Handle) g.σ =
          .ok (hh, g.σ) :=
        RecOf.getAppFn_of_appFnS (I := T.I) hI coreWalkFuel hwf
          (Nat.lt_of_lt_of_le hdom32 (by show 2 ^ 32 ≤ 3 * 4000000000; decide)) happ
      xnorm
      have hul : x2.img.us.length ≤ 2 ^ 32 := hok2.arena.len ▸ hok2.wf2.cap_le
      have a1 := acc_unit0 (i := s3.regs.rdx.toBitVec) 1 hB3 (by lia) (by lia)
      refine wpS_rd (rd_tag (B := s.regs.r15.toBitVec) (i := s3.regs.rdx.toBitVec) (us := x2.img.us) (by xent) hidx3) (fun g1 => ?_)
      xstep 2
      rotate_left 1
      ·
        rename_i h4
        have h4' := StreamNested.tag_eq_of (t := 4) htag3 (by decide) (by rw [hrdxk'] at h4; exact h4)
        obtain ⟨cn, us, rfl⟩ : ∃ n u, w3 = .const n u := by
          cases w3 <;> simp [ConLecheX86.Prove.Store.tagOf] at h4' <;> exact ⟨_, _, rfl⟩
        obtain ⟨l, hls⟩ := StreamNested.const_ls hok2.wf2 hv3
        obtain ⟨hus1, husw⟩ := StreamNested.viewLs_span hok2.wf2 hok2.arena hls
        have hws32 : x2.img.us.length ≤ 2 ^ 32 := hok2.arena.len ▸ hok2.wf2.cap_le
        have hus32 : us < 2 ^ 32 := by dsimp only [Handle] at husw ⊢; lia
        have hcn := const_n_lt hok2.wf2 hv3
        have hdw4 : hh + 4 ≤ x2.img.us.length :=
          Nat.le_trans (Nat.add_le_add_left (StreamNested.units_const_ge cn us) hh) hdw
        have hidx33 : s3.regs.rdx.toBitVec.toNat + 3 < x2.img.us.length := by rw [hrdxk']; lia
        have hlv3 : x2.img.us.getD (hh + 3) 0#32 = BitVec.ofNat 32 us := StreamNested.const_lvls_unit hfl3 hcn
        have hUS : (BitVec.setWidth 64 (x2.img.us.getD (s3.regs.rdx.toBitVec.toNat + 3) 0#32)).toNat = us := by
          rw [hrdxk', hlv3]; exact StreamNested.zx64 (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hus32)
        have a2 := acc_unit (i := s3.regs.rdx.toBitVec) 12 4 hB3 (by lia) (by lia)
        refine wpS_rd (rd_unit (B := s.regs.r15.toBitVec) (i := s3.regs.rdx.toBitVec) (us := x2.img.us) 12 3 (by xent) rfl hidx33) (fun g2 => ?_)
        xstep 1
        xrun hk
        xcallRe hal with (⟨a.rb, rt3, a.rl⟩ : ConLecheX86.Prove.F11.AllocArgs)
        case room => exact s.regs.rsp.toBitVec.toNat - a.lo.toNat
        case hroom => lia
        case hD => have := s.regs.rsp.toBitVec.isLt; lia
        case hmem =>
          simp only [Reg64s.get64, ibAllocC, ConLecheX86.Prove.F11.G4.P2.callEntry_r14']
          rw [hlo', hS14]
          xent
        case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
        case hdf => first | rfl | exact hdf
        case hargs => exact hroom2'
        case hacc =>
          show IbRoomAcc s.regs.r14.toBitVec rt3 a.rl
          rw [hS14]; exact room_acc_mono hra (by lia) hroom2'.le2
        case hstk =>
          simp only [Reg64s.get64]
          exact StackArea.guard (slack := 0) harea8 (by have := harea8.1; lia)
        case hend =>
          intro ra' a' s' hg hm'
          refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg ?_ ?_ hkept ?_))
          · rw [F7.callEntry_r14]; exact h14
          · rw [F7.callEntry_r15]; exact h15
          · exact ConLecheX86.Prove.F11.G4.P2.end_any' hm' (by xent)
        case hret =>
          intro s4 hres4
          obtain ⟨hrax4, -⟩ := hres4
          have hrax4' : s4.regs.rax.toBitVec = rt3 := hrax4
          refine wpS_post_pure fun hal4 => ?_
          simp only [Reg64s.get64, ibAllocC, ConLecheX86.Prove.F11.G4.P2.callEntry_r14',
            ConLecheX86.Prove.F11.G4.P2.callEntry_rdi, ConLecheX86.Prove.F11.G4.P2.callEntry_rdi'] at hal4 ⊢
          rw [hlo', hS14]
          have hkle : kk ≤ g.doms[IR.mI a.a.ci - IR.rP a.a.ci] := by
            have := ConLecheX86.Prove.F11.G4.P2.numArgsS_le (g.doms[IR.mI a.a.ci - IR.rP a.a.ci] + 1)
              (Nat.lt_succ_self _) hnum
            simpa using this
          have hk32 : kk < 2 ^ 32 := Nat.lt_of_le_of_lt hkle hdom32
          have h4k : (s3.regs.rax.toBitVec * 4#64).toNat = 4 * kk := by
            rw [BitVec.toNat_mul, hraxk', BitVec.toNat_ofNat]; lia
          rw [h4k] at hal4 ⊢
          have hr8 : 4 * kk ≤ round8 (4 * kk) ∧ round8 (4 * kk) < 4 * kk + 8 := by unfold round8; lia
          have hsplit : memRegion rt3 (round8 (4 * kk)) = memRegion rt3 (4 * kk) ∗
              memRegion (rt3 + BitVec.ofNat 64 (4 * kk)) (round8 (4 * kk) - 4 * kk) := by
            rw [← memRegion_split rt3 (4 * kk) _ (by lia)]; congr 1; lia
          rw [hsplit]
          refine wpS_open_pex (SepProp.entails_trans (by xent)
            (sepConj_mono_left (RecOfMotW.memRegion_words32 kk rt3 (by lia)))) fun old hold => ?_
          xrun hk
          have hwr1 : WrOK rt3 (4 * kk) :=
            (room_acc_mono hra (by lia) hroom2'.le2).2.2.2.within
              (by rw [BitVec.sub_self]; simp; have := hal4.1; lia)
          xcallRe hsf with
            (⟨⟨g.σ.store, x2.img, g.doms[IR.mI a.a.ci - IR.rP a.a.ci]⟩, rt3, kk, old⟩ : FillArgs)
          case room => exact s.regs.rsp.toBitVec.toNat - a.lo.toNat
          case hroom => lia
          case hD => have := s.regs.rsp.toBitVec.isLt; lia
          case hmem =>
            simp only [Reg64s.get64, spineFillC2, ConLecheX86.Prove.F11.G4.P2.callEntry_r15']
            rw [hlo']
            try simp only [IbList]
            xent
          case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
          case hdf => first | rfl | exact hdf
          case hargs =>
            refine ⟨hok2, hdlv, hrdi, hrax4', hraxk', hnum, hold, ?_⟩
            show rt3.toNat + 4 * kk ≤ 2 ^ 64
            have := a.rl.isLt; have := hal4.1; have := hroom2'.le2; lia
          case hacc =>
            refine ⟨?_, hwr1⟩
            show RdOK s.regs.r15.toBitVec (4 * x2.img.us.length)
            rw [h15B]; exact hka2'.1.2.1
          case hstk =>
            simp only [Reg64s.get64]
            exact StackArea.guard (slack := 0) harea8 (by have := harea8.1; lia)
          case hend => intro _ _ _ h; exact h.elim
          case hret =>
            intro s5 hres5
            simp only [Reg64s.get64, spineFillC2, ConLecheX86.Prove.F11.G4.P2.callEntry_r15']
            rw [hlo']
            refine wpS_open_pex (entails_of_eq' (sepConj_left_comm _ _ _)) fun args hA => ?_
            obtain ⟨hga, -, hlen⟩ := ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.spine_model T hwf hdom32 hnum happ hA
            refine wpS_open_pex (SepProp.entails_trans (by xent) (sepConj_mono_left
              (RecOfMotW.pad_words rt3 (args.map (BitVec.ofNat 32)) kk (by rw [List.length_map, hlen]))))
              fun wsA hwA => ?_
            obtain ⟨hwA8, hwAc⟩ := hwA
            have hrbxN : s.regs.rbx.toBitVec.toNat = a.rt.toNat := by rw [hrbx]
            have hrlN := a.rl.isLt
            have hargsL : ∀ x ∈ args, LiveE g.σ.store x := RecOf.appArgsAccS_live (I := T.I) hwf2 hA (by simp)
            have hlive : ∀ x ∈ args, LiveE a.σ.store x := by rw [← hσa]; exact hargsL
            have hPc : ∀ j (hj : j < g.pre.length), segU32 wsP j = g.pre[j] := fun j hj => by
              rw [hwPc j hj]; exact Nat.mod_eq_of_lt (ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf12 (hplive _ (List.getElem_mem hj)))
            have hMl : 4 * v.length ≤ 8 * wsM.length := by
              by_cases hv0 : v = []
              · simp [hv0]
              · have := (hsegM.1 hv0).2.2; lia
            have hMc : ∀ j (hj : j < v.length), segU32 wsM j = v[j] := fun j hj => by
              have := hsegM.2 j hj; simpa using this
            have hAc : ∀ j (hj : j < args.length), segU32 wsA j = args[j] := fun j hj => by
              have h0 := hwAc j (by simpa using hj)
              simp only [List.getElem_map, BitVec.toNat_ofNat] at h0
              rw [h0]; exact Nat.mod_eq_of_lt (ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 (hargsL _ (List.getElem_mem hj)))
            have hr8a : round8 (4 * kk) ≤ a.rl.toNat - rt3.toNat := by
              have h1 : rt3.toNat % 8 = 0 := hroom2'.al_top
              have h2 : a.rl.toNat % 8 = 0 := hroom2'.al_lim
              have h3 : 4 * kk ≤ a.rl.toNat - rt3.toNat := hal4.1
              unfold round8; lia
            obtain ⟨hroomT, htopT⟩ := ConLecheX86.Prove.F11.G4.P2.roomOK_alloc hroom2' hr8a (by unfold round8; lia)
            xrun hk
            ·
              rename_i hult _
              have hnp : (s3.regs.rax.toBitVec - s.regs.r13.toBitVec).toNat =
                  args.length - (IR.mI a.a.ci - IR.rP a.a.ci) := by
                have h1 : ¬ s3.regs.rax.toBitVec.toNat < s.regs.r13.toBitVec.toNat := by
                  simpa [BitVec.ult] using hult
                rw [BitVec.toNat_sub]
                have := s.regs.r13.toBitVec.isLt; have := s3.regs.rax.toBitVec.isLt; lia
              xcut (.loop (
                { j := 0, σ := a.σ, x := x2, φ := φ2,
                  rt' := rt3 + BitVec.ofNat 64 (round8 (4 * kk)), R := a.rt.toNat,
                  ws := [a.rt + 56#64, BitVec.setWidth 64 (BitVec.ofNat 32 (IR.rP a.a.ci)), s2.regs.rax.toBitVec, s2.regs.rdx.toBitVec, BitVec.setWidth 64 (x2.img.us.getD (s3.regs.rdx.toBitVec.toNat + 3) 0#32), s4.regs.rax.toBitVec, s3.regs.rax.toBitVec - s.regs.r13.toBitVec] ++ wsP ++ wsD ++ wsM ++ wsA,
                  pre := g.pre, minors := v, us := us, args := args, ps := [],
                  nIdx := IR.mI a.a.ci - IR.rP a.a.ci, rP := IR.rP a.a.ci, PAR := rt3.toNat } : RecOfC.G T))
              case mem =>
                simp only [RecOfC.LoopMem, ← hrbx]
                rw [ConLecheX86.F2.Prove.F11.StreamNested.kcells_at h15B,
                  ← RecOfMotW.join5 (b := s.regs.rbx.toBitVec) (a1 := s.regs.rbx.toBitVec + 56#64) (a2 := g.rt2)
                    (a3 := g.rt') (a4 := rt3) (r := [s.regs.rbx.toBitVec + 56#64, BitVec.setWidth 64 (BitVec.ofNat 32 (IR.rP a.a.ci)), s2.regs.rax.toBitVec, s2.regs.rdx.toBitVec, BitVec.setWidth 64 (x2.img.us.getD (s3.regs.rdx.toBitVec.toNat + 3) 0#32), s4.regs.rax.toBitVec, s3.regs.rax.toBitVec - s.regs.r13.toBitVec]) (ws1 := wsP) (ws2 := wsD) (ws3 := wsM) (ws4 := wsA)
                    (by simp only [List.length_cons, List.length_nil]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
                    (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia) (by lia) (by lia),
                  ← RecOfMotW.rec7_words]
                xsep hm
              case meas => have := hk32; have := hn; lia
              case pre =>
                have hrr := RecOfMotJ.loop_rec_join (rt := a.rt) (w0 := a.rt + 56#64) (w1 := BitVec.setWidth 64 (BitVec.ofNat 32 (IR.rP a.a.ci)))
                  (w2 := s2.regs.rax.toBitVec) (w3 := s2.regs.rdx.toBitVec) (w4 := BitVec.setWidth 64 (x2.img.us.getD (s3.regs.rdx.toBitVec.toNat + 3) 0#32))
                  (w5 := s4.regs.rax.toBitVec) (w6 := s3.regs.rax.toBitVec - s.regs.r13.toBitVec) (wsP := wsP) (wsD := wsD) (wsM := wsM) (wsA := wsA)
                  (pre := g.pre) (minors := v) (us := us) (args := args) (nIdx := IR.mI a.a.ci - IR.rP a.a.ci) hrt8
                  (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
                  (by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia)
                  (by rw [hrax2']; lia) hrdx2 hUS (by rw [hrax4']; lia) hnp
                  (by rw [hwP8]; unfold round8; lia) hPc
                  hMl hMc
                  (by rw [hwA8, hlen]; unfold round8; lia) hAc
                refine ⟨⟨htsp, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, ?_,
                  RecOfC.igeom_trans T hgeo hgeo2', henv2'.trans hxenv, hka2', ?_,
                  Nat.le_trans hφ2' hφ,
                  (by have h0 := ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2 hext_pk hext2_pk; rw [hσ2, hσa] at h0; exact h0),
                  hroomT, ?_⟩,
                  (by first | trivial | exact hrbx), (by first | trivial | rfl), (by first | trivial | rfl),
                  (by first | trivial | exact hr13), (by first | trivial | exact Nat.zero_le _),
                  (by first | trivial | rfl), (by show args.length < 2 ^ 32; rw [hlen]; exact hk32),
                  (by first | trivial | exact hn32), hrr.1, hlive, ?_,
                  (by first | rfl | (simp only [List.take_zero]; rfl) | simp [List.take_zero]), hrr.2⟩
                · first | rfl | exact hdf
                · rw [← hσa, ← hσ2]; exact hrep2'
                · have h0 := hext; rw [hσa] at h0; exact h0
                · dsimp only
                  simp only [List.length_append, List.length_cons, List.length_nil]
                  rw [htopT]; lia
                · exact RecOfStart.loop_start_done T hI hs1 (by lia) hs2 hfn hv rfl (hM2g.trans (by rw [hσa]))
                    hdomg (by rw [← hσa]; exact hfn2) (by rw [← hσa]; exact hv3) (by rw [← hσa]; exact hga)
            ·
              rename_i hult _ _
              have hnp : (0#64 : BitVec 64).toNat = args.length - (IR.mI a.a.ci - IR.rP a.a.ci) := by
                have h1 : s3.regs.rax.toBitVec.toNat < s.regs.r13.toBitVec.toNat := by
                  simpa [BitVec.ult] using hult
                simp only [BitVec.toNat_ofNat]; lia
              xcut (.loop (
                { j := 0, σ := a.σ, x := x2, φ := φ2,
                  rt' := rt3 + BitVec.ofNat 64 (round8 (4 * kk)), R := a.rt.toNat,
                  ws := [a.rt + 56#64, BitVec.setWidth 64 (BitVec.ofNat 32 (IR.rP a.a.ci)), s2.regs.rax.toBitVec, s2.regs.rdx.toBitVec, BitVec.setWidth 64 (x2.img.us.getD (s3.regs.rdx.toBitVec.toNat + 3) 0#32), s4.regs.rax.toBitVec, 0#64] ++ wsP ++ wsD ++ wsM ++ wsA,
                  pre := g.pre, minors := v, us := us, args := args, ps := [],
                  nIdx := IR.mI a.a.ci - IR.rP a.a.ci, rP := IR.rP a.a.ci, PAR := rt3.toNat } : RecOfC.G T))
              case mem =>
                simp only [RecOfC.LoopMem, ← hrbx]
                rw [ConLecheX86.F2.Prove.F11.StreamNested.kcells_at h15B,
                  ← RecOfMotW.join5 (b := s.regs.rbx.toBitVec) (a1 := s.regs.rbx.toBitVec + 56#64) (a2 := g.rt2)
                    (a3 := g.rt') (a4 := rt3) (r := [s.regs.rbx.toBitVec + 56#64, BitVec.setWidth 64 (BitVec.ofNat 32 (IR.rP a.a.ci)), s2.regs.rax.toBitVec, s2.regs.rdx.toBitVec, BitVec.setWidth 64 (x2.img.us.getD (s3.regs.rdx.toBitVec.toNat + 3) 0#32), s4.regs.rax.toBitVec, 0#64]) (ws1 := wsP) (ws2 := wsD) (ws3 := wsM) (ws4 := wsA)
                    (by simp only [List.length_cons, List.length_nil]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
                    (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia) (by lia) (by lia),
                  ← RecOfMotW.rec7_words]
                xsep hm
              case meas => have := hk32; have := hn; lia
              case pre =>
                have hrr := RecOfMotJ.loop_rec_join (rt := a.rt) (w0 := a.rt + 56#64) (w1 := BitVec.setWidth 64 (BitVec.ofNat 32 (IR.rP a.a.ci)))
                  (w2 := s2.regs.rax.toBitVec) (w3 := s2.regs.rdx.toBitVec) (w4 := BitVec.setWidth 64 (x2.img.us.getD (s3.regs.rdx.toBitVec.toNat + 3) 0#32))
                  (w5 := s4.regs.rax.toBitVec) (w6 := 0#64) (wsP := wsP) (wsD := wsD) (wsM := wsM) (wsA := wsA)
                  (pre := g.pre) (minors := v) (us := us) (args := args) (nIdx := IR.mI a.a.ci - IR.rP a.a.ci) hrt8
                  (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
                  (by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia)
                  (by rw [hrax2']; lia) hrdx2 hUS (by rw [hrax4']; lia) hnp
                  (by rw [hwP8]; unfold round8; lia) hPc
                  hMl hMc
                  (by rw [hwA8, hlen]; unfold round8; lia) hAc
                refine ⟨⟨htsp, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, ?_,
                  RecOfC.igeom_trans T hgeo hgeo2', henv2'.trans hxenv, hka2', ?_,
                  Nat.le_trans hφ2' hφ,
                  (by have h0 := ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2 hext_pk hext2_pk; rw [hσ2, hσa] at h0; exact h0),
                  hroomT, ?_⟩,
                  (by first | trivial | exact hrbx), (by first | trivial | rfl), (by first | trivial | rfl),
                  (by first | trivial | exact hr13), (by first | trivial | exact Nat.zero_le _),
                  (by first | trivial | rfl), (by show args.length < 2 ^ 32; rw [hlen]; exact hk32),
                  (by first | trivial | exact hn32), hrr.1, hlive, ?_,
                  (by first | rfl | (simp only [List.take_zero]; rfl) | simp [List.take_zero]), hrr.2⟩
                · first | rfl | exact hdf
                · rw [← hσa, ← hσ2]; exact hrep2'
                · have h0 := hext; rw [hσa] at h0; exact h0
                · dsimp only
                  simp only [List.length_append, List.length_cons, List.length_nil]
                  rw [htopT]; lia
                · exact RecOfStart.loop_start_done T hI hs1 (by lia) hs2 hfn hv rfl (hM2g.trans (by rw [hσa]))
                    hdomg (by rw [← hσa]; exact hfn2) (by rw [← hσa]; exact hv3) (by rw [← hσa]; exact hga)
      ·
        rename_i h4
        have hne4 := StreamNested.tag_ne_of (t := 4) htag3 (by decide) (by rw [hrdxk'] at h4; exact h4)
        have hmodN : (@iotaRecOfF2 RState T.I a.a.ci.cv (IR.mI a.a.ci) (IR.rP a.a.ci) :
            AM RState (Option IotaRec)) a.σ = .ok (none, a.σ) := by
          rw [RecOf.iro_major (I := T.I) (cv := a.a.ci.cv) (mI := IR.mI a.a.ci) (rP := IR.rP a.a.ci)
            (pre := g.pre) (doms := g.doms) (rest := g.rest) (body := g.body) (hd := g.hd) (k := g.kb)
            hI hs1 (by lia) hs2 hfn hv, ← hσa]
          exact RecOf.irm_none (I := T.I) hI hM2g hdomg hfn2 hv3
            (fun n us he => hne4 (by rw [he]; rfl))
        simp only [IbRoom]
        rw [← hS14]
        have hw944 : WrOK (s.regs.r14.toBitVec + 944#64) 8 := by rw [hS14]; exact hra.2.1
        xrun hk
        xend
        rw [hS14, hrbx] at hm
        have hrlN := a.rl.isLt
        have hr : ((a.rt ↦₆₄ (a.rt + 56#64)) ∗
            ((a.rt + 8#64) ↦₆₄ BitVec.setWidth 64 (BitVec.ofNat 32 (IR.rP a.a.ci))) ∗
            ((a.rt + 16#64) ↦₆₄ s2.regs.rax.toBitVec) ∗ ((a.rt + 24#64) ↦₆₄ s2.regs.rdx.toBitVec) ∗
            memRegion (a.rt + 32#64) 8 ∗ memRegion (a.rt + 40#64) 8 ∗ memRegion (a.rt + 48#64) 8 ∗
            ((a.rt + 56#64) ↦₆₄* wsP) ∗ (g.rt2 ↦₆₄* wsD) ∗ (g.rt' ↦₆₄* wsM)) ⊢
            memRegion a.rt (rt3.toNat - a.rt.toNat) := by
          have e1 : rt3.toNat - a.rt.toNat = 56 + (8 * wsP.length + (8 * wsD.length + 8 * wsM.length)) := by
            lia
          have eb : a.rt + BitVec.ofNat 64 56 + BitVec.ofNat 64 (8 * wsP.length) = g.rt2 := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
          have ec : g.rt2 + BitVec.ofNat 64 (8 * wsD.length) = g.rt' := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
          rw [e1, memRegion_split a.rt 56 _ (by lia), RecOfMotW.rec56 a.rt,
            memRegion_split (a.rt + BitVec.ofNat 64 56) (8 * wsP.length) _ (by lia), eb,
            memRegion_split g.rt2 (8 * wsD.length) _ (by lia), ec]
          refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
            (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
              (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
                (sepConj_mono (RecOfMotW.words_region (a.rt + 56#64) wsP (by lia))
                  (sepConj_mono (RecOfMotW.words_region g.rt2 wsD (by lia))
                    (RecOfMotW.words_region g.rt' wsM (by lia))))))))))) ?_
          simp only [sepConj_assoc]
          exact entails_refl _
        refine RecOfNoneRun.iro_ret_none_rec T a.σ x2 φ2 rt3 _ s.regs.rsp.toBitVec
          (s.regs.rsp.toBitVec ↦₆₄ a.rt) ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ g.rt2)
          (memRegion (s.regs.rsp.toBitVec + 16#64) 8) (memRegion (s.regs.rsp.toBitVec + 24#64) 8)
          (memRegion (s.regs.rsp.toBitVec + 32#64) 8)
          ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.r13.toBitVec)
          ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.r12.toBitVec)
          ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.rbp.toBitVec)
          ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec)
          ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec)
          (by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia)
          (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _) (entails_refl _) (entails_refl _)
          (entails_refl _) (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _)
          (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _)
          (by show s.regs.rsp.toBitVec + 80#64 = t.regs.rsp.toBitVec + 8#64; rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
          (by first | rfl | exact hdf) rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept hmodN
          (by rw [← hσa, ← hσ2]; exact hrep2') (RecOfC.igeom_trans T hgeo hgeo2') hka2'
          (by have h0 := hext; rw [hσa] at h0; exact h0) (Nat.le_trans hφ2' hφ)
          (by have h0 := ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2 hext_pk hext2_pk; rw [hσ2, hσa] at h0; exact h0)
          (henv2'.trans hxenv)
          hroom (by lia) hroom2'.le2 hr ?_
        show m ⊨ _
        rw [ConLecheX86.F2.Prove.F11.StreamNested.kcells_at h15B]
        xsep hm

end Region

end ConLecheX86.F2.Prove.F11.Iota.RecOfMot
