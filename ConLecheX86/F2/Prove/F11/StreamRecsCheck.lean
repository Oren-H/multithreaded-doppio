import ConLecheX86.Prove.F11.StreamRecsCheckCode
import ConLecheX86.Prove.F11.StreamRO
import ConLecheX86.F2.Prove.F11.G4Callees
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.Prove.F11.StreamRulesShape

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.StreamRecsCheck
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.StreamRecsCheckCode (code)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

/-- A generated recursor (`OUT`'s entries). -/
abbrev GE := CValH × TargetMajor × List Handle

/-! ## The model, one pair at a time -/

section Model

variable (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV)

theorem recs_cons (rc : RecShape) (rcs : List RecShape) (g : GE) (gs : List GE) :
    @streamRecsCheckF2 RState I mode fe (rc :: rcs) (g :: gs) =
      (@streamRecCheckF2 RState I mode fe rc g >>= fun _ => @streamRecsCheckF2 RState I mode fe rcs gs) := rfl

/-- `ib_stream_nested_ok`'s model (`nestedOkIC`). -/
noncomputable def nestedM (rc : RecShape) (M : TargetMajor) : RM Bool := do
  let f ← @generatedFireF2 RState I M rc.rP
  @streamNestedOkF2 RState I rc.cvR.type rc.mI rc.rP f

def Done (rcs : List RecShape) (gs : List GE) (σ0 : RState) (i : Nat) (σi : RState) : Prop :=
  @streamRecsCheckF2 RState I mode fe rcs gs σ0 = @streamRecsCheckF2 RState I mode fe (rcs.drop i) (gs.drop i) σi

def DoneR (rcs : List RecShape) (gs : List GE) (σ0 : RState) (i : Nat) (σ : RState) : Prop :=
  ∃ (hi : i < rcs.length) (hg : i < gs.length),
    @streamRecsCheckF2 RState I mode fe rcs gs σ0 =
      (@streamRulesCheckF2 RState I mode fe gs[i].1.levelParams rcs[i].rP rcs[i].rules gs[i].2.2 >>= fun _ =>
        @streamRecsCheckF2 RState I mode fe (rcs.drop (i + 1)) (gs.drop (i + 1))) σ

variable {I mode fe}

theorem Done.zero (rcs : List RecShape) (gs : List GE) (σ0 : RState) : Done I mode fe rcs gs σ0 0 σ0 := by
  simp only [Done, List.drop_zero]

/-- Pair `i`'s shape and nested checks passed: what is left is the comparison, then the rest. -/
theorem Done.nested {rcs : List RecShape} {gs : List GE} {σ0 σ σ1 : RState} {i : Nat}
    (hi : i < rcs.length) (hg : i < gs.length) (hd : Done I mode fe rcs gs σ0 i σ)
    (hS : StreamRulesShape.ShapeOK rcs[i].rules gs[i].2.1.ctors)
    (hN : nestedM I rcs[i] gs[i].2.1 σ = .ok (true, σ1)) :
    @streamRecsCheckF2 RState I mode fe rcs gs σ0 =
      (@streamRecCompareF2 RState I mode fe rcs[i] gs[i] >>= fun _ =>
        @streamRecsCheckF2 RState I mode fe (rcs.drop (i + 1)) (gs.drop (i + 1))) σ1 := by
  rw [hd, List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hg, recs_cons]
  have hS' : (streamRulesShape (σ := RState) rcs[i].rules gs[i].2.1.ctors) σ = .ok ((), σ) := @hS RState I σ
  cases hF : (@generatedFireF2 RState I gs[i].2.1 rcs[i].rP) σ with
  | error e =>
    have : nestedM I rcs[i] gs[i].2.1 σ = .error e := RM.bind_err hF
    rw [this] at hN; cases hN
  | ok p =>
    obtain ⟨f, σ'⟩ := p
    have hN' : (@streamNestedOkF2 RState I rcs[i].cvR.type rcs[i].mI rcs[i].rP f) σ' = .ok (true, σ1) := by
      have : nestedM I rcs[i] gs[i].2.1 σ = (@streamNestedOkF2 RState I rcs[i].cvR.type rcs[i].mI rcs[i].rP f) σ' :=
        RM.bind_ok hF
      rw [← this]; exact hN
    simp only [streamRecCheckF2, bind_assoc]
    rw [RM.bind_ok hS', RM.bind_ok hF, RM.bind_ok hN']
    rfl

theorem compare_eq {β : Type} (rc : RecShape) (g : GE) (k : Unit → RM β) (σ : RState)
    (h : rc.cvR.type = g.1.type) :
    (@streamRecCompareF2 RState I mode fe rc g >>= k) σ =
      (@streamRulesCheckF2 RState I mode fe g.1.levelParams rc.rP rc.rules g.2.2 >>= k) σ := by
  have hb : (rc.cvR.type == g.1.type) = true := by rw [h]; exact beq_self_eq_true _
  simp only [streamRecCompareF2, hb]
  rfl

theorem compare_ne {β : Type} (rc : RecShape) (g : GE) (k : Unit → RM β) (σ σ2 : RState)
    (h : rc.cvR.type ≠ g.1.type)
    (hT : @recTyCheckF2 RState I mode fe g.1.levelParams (rc.mI + 1) rc.cvR.type g.1.type σ = .ok ((), σ2)) :
    (@streamRecCompareF2 RState I mode fe rc g >>= k) σ =
      (@streamRulesCheckF2 RState I mode fe g.1.levelParams rc.rP rc.rules g.2.2 >>= k) σ2 := by
  have hb : (rc.cvR.type == g.1.type) = false := beq_eq_false_iff_ne.2 h
  simp only [streamRecCompareF2, hb, Bool.false_eq_true, ite_false, bind_assoc]
  exact RM.bind_ok hT

theorem DoneR.step {rcs : List RecShape} {gs : List GE} {σ0 σ σ3 : RState} {i : Nat}
    (hd : DoneR I mode fe rcs gs σ0 i σ)
    (hR : ∀ (hi : i < rcs.length) (hg : i < gs.length),
      @streamRulesCheckF2 RState I mode fe gs[i].1.levelParams rcs[i].rP rcs[i].rules gs[i].2.2 σ = .ok ((), σ3)) :
    Done I mode fe rcs gs σ0 (i + 1) σ3 := by
  obtain ⟨hi, hg, e⟩ := hd
  rw [Done, e, RM.bind_ok (hR hi hg)]

theorem Done.last {rcs : List RecShape} {gs : List GE} {σ0 σ : RState} {i : Nat}
    (hd : Done I mode fe rcs gs σ0 i σ) (h1 : rcs.length ≤ i) (h2 : gs.length ≤ i) :
    @streamRecsCheckF2 RState I mode fe rcs gs σ0 = .ok ((), σ) := by
  rw [hd, List.drop_eq_nil_of_le h1, List.drop_eq_nil_of_le h2]; rfl

end Model

/-! ## Small facts -/

/-- A copy of a record of the chunks is one with the chunks (`ro_take`, `ro_give`). -/
theorem ro_eq {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) :
    (ROCells R ∗ (a ↦₆₄ᵣ* rec)) = ROCells R :=
  SepProp.ext (funext fun hh => propext ⟨fun x => ro_give h hh x, fun x => ro_take h hh x⟩)

theorem roAcc_mem [XHost] {R : RO} {c : BitVec 64 × List (BitVec 64)} (hR : ROAcc R) (hc : c ∈ R) :
    RdOK c.1 (8 * c.2.length) := by
  induction R with
  | nil => cases hc
  | cons c' R ih =>
    simp only [ROAcc] at hR
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hR.1
    · exact ih hR.2 hc

theorem roAcc_rd [XHost] {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hR : ROAcc R) (h : InRO R a rec) :
    RdOK a (8 * rec.length) := by
  obtain ⟨c, hc, o, rfl, hl, -⟩ := h
  exact (roAcc_mem hR hc).sub (8 * o) (8 * rec.length) (by lia)

theorem rcLive_ext {st st' : Store} {rc : RecShape} (hx : st.Ext st') (h : RcLive st rc) : RcLive st' rc :=
  ⟨h.1.ext hx, fun r hr => (h.2 r hr).ext hx⟩

theorem gLive_ext {st st' : Store} {g : GE} (hx : st.Ext st') (h : GLive st g) : GLive st' g :=
  ⟨h.1.ext hx, fun r hr => (h.2 r hr).ext hx⟩

/-- The top 8 bytes of a stack area. -/
theorem split8 {lo r q : BitVec 64} (hq : r = q + 8#64) (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion q 8 ∗ memRegion lo (q.toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e1 : r - BitVec.ofNat 64 8 = q := by rw [hq]; exact BitVec.add_sub_cancel _ _
  have e2 : r.toNat - 8 = q.toNat := by
    have hr := r.isLt
    have : q = r - 8#64 := by rw [hq]; exact (BitVec.add_sub_cancel _ _).symm
    rw [this, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
  rw [e1, e2]

/-- **The frame of the entry**: the 7 words below `r` (four pushes, three locals), the area below them. -/
theorem frame7 {lo r : BitVec 64} (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
        (memRegion (r - 48#64) 8 ∗ (memRegion (r - 56#64) 8 ∗ memRegion lo ((r - 56#64).toNat - lo.toNat))))))) := by
  have hr := r.isLt
  have hk : ∀ c : Nat, c ≤ 56 → (r - BitVec.ofNat 64 c).toNat = r.toNat - c := by
    intro c hc; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [split8 (q := r - 8#64) (BitVec.sub_add_cancel _ _).symm (by lia)]
  rw [split8 (q := r - 16#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 8 (by lia)]; lia)]
  rw [split8 (q := r - 24#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 16 (by lia)]; lia)]
  rw [split8 (q := r - 32#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 24 (by lia)]; lia)]
  rw [split8 (q := r - 40#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 32 (by lia)]; lia)]
  rw [split8 (q := r - 48#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 40 (by lia)]; lia)]
  rw [split8 (q := r - 56#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 48 (by lia)]; lia)]

/-- **The frame at the return**, from the loop's `rsp` `p` (the entry's `p + 56`), split in eight. -/
theorem frame7s {lo p : BitVec 64} (h : lo.toNat + 56 ≤ (p + 56#64).toNat) :
    memRegion lo ((p + 56#64).toNat - lo.toNat) = memRegion (p + 48#64) 8 ∗ (memRegion (p + 40#64) 8 ∗
      (memRegion (p + 32#64) 8 ∗ (memRegion (p + 24#64) 8 ∗ (memRegion (p + 16#64) 8 ∗
        (memRegion (p + 8#64) 8 ∗ (memRegion p 8 ∗ memRegion lo (p.toNat - lo.toNat))))))) := by
  rw [frame7 h]
  have e1 : p + 56#64 - 8#64 = p + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : p + 56#64 - 16#64 = p + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : p + 56#64 - 24#64 = p + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : p + 56#64 - 32#64 = p + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : p + 56#64 - 40#64 = p + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : p + 56#64 - 48#64 = p + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : p + 56#64 - 56#64 = p := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, e6, e7]

/-- A give-up: everything but the caller's frame `R` is dropped. -/
theorem give_up_mem {P R : SepProp} {m : Mem 64} (X : SepProp) (h : P ⊢ X ∗ R) (hm : m ⊨ P) :
    m ⊨ anyHeap ∗ R :=
  any_frame (Satisfies.mono h hm)

/-! ## The records -/

/-- The body of `RecsIn` at the SHAPE words `shw` and the OUT words `ow`. -/
def RecsAt (R : RO) (sh o : BitVec 64) (rcs : List RecShape) (gs : List GE) (shw ow : List (BitVec 64)) : Prop :=
  InRO R sh shw ∧ shw.length = 9 ∧ (lo32 shw 1).toNat = rcs.length ∧
    (∀ j (hj : j < rcs.length), RsIn R (shw.getD 8 0#64 + BitVec.ofNat 64 (48 * j)) rcs[j]) ∧
    InRO R o ow ∧ ow.length = 1 + 4 * gs.length ∧ (ow.getD 0 0#64).toNat = gs.length ∧
    ∀ j (hj : j < gs.length), OeIn R (o + BitVec.ofNat 64 (8 + 32 * j)) gs[j]

theorem recsIn_iff {R : RO} {sh o : BitVec 64} {rcs : List RecShape} {gs : List GE} :
    RecsIn R sh o rcs gs ↔ ∃ shw ow, RecsAt R sh o rcs gs shw ow := Iff.rfl

/-- The pairs the loop runs. -/
abbrev nP (x : RecsArgs) : Nat := min x.rcs.length x.gs.length

/-! ## The cuts -/

variable [XHost] (T : TierI) (FR : Store → RO → BitVec 64 → TargetMajor → Nat → Prop)

/-- The ghost of a cut after `i` pairs: the model state, the image, the fuel word, the room's top. -/
structure G where
  i : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64

inductive Cut (T : TierI) | entry | loop (g : G T) | rules (g : G T) | len (g : G T)

def Regs (nd : Nat) (shw : List (BitVec 64)) (a : IArgs T RecsArgs) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧
    s.regs.rbx.toBitVec = shw.getD 8 0#64 + BitVec.ofNat 64 (48 * g.i) ∧
    s.regs.rbp.toBitVec = a.a.o + BitVec.ofNat 64 (8 + 32 * g.i) ∧
    s.regs.r12.toBitVec.toNat = nP a.a - g.i ∧ g.i ≤ nP a.a ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (recsCheckIC T FR nd).args a s0 ∧
      (recsCheckIC T FR nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl

def FrameM (shw ow : List (BitVec 64)) (a : IArgs T RecsArgs) (R : SepProp) (ra : Int64) (t s : MachineData)
    (g : G T) : SepProp :=
  ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ow.getD 0 0#64) ∗
    (s.regs.rsp.toBitVec ↦₆₄ BitVec.setWidth 64 (BitVec.setWidth 32 (shw.getD 1 0#64))) ∗
    ROCells a.a.R ∗ KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
    memRegion a.rt (g.rt.toNat - a.rt.toNat) ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

def cuts (nd : Nat) (shw ow : List (BitVec 64)) (a : IArgs T RecsArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_stream_recs_check"
    | .loop _ => "ib_stream_recs_check__loop"
    | .rules _ => "ib_stream_recs_check__rules"
    | .len _ => "ib_stream_recs_check__len"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (recsCheckIC T FR nd).args a s ∧ (recsCheckIC T FR nd).acc a s
    | .loop g => fun s => Regs T FR nd shw a t s g ∧ g.i < nP a.a ∧
        Done T.I a.a.mode a.fe a.a.rcs a.a.gs a.σ g.i g.σ
    | .rules g => fun s => Regs T FR nd shw a t s g ∧ g.i < nP a.a ∧
        DoneR T.I a.a.mode a.fe a.a.rcs a.a.gs a.σ g.i g.σ
    | .len g => fun s => Regs T FR nd shw a t s g ∧ g.i = nP a.a ∧
        Done T.I a.a.mode a.fe a.a.rcs a.a.gs a.σ g.i g.σ
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((recsCheckIC T FR nd).pre a t.noMem ∗ R))
    | .loop g | .rules g | .len g => fun s => SepProp.Satisfies (FrameM T shw ow a R ra t s g)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop g => fun _ => 2 * (nP a.a - g.i) + 2
    | .rules g => fun _ => 2 * (nP a.a - g.i) + 1
    | .len _ => fun _ => 0

theorem regs0 {nd : Nat} {shw : List (BitVec 64)} {a : IArgs T RecsArgs} {t s s' : MachineData}
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hdf : s'.df = false)
    (hkept : Kept t s') (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hargs : (recsCheckIC T FR nd).args a s)
    (hacc : (recsCheckIC T FR nd).acc a s)
    (h1 : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 56#64) (h2 : s'.regs.rbx.toBitVec = shw.getD 8 0#64)
    (h3 : s'.regs.rbp.toBitVec = s.regs.rsi.toBitVec + 8#64) (h4 : s'.regs.r12.toBitVec.toNat = nP a.a)
    (h5 : s'.regs.r14 = s.regs.r14) (h6 : s'.regs.r15 = s.regs.r15) :
    Regs T FR nd shw a t s' ⟨0, a.σ, a.x, a.φ, a.rt⟩ := by
  obtain ⟨-, -, -, -, h14, h15⟩ := hsaved
  obtain ⟨hS, hB, ⟨-, hsi, -, -, -, -⟩, hrep, -, -, -, hroom⟩ := id hargs
  obtain ⟨hka, -, -, -⟩ := id hacc
  refine ⟨?_, ?_, ?_, ?_, Nat.zero_le _, h5.trans h14, h6.trans h15, hdf, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩,
    hsp ▸ hal, hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka, ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩, Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom⟩
  · rw [← hsp, h1]; exact (BitVec.sub_add_cancel _ _).symm
  · rw [h2]; simp
  · rw [h3, ← hsi]; simp
  · rw [h4]; rfl
  · rw [← h14]; exact hS
  · rw [← h15]; exact hB

theorem mem0 {shw ow : List (BitVec 64)} {a : IArgs T RecsArgs} {R : SepProp} {ra : Int64} {t s s' : MachineData}
    {m : DataMem} (h1 : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 56#64)
    (hsaved : Kraken.X64.SysV.SavedRegs t s) (hinS : InRO a.a.R s.regs.rdi.toBitVec shw)
    (hinO : InRO a.a.R s.regs.rsi.toBitVec ow)
    (hm : m ⊨ (s.regs.rsp.toBitVec - 48#64) ↦₆₄ ow.getD 0 0#64 ∗
      (s.regs.rsp.toBitVec - 56#64) ↦₆₄ BitVec.setWidth 64 (BitVec.setWidth 32 (shw.getD 1 0#64 >>> 0)) ∗
        (s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec ∗
          (s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec ∗
            (s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec ∗
              (s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec ∗
                s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
                  (KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
                    ((ROCells a.a.R ∗ s.regs.rsi.toBitVec ↦₆₄ᵣ* ow) ∗ s.regs.rdi.toBitVec ↦₆₄ᵣ* shw) ∗
                      memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗
                        memRegion a.lo ((s.regs.rsp.toBitVec - 56#64).toNat - a.lo.toNat)) ∗ R) :
    m ⊨ FrameM T shw ow a R ra t s' ⟨0, a.σ, a.x, a.φ, a.rt⟩ := by
  obtain ⟨hbx, hbp, h12, h13, -, -⟩ := hsaved
  rw [ro_eq hinO, ro_eq hinS, BitVec.ushiftRight_zero, hbx, hbp, h12, h13] at hm
  delta FrameM
  rw [h1]
  have e1 : s.regs.rsp.toBitVec - 56#64 + 56#64 = s.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
  have e2 : s.regs.rsp.toBitVec - 56#64 + 48#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : s.regs.rsp.toBitVec - 56#64 + 40#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : s.regs.rsp.toBitVec - 56#64 + 32#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : s.regs.rsp.toBitVec - 56#64 + 24#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : s.regs.rsp.toBitVec - 56#64 + 16#64 = s.regs.rsp.toBitVec - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : s.regs.rsp.toBitVec - 56#64 + 8#64 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, e6, e7, Nat.sub_self, memRegion_zero]
  xsep hm

theorem regs_mv {nd : Nat} {shw : List (BitVec 64)} {a : IArgs T RecsArgs} {t s s' : MachineData} {g g' : G T}
    (hr : Regs T FR nd shw a t s g) (h1 : s'.regs.rsp = s.regs.rsp)
    (h2 : s'.regs.rbx.toBitVec = shw.getD 8 0#64 + BitVec.ofNat 64 (48 * g'.i))
    (h3 : s'.regs.rbp.toBitVec = a.a.o + BitVec.ofNat 64 (8 + 32 * g'.i))
    (h4 : s'.regs.r12.toBitVec.toNat = nP a.a - g'.i) (hi : g'.i ≤ nP a.a)
    (h5 : s'.regs.r14 = s.regs.r14) (h6 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = false) (hkept : Kept t s')
    (hrep1 : KRep T.V a.fe g'.x g'.σ) (hgeo1 : IGeom T g.x g'.x) (hka1 : KAcc T.V a.S a.B g'.x)
    (hext1 : g.σ.store.Ext g'.σ.store) (hφ1 : g'.φ ≤ g.φ) (hext1_pk : ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store g'.σ.store g.x.img g'.x.img) (hrt1 : g.rt.toNat ≤ g'.rt.toNat)
    (hroom1 : IbRoomOK a.rb g'.rt a.rl) :
    Regs T FR nd shw a t s' g' := by
  obtain ⟨htsp, -, -, -, -, h14, h15, -, -, hS, hB, hs0, hal, -, hgeo, -, hext, hφ, hext_pk, hrt, -⟩ := hr
  exact ⟨by rw [h1]; exact htsp, h2, h3, h4, hi, h5.trans h14, h6.trans h15, hdf, hkept, hS, hB, hs0, hal, hrep1,
    ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1, hka1, ConLecheX86.Model.Store.Ext.trans hext hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), Nat.le_trans hrt hrt1, hroom1⟩

/-! ## The regions -/

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 64 ≤ nd) (shw ow : List (BitVec 64))
    (a : IArgs T RecsArgs) (hrin : RecsAt a.a.R a.a.sh a.a.o a.a.rcs a.a.gs shw ow) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts T FR nd shw ow a R ra t).Region ((recsCheckIC T FR nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, -, -, -, -⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, hxa, harea⟩ := id hacc
  obtain ⟨hinS, hlS, hnR, hRs, hinO, hlO, hnG, hOe⟩ := hrin
  have hneed' : a.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h56 : a.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) h56
  have hxa' : ROAcc a.a.R := hxa
  have hrdS := roAcc_rd hxa' hinS
  have hrdO := roAcc_rd hxa' hinO
  rw [← hdi] at hinS hrdS
  rw [← hsi] at hinO hrdO
  have hnRv : (BitVec.setWidth 64 (BitVec.setWidth 32 (shw.getD 1 0#64 >>> 0))).toNat = a.a.rcs.length := by
    rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
    exact hnR
  have hR32 : a.a.rcs.length < 2 ^ 32 := hnR ▸ BitVec.isLt _
  have hl9 : 8 < shw.length := by lia
  have hl1 : 0 < ow.length := by lia
  simp only [recsCheckIC]
  delta ibC MachineData.noMem
  dsimp only
  rw [← hsp, frame7 h56, ← ro_eq hinS, ← ro_eq hinO]
  xrun hk
  ·
    have hz : BitVec.setWidth 64 (BitVec.setWidth 32 (shw.getD 1 0#64 >>> 0)) = 0#64 := by assumption
    have hc : (ow.getD 0 0#64).ult (BitVec.setWidth 64 (BitVec.setWidth 32 (shw.getD 1 0#64 >>> 0))) = false := by
      assumption
    simp only [BitVec.ult, decide_eq_false_iff_not, hnG, hnRv] at hc
    have hz' : a.a.rcs.length = 0 := by rw [← hnRv, hz]; rfl
    xcut (.len ⟨0, a.σ, a.x, a.φ, a.rt⟩)
    · refine ⟨regs0 T FR hsp hsaved hdf hkept hal hargs hacc rfl rfl rfl ?_ rfl rfl, ?_, Done.zero _ _ _⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (shw.getD 1 0#64 >>> 0))).toNat = _
        rw [hnRv]; simp only [nP]; lia
      · simp only [nP]; lia
    · exact mem0 T rfl hsaved hinS hinO hm
    all_goals first | lia | decide
  ·
    have hnz : (BitVec.setWidth 64 (BitVec.setWidth 32 (shw.getD 1 0#64 >>> 0)) == 0#64) = false := by assumption
    have hc : (ow.getD 0 0#64).ult (BitVec.setWidth 64 (BitVec.setWidth 32 (shw.getD 1 0#64 >>> 0))) = false := by
      assumption
    simp only [BitVec.ult, decide_eq_false_iff_not, hnG, hnRv] at hc
    have hpos : 0 < a.a.rcs.length := by
      have h1 := beq_eq_false_iff_ne.1 hnz
      have h2 : (BitVec.setWidth 64 (BitVec.setWidth 32 (shw.getD 1 0#64 >>> 0))).toNat ≠ 0 :=
        fun h => h1 (BitVec.eq_of_toNat_eq (by simpa using h))
      lia
    xcut (.loop ⟨0, a.σ, a.x, a.φ, a.rt⟩)
    · refine ⟨regs0 T FR hsp hsaved hdf hkept hal hargs hacc rfl rfl rfl ?_ rfl rfl, ?_, Done.zero _ _ _⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (shw.getD 1 0#64 >>> 0))).toNat = _
        rw [hnRv]; simp only [nP]; lia
      · simp only [nP]; lia
    · exact mem0 T rfl hsaved hinS hinO hm
    all_goals first | lia | decide | (simp only [nP]; lia)
  ·
    have hz : ow.getD 0 0#64 = 0#64 := by assumption
    have hc : (ow.getD 0 0#64).ult (BitVec.setWidth 64 (BitVec.setWidth 32 (shw.getD 1 0#64 >>> 0))) = true := by
      assumption
    simp only [BitVec.ult, decide_eq_true_eq, hnG, hnRv] at hc
    have hz' : a.a.gs.length = 0 := by rw [← hnG, hz]; rfl
    xcut (.len ⟨0, a.σ, a.x, a.φ, a.rt⟩)
    · refine ⟨regs0 T FR hsp hsaved hdf hkept hal hargs hacc rfl rfl rfl ?_ rfl rfl, ?_, Done.zero _ _ _⟩
      · show (ow.getD 0 0#64).toNat = _
        rw [hnG]; simp only [nP]; lia
      · simp only [nP]; lia
    · exact mem0 T rfl hsaved hinS hinO hm
    all_goals first | lia | decide
  ·
    have hnz : (ow.getD 0 0#64 == 0#64) = false := by assumption
    have hc : (ow.getD 0 0#64).ult (BitVec.setWidth 64 (BitVec.setWidth 32 (shw.getD 1 0#64 >>> 0))) = true := by
      assumption
    simp only [BitVec.ult, decide_eq_true_eq, hnG, hnRv] at hc
    have hpos : 0 < a.a.gs.length := by
      have h1 := beq_eq_false_iff_ne.1 hnz
      have h2 : (ow.getD 0 0#64).toNat ≠ 0 := fun h => h1 (BitVec.eq_of_toNat_eq (by simpa using h))
      lia
    xcut (.loop ⟨0, a.σ, a.x, a.φ, a.rt⟩)
    · refine ⟨regs0 T FR hsp hsaved hdf hkept hal hargs hacc rfl rfl rfl ?_ rfl rfl, ?_, Done.zero _ _ _⟩
      · show (ow.getD 0 0#64).toNat = _
        rw [hnG]; simp only [nP]; lia
      · simp only [nP]; lia
    · exact mem0 T rfl hsaved hinS hinO hm
    all_goals first | lia | decide | (simp only [nP]; lia)

set_option maxHeartbeats 4000000 in
theorem r_len {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 64 ≤ nd) (shw ow : List (BitVec 64))
    (a : IArgs T RecsArgs) (hrin : RecsAt a.a.R a.a.sh a.a.o a.a.rcs a.a.gs shw ow) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : G T) :
    (cuts T FR nd shw ow a R ra t).Region ((recsCheckIC T FR nd).Outcome 0 a R ra t) (.len g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, hr12, hile, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo,
    hka, hext, hφ, hext_pk, hrt, hroom⟩, hieq, hdone⟩ := hpre
  obtain ⟨-, -, -, -, -, -, hneed, -⟩ := id hargs
  obtain ⟨-, -, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  obtain ⟨hinS, hlS, hnR, hRs, hinO, hlO, hnG, hOe⟩ := hrin
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hts : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by lia)
  rw [hts] at hsr hsw
  delta FrameM
  xrun hk
  ·
    xend
    refine ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.exhausted h14 h15 hdf hkept ?_
    simp only [← sepConj_assoc] at hm
    exact any_frame hm
  ·
    have heq : BitVec.setWidth 64 (BitVec.setWidth 32 (shw.getD 1 0#64)) = ow.getD 0 0#64 := by assumption
    xend
    have hn1 : (BitVec.setWidth 64 (BitVec.setWidth 32 (shw.getD 1 0#64))).toNat = a.a.rcs.length := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]; exact hnR
    have hn2 : a.a.rcs.length = a.a.gs.length := by rw [← hn1, ← hnG, heq]
    have hd' := Done.last hdone (by simp only [nP] at hieq; lia) (by simp only [nP] at hieq; lia)
    refine ConLecheX86.F2.Prove.F11.ibC.out_ret T () g.σ g.x g.φ g.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨hd', trivial, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ ?_
    · show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    dsimp only
    rw [htsp, frame7s (lo := a.lo) (p := s.regs.rsp.toBitVec) (by rw [← htsp]; lia)]
    xsep hm

set_option maxHeartbeats 4000000 in
theorem r_rules {k : Nat} (hk : XInfixAt code k) (nd nr : Nat) (hnd : 64 + nr ≤ nd)
    (hR : (rulesCheckIC T nr).Meets 0 (Kraken.Labels.label! "ib_stream_rules_check"))
    (shw ow : List (BitVec 64)) (a : IArgs T RecsArgs) (hrin : RecsAt a.a.R a.a.sh a.a.o a.a.rcs a.a.gs shw ow)
    (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T FR nd shw ow a R ra t).Region ((recsCheckIC T FR nd).Outcome 0 a R ra t) (.rules g) := by
  xenter hk
  obtain ⟨hregs, hilt, hdone⟩ := hpre
  obtain ⟨htsp, hrbx, hrbp, hr12, hile, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo,
    hka, hext, hφ, hext_pk, hrt, hroom⟩ := id hregs
  obtain ⟨-, -, ⟨-, -, -, hlR, hlG, hdnG, -⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, hxa, harea⟩ := id hacc
  rw [hs0] at hneed harea
  obtain ⟨hinS, hlS, hnR, hRs, hinO, hlO, hnG, hOe⟩ := hrin
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hts : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by lia)
  rw [hts] at hsr hsw
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 64) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  have hiR : g.i < a.a.rcs.length := by simp only [nP] at hilt; lia
  have hiG : g.i < a.a.gs.length := by simp only [nP] at hilt; lia
  delta FrameM
  xrun hk
  xcallI hR with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
      ⟨a.a.R, a.a.mode, s.regs.rbp.toBitVec, s.regs.rbx.toBitVec, a.a.rcs[g.i], a.a.gs[g.i]⟩⟩ :
      IArgs T RulesArgs) (frame := F1)
  case hmem =>
    delta IAt
    dsimp only
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs =>
    refine ⟨rfl, rfl, ?_, ?_, rcLive_ext hext (hlR _ (List.getElem_mem hiR)),
      gLive_ext hext (hlG _ (List.getElem_mem hiG)), decNs_isSome_ext hext (hdnG _ (List.getElem_mem hiG))⟩
    · show OeIn a.a.R s.regs.rbp.toBitVec a.a.gs[g.i]
      rw [hrbp]; exact hOe _ hiG
    · show RsIn a.a.R s.regs.rbx.toBitVec a.a.rcs[g.i]
      rw [hrbx]; exact hRs _ hiR
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nr + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra.mono hrt hroom.le2
  case hxacc => exact hxa
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · simp only [← sepConj_assoc] at hm'
      exact any_frame hm'
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hM1 _ hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
    cases v
    have hd1 : Done T.I a.a.mode a.fe a.a.rcs a.a.gs a.σ (g.i + 1) σ1 := DoneR.step hdone (fun _ _ => hM1)
    delta IAt
    dsimp only
    have hr1 : (s.regs.r12.toBitVec - 1#64).toNat = s.regs.r12.toBitVec.toNat - 1 := by
      have := s.regs.r12.toBitVec.isLt
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
    have hbx1 : s.regs.rbx.toBitVec + 48#64 = shw.getD 8 0#64 + BitVec.ofNat 64 (48 * (g.i + 1)) := by
      rw [hrbx, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have hbp1 : s.regs.rbp.toBitVec + 32#64 = a.a.o + BitVec.ofNat 64 (8 + 32 * (g.i + 1)) := by
      rw [hrbp, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    xrun hk
    ·
      have hne : (s.regs.r12.toBitVec - 1#64 == 0#64) = false := by assumption
      have h1 := beq_eq_false_iff_ne.1 hne
      have hpos : (s.regs.r12.toBitVec - 1#64).toNat ≠ 0 := fun h => h1 (BitVec.eq_of_toNat_eq (by simpa using h))
      have hi1 : g.i + 1 < nP a.a := by lia
      xcut (.loop ⟨g.i + 1, σ1, x1, φ1, rt1⟩)
      · refine ⟨regs_mv T FR hregs rfl hbx1 hbp1 ?_ (Nat.le_of_lt hi1) rfl rfl ?_ hkept hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1
          hroom1, hi1, hd1⟩
        · show (s.regs.r12.toBitVec - 1#64).toNat = nP a.a - (g.i + 1)
          rw [hr1]; lia
        · first | rfl | exact hdf
      · delta FrameM
        dsimp only
        rw [← junk_join hrt hrt1]
        xsep hm
      all_goals lia
    ·
      have hz : s.regs.r12.toBitVec - 1#64 = 0#64 := by assumption
      have hz' : (s.regs.r12.toBitVec - 1#64).toNat = 0 := by rw [hz]; rfl
      have hi1 : g.i + 1 = nP a.a := by lia
      xcut (.len ⟨g.i + 1, σ1, x1, φ1, rt1⟩)
      · refine ⟨regs_mv T FR hregs rfl hbx1 hbp1 ?_ (Nat.le_of_eq hi1) rfl rfl ?_ hkept hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1
          hroom1, hi1, hd1⟩
        · show (s.regs.r12.toBitVec - 1#64).toNat = nP a.a - (g.i + 1)
          rw [hr1]; lia
        · first | rfl | exact hdf
      · delta FrameM
        dsimp only
        rw [← junk_join hrt hrt1]
        xsep hm
      all_goals lia

/-! ## The theorems -/

end ConLecheX86.F2.Prove.F11.StreamRecsCheck
