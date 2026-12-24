import ConLecheX86.Prove.F11.G4.P2Lemmas
import ConLecheX86.F2.Prove.F11.G4.PiecesCode
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.Prove.Store.Acc
import ConLecheX86.M3a.RedBase
import X86WP.Heap.Store
import X86WP.Mech.Contract
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F11.G4.P2Lemmas
import ConLecheX86.Prove.F11.G4T.MajorOfModel
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P2.IhParts
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P2

open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11.G4.P2
open ConLecheX86.F2.Prove.F11.G4.PiecesCode (code)
open ConLecheX86.F2.Prove.F5.Spine (spineLenC2 spineFillC2 SpArgs FillArgs)

theorem GRO_fact [XHost] (a : BitVec 64) (g : ClassGen) (q : GGhost) :
    GRO a g q = ⌜GOK g q.gw ∧ RdOK a 64⌝ ∗ GRO a g q := by
  ext h
  rw [pure_sepConj]
  constructor
  · intro hh
    refine ⟨?_, hh⟩
    have hh' := hh
    simp only [GRO, GROw, pure_sepConj] at hh'
    obtain ⟨⟨h1, h2, -⟩, -⟩ := hh'
    exact ⟨h1, h2⟩
  · exact fun hh => hh.2

theorem region24 (I : BitVec 64) :
    memRegion I 24 = memRegion I 8 ∗ (memRegion (I + 8#64) 8 ∗ memRegion (I + 16#64) 8) := by
  rw [show (24 : Nat) = 8 + 16 from rfl, memRegion_split I 8 16 (by decide),
    memRegion_split (I + BitVec.ofNat 64 8) 8 8 (by decide)]
  have e : I + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = I + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e]

theorem words64_3 (I a b c : BitVec 64) :
    (I ↦₆₄* [a, b, c]) = (I ↦₆₄ a) ∗ (((I + 8#64) ↦₆₄ b) ∗ ((I + 16#64) ↦₆₄ c)) := by
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
  rw [show I + 8#64 + 8#64 = I + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

theorem frame7s {lo r : BitVec 64} (h : lo.toNat + 56 ≤ (r + 56#64).toNat) :
    memRegion lo ((r + 56#64).toNat - lo.toNat) = memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗
      (memRegion (r + 16#64) 8 ∗ (memRegion (r + 24#64) 8 ∗ (memRegion (r + 32#64) 8 ∗ (memRegion (r + 40#64) 8 ∗
        (memRegion (r + 48#64) 8 ∗ memRegion lo (r.toNat - lo.toNat))))))) := by
  rw [frame7 h]
  have e1 : r + 56#64 - 56#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 56#64 - 48#64 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 56#64 - 40#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r + 56#64 - 32#64 = r + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r + 56#64 - 24#64 = r + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r + 56#64 - 16#64 = r + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r + 56#64 - 8#64 = r + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, e6, e7]

theorem sat_replace {m : DataMem} {P X Y F : SepProp} (h : X ⊢ Y) (hm : m ⊨ P) (hP : P ⊢ X ∗ F) : m ⊨ Y ∗ F :=
  SepProp.Satisfies.mono (SepProp.entails_trans hP (sepConj_mono_left h)) hm

theorem memRegion_words32_eq (n : Nat) (a : BitVec 64) (h : 4 * n ≤ 2 ^ 64) :
    memRegion a (4 * n) = ∃∗ old : List (BitVec 32), ⌜old.length = n⌝ ∗ X86WP.Heap.pointsToWords32 a old := by
  ext hp
  constructor
  · exact fun hh => memRegion_words32 n a h hp hh
  · intro hh
    have he : (∃∗ old : List (BitVec 32), ⌜old.length = n⌝ ∗ X86WP.Heap.pointsToWords32 a old) ⊢
        memRegion a (4 * n) :=
      sepExists_elim fun old => Entails.pure_left fun hl => by
        have := words32_memRegion old a (by rw [hl]; exact h)
        rwa [hl] at this
    exact he hp hh

/-- The MS read-only refolded around its TMAJ `t` (opened for the read of `TMAJ_NPC`). -/
theorem msRO_fold [XHost] (A : BitVec 64) (ms : List TargetMajor) (t : Nat) (ht : t < ms.length)
    (tm : List (BitVec 64)) (hT : TmOK ms[t] tm ∧ RdOK (A + BitVec.ofNat 64 (64 * t)) 64) :
    msRO A (ms.take t) ∗ (((A + BitVec.ofNat 64 (64 * t)) ↦₆₄ᵣ* tm) ∗ HsRO (tmDs tm) ms[t].ds ∗
      HsRO (tmPfvs tm) ms[t].pfvs ∗ CsRO (tmCtors tm) ms[t].ctors ∗ NfsTblRO (tmNfs tm) ms[t].nfs) ∗
      msRO (A + BitVec.ofNat 64 (64 * t) + 64#64) (ms.drop (t + 1)) ⊢ msRO A ms := by
  rw [msRO_at A ms t ht]
  refine sepConj_mono_right (sepConj_mono_left ?_)
  refine SepProp.entails_trans ?_ (sepExists_intro (P := fun tm => TmajROw _ _ tm) tm)
  simp only [TmajROw, pure_sepConj_of_true hT]
  exact entails_refl _

section SpineF2

variable (T : TierI)

open ConLecheX86.Prove.F5.Spine (appFnS_app appFnS_other appArgsAccS_app appArgsAccS_other)

theorem sp_tagOf_app {σ : RState} {h f a : Handle} (hv : σ.store.viewE? h = some (.app f a)) :
    @ConLecheX86.Model.Ind.tagOf RState T.I h σ = .ok (.app, σ) := by
  simp only [ConLecheX86.Model.Ind.tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    Pure.pure, StateT.pure, Except.pure, Except.bind]

theorem sp_tagOf_other {σ : RState} {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v)
    (hna : ∀ f a, v ≠ .app f a) : ∃ tg, @ConLecheX86.Model.Ind.tagOf RState T.I h σ = .ok (tg, σ) ∧ tg ≠ .app := by
  cases v with
  | app f a => exact absurd rfl (hna f a)
  | bvar => exact ⟨.bvar, by simp only [ConLecheX86.Model.Ind.tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | fvar => exact ⟨.fvar, by simp only [ConLecheX86.Model.Ind.tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | sort => exact ⟨.sort, by simp only [ConLecheX86.Model.Ind.tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | const => exact ⟨.const, by simp only [ConLecheX86.Model.Ind.tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | lam => exact ⟨.lam, by simp only [ConLecheX86.Model.Ind.tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | forallE => exact ⟨.forallE, by simp only [ConLecheX86.Model.Ind.tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | letE => exact ⟨.letE, by simp only [ConLecheX86.Model.Ind.tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | natLit => exact ⟨.lit, by simp only [ConLecheX86.Model.Ind.tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | strLit => exact ⟨.lit, by simp only [ConLecheX86.Model.Ind.tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | proj => exact ⟨.proj, by simp only [ConLecheX86.Model.Ind.tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind], by decide⟩

theorem sp_viewApp_app {σ : RState} {h f a : Handle} (hv : σ.store.viewE? h = some (.app f a)) :
    @ConLecheX86.Model.Ind.viewApp RState T.I h σ = .ok (some (f, a), σ) := by
  simp only [ConLecheX86.Model.Ind.viewApp, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    Pure.pure, StateT.pure, Except.pure, Except.bind]

theorem sp_getAppFn_hit {σ : RState} (hwf : σ.store.WF) : ∀ (fuel : Nat) {h r : Handle}, h < 2 * fuel →
    Red.appFnS σ.store h = some r → @getAppFn RState T.I fuel h σ = .ok (r, σ)
  | 0, _, _, hh, _ => absurd hh (Nat.not_lt_zero _)
  | fuel + 1, h, r, hh, hr => by
    cases hv : σ.store.viewE? h with
    | none => rw [Red.appFnS, hv] at hr; cases hr
    | some v =>
      by_cases hap : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hap
        by_cases hf : f < h
        · rw [appFnS_app hv hf] at hr
          have ih := sp_getAppFn_hit hwf fuel (h := f)
            (by have := ConLecheX86.Prove.F11.G4T.IbTargetMajorOf.app_fn_gap hwf hv; simp only [Handle] at *; lia) hr
          rw [show fuel + 1 = fuel.succ from rfl, @getAppFn.eq_2 RState T.I]
          refine (RM.bind_ok (sp_tagOf_app T hv)).trans ?_
          simp only [beq_self_eq_true, ↓reduceIte]
          refine (RM.bind_ok (sp_viewApp_app T hv)).trans ?_
          exact ih
        · rw [Red.appFnS, hv] at hr; simp [hf] at hr
      · have hna : ∀ f a, v ≠ .app f a := fun f a e => hap ⟨f, a, e⟩
        rw [appFnS_other hv hna] at hr; cases hr
        obtain ⟨tg, ht, hne⟩ := sp_tagOf_other T hv hna
        rw [show fuel + 1 = fuel.succ from rfl, @getAppFn.eq_2 RState T.I]
        refine (RM.bind_ok ht).trans ?_
        simp only [beq_iff_eq, hne, ↓reduceIte]
        rfl

theorem sp_getAppArgs_hit {σ : RState} (hwf : σ.store.WF) : ∀ (fuel : Nat) {h : Handle} {acc r : List Handle},
    h < 2 * fuel →
    Red.appArgsAccS σ.store h acc = some r →
    ∃ as, @getAppArgs RState T.I fuel h σ = .ok (as, σ) ∧ r = as ++ acc
  | 0, _, _, _, hh, _ => absurd hh (Nat.not_lt_zero _)
  | fuel + 1, h, acc, r, hh, hr => by
    cases hv : σ.store.viewE? h with
    | none => rw [Red.appArgsAccS, hv] at hr; cases hr
    | some v =>
      by_cases hap : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hap
        by_cases hf : f < h
        · rw [appArgsAccS_app hv hf] at hr
          obtain ⟨as, ih, hras⟩ := sp_getAppArgs_hit hwf fuel (h := f)
            (by have := ConLecheX86.Prove.F11.G4T.IbTargetMajorOf.app_fn_gap hwf hv; simp only [Handle] at *; lia) hr
          refine ⟨as ++ [a], ?_, by rw [hras, List.append_assoc]; rfl⟩
          rw [show fuel + 1 = fuel.succ from rfl, @getAppArgs.eq_2 RState T.I]
          refine (RM.bind_ok (sp_tagOf_app T hv)).trans ?_
          simp only [beq_self_eq_true, ↓reduceIte]
          refine (RM.bind_ok (sp_viewApp_app T hv)).trans ?_
          exact (RM.bind_ok ih).trans rfl
        · rw [Red.appArgsAccS, hv] at hr; simp [hf] at hr
      · have hna : ∀ f a, v ≠ .app f a := fun f a e => hap ⟨f, a, e⟩
        rw [appArgsAccS_other hv hna] at hr; cases hr
        obtain ⟨tg, ht, hne⟩ := sp_tagOf_other T hv hna
        refine ⟨[], ?_, rfl⟩
        rw [show fuel + 1 = fuel.succ from rfl, @getAppArgs.eq_2 RState T.I]
        refine (RM.bind_ok ht).trans ?_
        simp only [beq_iff_eq, hne, ↓reduceIte]
        rfl

theorem sp_spine_model {σ : RState} (hwf : σ.store.WF) {e : Handle} (he : e < 2 ^ 32) {k hd : Nat}
    {args : List Handle} (hk : Red.numArgsS σ.store e 0 = some k) (hh : Red.appFnS σ.store e = some hd)
    (hA : Red.appArgsAccS σ.store e [] = some args) :
    @getAppArgs RState T.I coreWalkFuel e σ = .ok (args, σ) ∧
      @getAppFn RState T.I coreWalkFuel e σ = .ok (hd, σ) ∧ args.length = k := by
  have hf : e < 2 * coreWalkFuel := by simp only [Handle] at he ⊢; unfold coreWalkFuel; lia
  obtain ⟨as, h1, h2⟩ := sp_getAppArgs_hit T hwf coreWalkFuel hf hA
  rw [List.append_nil] at h2
  subst h2
  have := ConLecheX86.Prove.F11.G4T.IbTargetMajorOf.numArgsS_len (st := σ.store) (e + 1) (Nat.lt_succ_self e) hk hA
  simp only [List.length_nil, Nat.add_zero, Nat.zero_add] at this
  exact ⟨h1, sp_getAppFn_hit T hwf coreWalkFuel hf hh, this.symm⟩

end SpineF2

variable [XHost] (T : TierI)

structure GM where
  σ : RState
  x : KImg T.V
  φ : Nat
  rt1 : BitVec 64
  xsA : BitVec 64
  fvs : List Handle
  leaf : Handle
  args : List Handle

inductive Cut (T : TierI) | entry | min (g : GM T)

/-- The room's top after the arguments' buffer. -/
abbrev top2 (g : GM T) : BitVec 64 := g.rt1 + BitVec.ofNat 64 (round8 (4 * g.args.length))

def MinRegs (nd : Nat) (a : IArgs T IhA) (t s : MachineData) (g : GM T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧
    s.regs.rbx.toBitVec = a.a.G ∧ s.regs.r13.toBitVec = g.xsA ∧
    s.regs.rcx.toBitVec.toNat = min (nPcAt a.a.g a.a.t) g.args.length ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (ihPartsIC T nd).args a s0 ∧ (ihPartsIC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    @openPisAtFvarsFF2 RState T.I a.a.tele a.a.w a.a.d a.σ = .ok (some (g.fvs, g.leaf), g.σ) ∧
    @getAppArgs RState T.I coreWalkFuel g.leaf g.σ = .ok (g.args, g.σ) ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat ≤ g.xsA.toNat ∧ g.xsA.toNat + 4 * g.fvs.length ≤ g.rt1.toNat ∧ g.fvs.length = a.a.tele ∧
    g.rt1.toNat + round8 (4 * g.args.length) ≤ a.rl.toNat ∧ IbRoomOK a.rb (top2 T g) a.rl ∧
    (top2 T g).toNat = g.rt1.toNat + round8 (4 * g.args.length) ∧
    (∀ f ∈ g.fvs, LiveE g.σ.store f) ∧ (∀ x ∈ g.args, LiveE g.σ.store x) ∧ g.args.length < 2 ^ 32

def minMem (a : IArgs T IhA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : GM T) : SepProp :=
  ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ g.rt1) ∗ (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 g.args.length) ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb (top2 T g) a.rl ∗
    GRO a.a.G a.a.g a.a.q ∗
    (memRegion a.rt (g.xsA.toNat - a.rt.toNat) ∗ IbList g.xsA (g.fvs.map (BitVec.ofNat 32)) ∗
      memRegion (g.xsA + BitVec.ofNat 64 (4 * g.fvs.length)) (g.rt1.toNat - (g.xsA.toNat + 4 * g.fvs.length))) ∗
    X86WP.Heap.pointsToWords32 g.rt1 (g.args.map (BitVec.ofNat 32)) ∗
    memRegion (g.rt1 + BitVec.ofNat 64 (4 * g.args.length)) (round8 (4 * g.args.length) - 4 * g.args.length) ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

def cuts (nd : Nat) (a : IArgs T IhA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab | .entry => "ib_gen_ih_parts" | .min _ => "ib_gen_ih_parts__min"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ihPartsIC T nd).args a s ∧ (ihPartsIC T nd).acc a s
    | .min g => fun s => MinRegs T nd a t s g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((ihPartsIC T nd).pre a t.noMem ∗ R))
    | .min g => fun s => SepProp.Satisfies (minMem T a R ra t s g)
  meas
    | .entry => fun _ => 1
    | .min _ => fun _ => 0

theorem r_min {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T IhA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GM T) :
    (cuts T nd a R ra t).Region ((ihPartsIC T nd).Outcome 0 a R ra t) (.min g) := by
  xenter hk
  obtain ⟨htsp, hrbx, hr13, hrcx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hop, hga, hrep,
    hgeo, hka, hext, hφ, hext_pk, hx1, hx2, hfl, hr1, hroom2, htop2, hlf, hla, hk32⟩ := hpre
  obtain ⟨-, -, -, -, hφt, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (nd + 64) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hts : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by lia)
  rw [hts] at hsr hsw
  have hr0 := s.regs.rsp.toBitVec.isLt
  have hlo' : s.regs.rsp.toBitVec - BitVec.ofNat 64 (s.regs.rsp.toBitVec.toNat - a.lo.toNat) = a.lo := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hr8 : 4 * g.args.length ≤ round8 (4 * g.args.length) ∧ round8 (4 * g.args.length) < 4 * g.args.length + 8 := by
    unfold round8; lia
  xrun hk
  xcallRe hal0 with (⟨a.rb, top2 T g, a.rl⟩ : AllocArgs)
  case room => exact s.regs.rsp.toBitVec.toNat - a.lo.toNat
  case hroom => lia
  case hD => lia
  case hmem =>
    simp only [Reg64s.get64, ibAllocC, callEntry_r14']
    rw [hlo', h14, hS]
    simp only [minMem]
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => exact hdf
  case hargs => exact hroom2
  case hacc =>
    show IbRoomAcc _ _ _
    rw [callEntry_r14', h14, hS]
    exact hra.mono (by show a.rt.toNat ≤ (top2 T g).toNat; lia) hroom2.le2
  case hstk =>
    have := (harea.below (n := 64) (by lia)).guard (slack := 0) (by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
    simp only [Reg64s.get64]
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · exact end_any' hm' (by xent)
  case hret =>
    intro s' hres
    obtain ⟨hrax, -⟩ := hres
    have hrax' : s'.regs.rax.toBitVec = top2 T g := hrax
    refine wpS_sat_pure (by
      conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun hal1 => ?_)
    simp only [Reg64s.get64, F7.callEntry_r14, callEntry_rdi, callEntry_r14', callEntry_rdi'] at hal1 ⊢
    rw [hlo', h14, hS]
    have h24 : round8 (24#64 : BitVec 64).toNat = 24 := rfl
    rw [h24, region24]
    obtain ⟨hal24, hraxA⟩ := hal1
    change s'.regs.rax.toBitVec = top2 T g at hraxA
    have h24' : (24#64 : BitVec 64).toNat = 24 := rfl
    rw [h24'] at hal24
    have hwI : WrOK s'.regs.rax.toBitVec 24 := hra.2.2.2.within (by
      rw [hraxA, BitVec.toNat_sub]; have := (top2 T g).isLt; have := a.rt.isLt; lia)
    rw [← hraxA]
    xrun hk
    xend
    have hwf := hrep.1.wf
    have hfv : ∀ f ∈ g.fvs, f < 2 ^ 32 := fun f hf => (hlf f hf).lt32 hwf
    have har : ∀ x ∈ g.args, x < 2 ^ 32 := fun x hx => (hla x hx).lt32 hwf
    have hmk : min (nPcAt a.a.g a.a.t) g.args.length ≤ g.args.length := Nat.min_le_right _ _
    have hrl := a.rl.isLt
    have hw1 : (g.rt1 + s.regs.rcx.toBitVec * 4#64).toNat =
        g.rt1.toNat + 4 * min (nPcAt a.a.g a.a.t) g.args.length := by
      rw [BitVec.toNat_add, BitVec.toNat_mul, hrcx, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (a := min (nPcAt a.a.g a.a.t) g.args.length * 4) (by lia)]
      rw [Nat.mod_eq_of_lt (by lia)]; lia
    have hw2 : (BitVec.ofNat 64 g.args.length - s.regs.rcx.toBitVec).toNat =
        g.args.length - min (nPcAt a.a.g a.a.t) g.args.length := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hrcx, Nat.mod_eq_of_lt (a := g.args.length) (by lia)]; lia
    have hout := ih_out (rt := a.rt) (rt1 := g.rt1) (xsA := g.xsA) (I := s'.regs.rax.toBitVec)
      (w1 := g.rt1 + s.regs.rcx.toBitVec * 4#64) (w2 := BitVec.ofNat 64 g.args.length - s.regs.rcx.toBitVec)
      (fvs := g.fvs) (args := g.args) (k := g.args.length) (m := min (nPcAt a.a.g a.a.t) g.args.length)
      (L := a.rl.toNat - a.rt.toNat) hx1 hx2 (by rw [hraxA]; exact htop2) (by rw [hraxA]; lia) rfl hmk hw1 hw2
      hfv har hra.2.2.2 (by rw [hraxA]; lia)
    rw [← drop_min, words64_3] at hout
    have hout2 := Entails.pure_right hfl hout
    rw [hr13] at hm
    have hm2 := sat_replace hout2 hm (by xent)
    have hroomF := roomOK_alloc hroom2 (n := 24) (by lia) (by decide)
    refine ConLecheX86.F2.Prove.F11.ibC.out_ret T (some (g.fvs, g.args.drop (nPcAt a.a.g a.a.t))) g.σ g.x g.φ (s'.regs.rax.toBitVec + 24#64)
      ?_ rfl ⟨rfl, rfl, rfl, rfl, rfl, h15⟩ hkept ⟨ihParts_some T hop hga,
        ⟨hlf, fun h hh => hla h (List.mem_of_mem_drop hh)⟩, hrep, hgeo, hka, hext, hφ, hext_pk, ?_, ?_⟩ ?_
    · show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · rw [BitVec.toNat_add, hraxA]; simp only [BitVec.toNat_ofNat]; lia
    · rw [hraxA]; exact hroomF.1
    · rw [htsp, frame7s (lo := a.lo) (r := s.regs.rsp.toBitVec) (by rw [← htsp]; lia)]
      simp only [ihSig]
      xsep hm2

set_option maxHeartbeats 2000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hop : (openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hsl : spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsf : spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (a : IArgs T IhA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T nd a R ra t).Region ((ihPartsIC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, h8, hw⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (nd + 64) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h56 : a.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) h56
  refine wpS_sat_pure (by
    conv =>
      lhs
      simp only [ihPartsIC, ihSig]
      delta ibC MachineData.noMem
      dsimp only
      rw [GRO_fact]
      simp only [sepConj_assoc, sepConj_pure_left_comm]
    exact entails_refl _) (fun hG => ?_)
  obtain ⟨hGOK, hGrd⟩ := hG
  rw [← hsp, frame7 h56]
  xrun hk
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  have hr0 := s.regs.rsp.toBitVec.isLt
  have hr56 : (s.regs.rsp.toBitVec - 56#64).toNat = s.regs.rsp.toBitVec.toNat - 56 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 56#64 - 8#64) := by
    have := harea.below (n := 64) (by lia)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 56#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  xcallI hop with (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt, a.rl, ⟨a.a.tele, a.a.w, a.a.d⟩⟩ :
      IArgs T OpA) (frame := F1)
  case hmem =>
    delta IAt
    dsimp only
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨hdx, hcx, h8, hw⟩
  case hrep => exact hrep
  case htop => exact hφ
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat; lia
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra
  case hxacc => trivial
  case harea => exact harea'
  case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; lia
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14'
    · rw [F7.callEntry_r15]; exact h15'
    · exact end_any' hm' (by xent)
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
    change @openPisAtFvarsFF2 RState T.I a.a.tele a.a.w a.a.d a.σ = .ok (v, σ1) at hM1
    change resOpen v σ1 _ at hres1
    change KRep T.V a.fe x1 σ1 at hrep1
    rcases v with _ | ⟨fvs, leaf⟩
    ·
      have hrax : s1.regs.rax.toBitVec.toNat = 0 := hres1
      delta IAt
      dsimp only
      xstep 6
      rotate_right 1
      all_goals try (show X86WP.ExitS _ _ _ _; xrun hk)
      · rename_i hnz
        exfalso
        have h0 : s1.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hrax)
        rw [h0] at hnz
        simp at hnz
      · xend
        refine ConLecheX86.F2.Prove.F11.ibC.out_ret T none σ1 x1 φ1 rt1 ?_ rfl ⟨hbx, hbp, h12, h13, h14', h15'⟩ hkept
          ⟨ihParts_none T hM1, rfl, hrep1, hgeo1, hka1, hext1, hφ1, hext1_pk, hrt1, hroom1⟩ ?_
        · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
          rw [hsp]
        · rw [← hsp, frame7 h56]
          simp only [ihSig]
          xsep hm
    · obtain ⟨hraxl, hlive, hfvs⟩ := hres1
      have hwf1 := hrep1.1.wf
      have hl32 : leaf < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hlive
      have hpos : 1 ≤ leaf := ConLecheX86.Prove.F11.G4.P2.LiveE.pos hwf1 hlive
      delta IAt
      dsimp only
      refine wpS_sat_pure (by
        conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
        exact entails_refl _) (fun hfl => ?_)
      refine wpS_sat_pure (by
        conv => lhs; simp only [RoomWith, sepConj_assoc, sepConj_pure_left_comm]
        exact entails_refl _) (fun hxin => ?_)
      change s1.regs.rax.toBitVec.toNat = leaf at hraxl
      have hD : (s.regs.rsp.toBitVec - 56#64).toNat - a.lo.toNat < 2 ^ 64 := by lia
      have hlo' : s.regs.rsp.toBitVec - 56#64 -
          BitVec.ofNat 64 ((s.regs.rsp.toBitVec - 56#64).toNat - a.lo.toNat) = a.lo := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hr56]; lia
      have hdi1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = leaf := by
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hraxl, Nat.mod_eq_of_lt hl32,
          Nat.mod_eq_of_lt (Nat.lt_trans hl32 (by decide))]
      xstep 6
      rotate_right 1
      all_goals try (show X86WP.ExitS _ _ _ _; xrun hk)
      rotate_left
      · have hz : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by assumption
        exfalso
        have h0 := congrArg BitVec.toNat hz
        rw [BitVec.toNat_setWidth, hraxl, Nat.mod_eq_of_lt hl32] at h0
        simp only [BitVec.toNat_ofNat] at h0
        simp only [Handle] at *
        lia
      xcallRe hsl with (⟨σ1.store, x1.img, leaf⟩ : SpArgs)
      case room => exact (s.regs.rsp.toBitVec - 56#64).toNat - a.lo.toNat
      case hroom => lia
      case hD => exact hD
      case hmem =>
        simp only [Reg64s.get64, spineLenC2, callEntry_r15']
        rw [hlo', h15]
        simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
        xent
      case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; lia
      case hdf => rfl
      case hargs => exact ⟨hrep1.1, hlive, hdi1⟩
      case hacc =>
        show RdOK s.regs.r15.toBitVec (4 * x1.img.us.length)
        rw [h15]; exact hka1.1.2.1
      case hstk =>
        simp only [Reg64s.get64]
        exact StackArea.guard (slack := 0) harea' (by have := harea'.1; lia)
      case hend => intro _ _ _ h; exact h.elim
      case hret =>
        intro s2 hres2
        obtain ⟨kk, hd, hnum, happ, hraxk, -, -⟩ := hres2
        change s2.regs.rax.toBitVec.toNat = kk at hraxk
        have hkle : kk ≤ leaf := by
          have := numArgsS_le (leaf + 1) (Nat.lt_succ_self _) hnum; simpa using this
        simp only [Reg64s.get64, spineLenC2, callEntry_r15']
        rw [hlo', h15]
        xstep 3
        xcallRe hal0 with (⟨a.rb, rt1, a.rl⟩ : AllocArgs)
        case room => exact (s.regs.rsp.toBitVec - 56#64).toNat - a.lo.toNat
        case hroom => lia
        case hD => exact hD
        case hmem =>
          simp only [Reg64s.get64, ibAllocC, callEntry_r14']
          rw [hlo', h14]
          xent
        case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; lia
        case hdf => rfl
        case hargs => exact hroom1
        case hacc =>
          show IbRoomAcc s.regs.r14.toBitVec rt1 a.rl
          rw [h14]; exact hra.mono hrt1 hroom1.le2
        case hstk =>
          simp only [Reg64s.get64]
          exact StackArea.guard (slack := 0) harea' (by have := harea'.1; lia)
        case hend =>
          intro ra' a' s' hg hm'
          refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
          · rw [F7.callEntry_r14]; exact h14'
          · rw [F7.callEntry_r15]; exact h15'
          · exact end_any' hm' (by xent)
        case hret =>
          intro s3 hres3
          obtain ⟨hrax3, -⟩ := hres3
          change s3.regs.rax.toBitVec = rt1 at hrax3
          refine wpS_sat_pure (by
            conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
            exact entails_refl _) (fun hal1 => ?_)
          simp only [Reg64s.get64, F7.callEntry_r14, callEntry_rdi, callEntry_r14', callEntry_rdi'] at hal1 ⊢
          rw [hlo', h14]
          have hk32 : kk < 2 ^ 32 := by simp only [Handle] at *; lia
          have h4k : (s2.regs.rax.toBitVec * 4#64).toNat = 4 * kk := by
            rw [BitVec.toNat_mul, hraxk, BitVec.toNat_ofNat]; lia
          rw [h4k] at hal1 ⊢
          have hr8 : 4 * kk ≤ round8 (4 * kk) ∧ round8 (4 * kk) < 4 * kk + 8 := by unfold round8; lia
          have hrl := a.rl.isLt
          have hsplit : memRegion rt1 (round8 (4 * kk)) = memRegion rt1 (4 * kk) ∗
              memRegion (rt1 + BitVec.ofNat 64 (4 * kk)) (round8 (4 * kk) - 4 * kk) := by
            rw [← memRegion_split rt1 (4 * kk) _ (by lia)]; congr 1; lia
          rw [hsplit, memRegion_words32_eq kk rt1 (by lia)]
          refine wpS_sat_ex (by
            conv => lhs; simp only [sepExists_sepConj, sepConj_sepExists]
            exact entails_refl _) (fun old => ?_)
          refine wpS_sat_pure (by
            conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
            exact entails_refl _) (fun hold => ?_)
          xstep 5
          have hwr1 : WrOK rt1 (4 * kk) :=
            (hra.mono hrt1 hroom1.le2).2.2.2.within (by rw [BitVec.sub_self]; simp; lia)
          xcallRe hsf with (⟨⟨σ1.store, x1.img, leaf⟩, rt1, kk, old⟩ : FillArgs)
          case room => exact (s.regs.rsp.toBitVec - 56#64).toNat - a.lo.toNat
          case hroom => lia
          case hD => exact hD
          case hmem =>
            simp only [Reg64s.get64, spineFillC2, callEntry_r15']
            rw [hlo', h15]
            xent
          case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; lia
          case hdf => rfl
          case hargs =>
            refine ⟨hrep1.1, hlive, hdi1, hrax3, hraxk, hnum, hold, ?_⟩
            show rt1.toNat + 4 * kk ≤ 2 ^ 64
            have := a.rl.isLt; have := hal1.1; have := hroom1.le2; lia
          case hacc =>
            refine ⟨?_, hwr1⟩
            show RdOK s.regs.r15.toBitVec (4 * x1.img.us.length)
            rw [h15]; exact hka1.1.2.1
          case hstk =>
            simp only [Reg64s.get64]
            exact StackArea.guard (slack := 0) harea' (by have := harea'.1; lia)
          case hend => intro _ _ _ h; exact h.elim
          case hret =>
            intro s4 hres4
            simp only [Reg64s.get64, spineFillC2, callEntry_r15']
            rw [hlo', h15]
            refine wpS_sat_ex (by
              conv => lhs; simp only [sepExists_sepConj, sepConj_sepExists]
              exact entails_refl _) (fun args => ?_)
            refine wpS_sat_pure (by
              conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
              exact entails_refl _) (fun hA => ?_)
            obtain ⟨hga, -, hlen⟩ := sp_spine_model T hwf1 hl32 hnum happ hA
            subst hlen
            have hk64 : s2.regs.rax.toBitVec = BitVec.ofNat 64 args.length := by
              apply BitVec.eq_of_toNat_eq; rw [hraxk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
            have hr8a : round8 (4 * args.length) ≤ a.rl.toNat - rt1.toNat := by
              have h1 : rt1.toNat % 8 = 0 := hroom1.al_top
              have h2 : a.rl.toNat % 8 = 0 := hroom1.al_lim
              have h3 : 4 * args.length ≤ a.rl.toNat - rt1.toNat := hal1.1
              unfold round8; lia
            obtain ⟨hroomT, htopT⟩ := roomOK_alloc hroom1 hr8a (by unfold round8; lia)
            have hrl1 : rt1.toNat + round8 (4 * args.length) ≤ a.rl.toNat := by
              have : rt1.toNat ≤ a.rl.toNat := hroom1.le2
              lia
            have hfl2 : ∀ f ∈ fvs, LiveE σ1.store f := fun f hf => by
              obtain ⟨i, ty, hv, -⟩ := hfvs f hf
              show (σ1.store.viewE? f).isSome = true
              rw [hv]; rfl
            have e56 : s.regs.rsp.toBitVec - 56#64 + 56#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
            have e48 : s.regs.rsp.toBitVec - 56#64 + 48#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
            have e40 : s.regs.rsp.toBitVec - 56#64 + 40#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
            have e32 : s.regs.rsp.toBitVec - 56#64 + 32#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
            have e24 : s.regs.rsp.toBitVec - 56#64 + 24#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
            have e16 : s.regs.rsp.toBitVec - 56#64 + 16#64 = s.regs.rsp.toBitVec - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
            have e8 : s.regs.rsp.toBitVec - 56#64 + 8#64 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
            have htsp' : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 56#64 + 56#64 := by rw [← hsp, e56]
            have h14t : t.regs.r14.toBitVec = a.S := by rw [← h14']; exact h14
            have h15t : t.regs.r15.toBitVec = a.B := by rw [← h15']; exact h15
            have hal' : t.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [← hsp]; exact hal
            have hal_live : ∀ x ∈ args, (σ1.store.viewE? x).isSome = true :=
              appArgsAccS_live hwf1 (leaf + 1) (Nat.lt_succ_self _) (by simp) hA
            refine wpS_sat_pure (by
              conv => lhs; simp only [GRO, GROw, sepConj_assoc, sepConj_pure_left_comm]
              exact entails_refl _) (fun hGf => ?_)
            have hGrd' : RdOK s.regs.rdi.toBitVec 64 := hdi ▸ hGrd
            have hgl : a.a.q.gw.length = 8 := hGf.1.len
            rw [← hdi]
            have hnc : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64 >>> 32))).toNat =
                a.a.g.cls.length := by
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
              exact hGf.1.ncls
            xstep 6
            rotate_right 1
            all_goals try (show X86WP.ExitS _ _ _ _; xrun hk)
            · have hult : s.regs.rsi.toBitVec.ult
                  (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64 >>> 32))) = true := by
                assumption
              have htc : a.a.t < a.a.g.cls.length := by
                simp only [BitVec.ult, decide_eq_true_eq] at hult; lia
              rw [msRO_at (gMS a.a.q.gw) a.a.g.cls a.a.t htc]
              refine wpS_sat_ex (by
                conv => lhs; simp only [TmajRO, sepExists_sepConj, sepConj_sepExists]
                exact entails_refl _) (fun tm => ?_)
              refine wpS_sat_pure (by
                conv => lhs; simp only [TmajROw, sepConj_assoc, sepConj_pure_left_comm]
                exact entails_refl _) (fun hTm => ?_)
              have haddr : gMS a.a.q.gw + BitVec.ofNat 64 (64 * a.a.t) =
                  a.a.q.gw.getD 2 0#64 + s.regs.rsi.toBitVec * 64#64 := by
                rw [← hsi]; simp only [gMS]; congr 1; apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_ofNat, BitVec.toNat_mul]; lia
              rw [haddr] at hTm ⊢
              have html : tm.length = 8 := hTm.1.len
              have hTrd := hTm.2
              have hnpc : (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 1 0#64 >>> 0))).toNat =
                  nPcAt a.a.g a.a.t := by
                rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth,
                  Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
                have := hTm.1.npc; simp only [TmNPc, lo32] at this
                simp only [nPcAt, List.getElem?_eq_getElem htc]; exact this
              have E8 := fun (_ : Unit) => (⟨⟨hsp, hdf, hal, h14, h15, hdi, hsi, hdx, hcx⟩, ⟨h8, hφ, hlim, hneed,
                  hneed', h56, hbx, hbp, h12⟩, ⟨h13, h14', h15', hr0, hr56, hφ1, hrt1, hM1, hl32⟩, ⟨hpos, hraxl, hD,
                  hlo', hdi1, happ, hrax3, hrl, hA⟩, ⟨hga, e56, e48, e40, e32, e24, e16, e8, htsp'⟩, ⟨h14t, h15t,
                  hal', hult, haddr, hnpc⟩⟩ :
                  (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
                  _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _
                  ∧ _ ∧ _ ∧ _))
              clear hsp hdf hal h14 h15 hdi hsi hdx hcx h8 hφ hlim hneed hneed' h56 hbx hbp h12 h13 h14' h15' hr0 hr56
                hφ1 hrt1 hM1 hl32 hpos hraxl hD hlo' hdi1 happ hrax3 hrl hA hga e56 e48 e40 e32 e24 e16 e8 htsp' h14t
                h15t hal' hult haddr hnpc
              xrun hk
              all_goals refine match E8 () with
                | ⟨⟨hsp, hdf, hal, h14, h15, hdi, hsi, hdx, hcx⟩, ⟨h8, hφ, hlim, hneed, hneed', h56, hbx, hbp, h12⟩,
                  ⟨h13, h14', h15', hr0, hr56, hφ1, hrt1, hM1, hl32⟩, ⟨hpos, hraxl, hD, hlo', hdi1, happ, hrax3, hrl,
                  hA⟩, ⟨hga, e56, e48, e40, e32, e24, e16, e8, htsp'⟩, ⟨h14t, h15t, hal', hult, haddr, hnpc⟩⟩ => ?_
              · have hb : s2.regs.rax.toBitVec.ult
                    (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 1 0#64 >>> 0))) = false := by assumption
                simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hb
                xcut (.min ⟨σ1, x1, φ1, rt1, s1.regs.rdx.toBitVec, fvs, leaf, args⟩)
                case pre =>
                  refine ⟨htsp', hdi, rfl, ?_, h14', h15', rfl, hkept, h14t, h15t, ⟨s, hsp, hargs, hacc⟩, hal',
                    hM1, hga, hrep1, hgeo1, hka1, hext1, hφ1, hext1_pk, hxin.1, hxin.2, hfl, hrl1, hroomT, htopT, hfl2,
                    hal_live, hk32⟩
                  show (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 1 0#64 >>> 0))).toNat = _
                  rw [hnpc]; simp only at hb ⊢; lia
                case mem =>
                  rw [hrax3, hk64, hdi, ← haddr] at hm
                  have hm2 := sat_replace (msRO_fold (gMS a.a.q.gw) a.a.g.cls a.a.t htc tm
                    ⟨hTm.1, haddr ▸ hTm.2⟩) hm (by xent)
                  simp only [minMem, top2, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, GRO, GROw]
                  rw [pure_sepConj_of_true hGf]
                  simp only [e56, e48, e40, e32, e24, e16, e8, ← hbx, ← hbp, ← h12, ← h13]
                  xsep hm2
              · have hb : s2.regs.rax.toBitVec.ult
                    (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 1 0#64 >>> 0))) = true := by assumption
                simp only [BitVec.ult, decide_eq_true_eq] at hb
                xcut (.min ⟨σ1, x1, φ1, rt1, s1.regs.rdx.toBitVec, fvs, leaf, args⟩)
                case pre =>
                  refine ⟨htsp', hdi, rfl, ?_, h14', h15', rfl, hkept, h14t, h15t, ⟨s, hsp, hargs, hacc⟩, hal',
                    hM1, hga, hrep1, hgeo1, hka1, hext1, hφ1, hext1_pk, hxin.1, hxin.2, hfl, hrl1, hroomT, htopT, hfl2,
                    hal_live, hk32⟩
                  show s2.regs.rax.toBitVec.toNat = min (nPcAt a.a.g a.a.t) args.length
                  have hb' : s2.regs.rax.toBitVec.toNat <
                      (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 1 0#64 >>> 0))).toNat := by
                    simpa [BitVec.lt_def] using hb
                  rw [hnpc] at hb'
                  rw [Nat.min_eq_right (by lia)]; exact hraxk
                case mem =>
                  rw [hrax3, hk64, hdi, ← haddr] at hm
                  have hm2 := sat_replace (msRO_fold (gMS a.a.q.gw) a.a.g.cls a.a.t htc tm
                    ⟨hTm.1, haddr ▸ hTm.2⟩) hm (by xent)
                  simp only [minMem, top2, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, GRO, GROw]
                  rw [pure_sepConj_of_true hGf]
                  simp only [e56, e48, e40, e32, e24, e16, e8, ← hbx, ← hbp, ← h12, ← h13]
                  xsep hm2
            · have hnge : s.regs.rsi.toBitVec.ult
                  (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64 >>> 32))) = false := by
                assumption
              have htc : a.a.g.cls.length ≤ a.a.t := by
                simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hnge; lia
              xcut (.min ⟨σ1, x1, φ1, rt1, s1.regs.rdx.toBitVec, fvs, leaf, args⟩)
              case pre =>
                refine ⟨htsp', hdi, rfl, ?_, h14', h15', rfl, hkept, h14t, h15t, ⟨s, hsp, hargs, hacc⟩, hal',
                  hM1, hga, hrep1, hgeo1, hka1, hext1, hφ1, hext1_pk, hxin.1, hxin.2, hfl, hrl1, hroomT, htopT, hfl2,
                  hal_live, hk32⟩
                show (0#64 : BitVec 64).toNat = _
                simp [nPcAt, List.getElem?_eq_none htc]
              case mem =>
                rw [hrax3, hk64, hdi] at hm
                simp only [minMem, top2, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, GRO, GROw]
                rw [pure_sepConj_of_true hGf]
                simp only [e56, e48, e40, e32, e24, e16, e8, ← hbx, ← hbp, ← h12, ← h13]
                xsep hm

/-- `ib_gen_ih_parts` meets `ihPartsIC T nd` on the file's code at every placement. -/
theorem ih_parts_meets_code {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hop : (openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hsl : spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsf : spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill")) :
    (ihPartsIC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_ih_parts") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label
    (fun | .entry => r_entry T hk nd hop hsl hal0 hsf x R ra t | .min g => r_min T hk nd hal0 x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.G4.P2.IhParts
