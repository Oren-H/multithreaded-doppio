import ConLecheX86.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.Prove.F5.Spine
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.MajorOfModel

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf
open_if_ns ConLecheX86.Prove.F11.G4T.IbTargetMajorOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.IbTargetMajorOf

open_if_ns ConLecheX86.F2.Prove.F11

/-! ## The H slot of `Quot` -/

/-- **The H slot `BI_N_QUOT`** (one hypothesis on the view): 4096 slots, slot 11 a handle of the name `Quot`. -/
def QuotSlot (V : ConLecheX86.F2.Prove.F7.KView) : Prop :=
  ∀ fe st hs, V.hOK fe st hs → hs.length = 4096 ∧ st.decodeN (ConLecheX86.Prove.F11.G4T.IbTargetMajorOf.hslotN hs 11) = some ConLeche.quotName

section Tier

variable (T : TierI)

/-- **An intern that finds its node** leaves the state as it was. -/
theorem intern_hit'F2 {s : RState} {v : Node} {h : Handle} (hwf : s.store.WF) (hn : s.store.node? h = some v) :
    @internF2 RState T.I v s = .ok (h, s) := by
  have hi : s.store.intern2 v = some (h, s.store) := by
    unfold Store.intern2; rw [(hwf.index v h).2 hn]
  rw [tier_intern]
  simp only [Red.runW, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hi, set, StateT.set,
    pure, StateT.pure, Except.pure, Except.bind]

theorem paramLevels_go_hit {s : RState} (hwf : s.store.WF) :
    ∀ (lps us : List Handle), us.length = lps.length →
      (∀ q ∈ lps.zip us, s.store.node? q.2 = some (.l (.param q.1))) →
      @paramLevels.goF2 RState T.I lps s = .ok (us, s)
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | n :: nsF2, u :: us, hl, hz => by
    have h1 : s.store.node? u = some (.l (.param n)) := hz (n, u) (by simp)
    have h2 := paramLevels_go_hit hwf nsF2 us (by simpa using hl)
      (fun q hq => hz q (by simp [hq]))
    have hu : @internF2 RState T.I (.l (.param n)) s = .ok (u, s) := intern_hit'F2 T hwf h1
    show ((do let u ← @internF2 RState T.I (.l (.param n)); let rest ← @paramLevels.goF2 RState T.I nsF2; pure (u :: rest)) : RM (List Handle)) s = _
    exact (RM.bind_ok hu).trans ((RM.bind_ok h2).trans rfl)

/-- **The deviation of the member arm** (STORE STEP 4): SHAPE's `SH_LVLS` is `paramLevels p.lps`' value, and the
model's re-intern is a run that leaves the state. -/
theorem paramLevels_hit {s : RState} {lps : List Handle} {lv : Handle} (hwf : s.store.WF)
    (hp : ParamLvlsAt s.store lps lv) : @paramLevelsF2 RState T.I lps s = .ok (lv, s) := by
  obtain ⟨us, hl, hz, hlv⟩ := hp
  have hg := paramLevels_go_hit T hwf lps us hl hz
  have hi : @internF2 RState T.I (.ls us) s = .ok (lv, s) := intern_hit'F2 T hwf hlv
  unfold paramLevelsF2
  exact (RM.bind_ok hg).trans hi

/-- **A name the store holds is interned to its handle**, the state unchanged. -/
theorem internName_hit {s : RState} (hwf : s.store.WF) :
    ∀ (nm : ConLeche.Name) {q : Handle}, s.store.decodeN q = some nm → @internNameF2 RState T.I nm s = .ok (q, s)
  | .anonymous, q, hd => by
    have hv := ConLecheX86.Link.decodeN_inv hd
    exact intern_hit'F2 T hwf (ConLecheX86.Link.node?_of_viewN hv)
  | .str pre x, q, hd => by
    obtain ⟨ph, xh, hv, -, -, hp, hx⟩ := ConLecheX86.Link.decodeN_inv hd
    have h1 := internName_hit hwf pre hp
    have h2 : @internSF2 RState T.I x s = .ok (xh, s) :=
      intern_hit'F2 T hwf (ConLecheX86.Link.node?_of_viewS hx)
    have h3 : @internNNodeF2 RState T.I (.str ph xh) s = .ok (q, s) :=
      intern_hit'F2 T hwf (ConLecheX86.Link.node?_of_viewN hv)
    simp only [ConLecheX86.Model.Ind.internNameF2]
    exact (RM.bind_ok h1).trans ((RM.bind_ok h2).trans h3)
  | .num pre k, q, hd => by
    obtain ⟨ph, hv, -, hp⟩ := ConLecheX86.Link.decodeN_inv hd
    have h1 := internName_hit hwf pre hp
    have h3 : @internNNodeF2 RState T.I (.num ph k) s = .ok (q, s) :=
      intern_hit'F2 T hwf (ConLecheX86.Link.node?_of_viewN hv)
    simp only [ConLecheX86.Model.Ind.internNameF2]
    exact (RM.bind_ok h1).trans h3

/-- **The deviation of the outside arm** (STORE STEP 5): the H slot's handle of `Quot` is `pinQuot`'s value, the
state unchanged. -/
theorem pinQuot_hit {s : RState} {q : Handle} (hwf : s.store.WF) (hq : s.store.decodeN q = some ConLeche.quotName) :
    @pinQuotF2 RState T.I s = .ok (q, s) :=
  internName_hit T hwf ConLeche.quotName hq

end Tier

end ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf

namespace ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf
open_if_ns ConLecheX86.Prove.F11.G4T.IbTargetMajorOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.IbTargetMajorOf

open_if_ns ConLecheX86.F2.Prove.F11

section Runs

variable (T : TierI)

theorem tagOf_const {σ : RState} {h n us : Handle} (hv : σ.store.viewE? h = some (.const n us)) :
    @tagOf RState T.I h σ = .ok (.const, σ) := by
  simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.pure, Except.bind]

theorem viewConst_const {σ : RState} {h n us : Handle} (hv : σ.store.viewE? h = some (.const n us)) :
    @viewConst RState T.I h σ = .ok (some (n, us), σ) := by
  simp only [viewConst, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.pure, Except.bind]

/-- **The model's run at a member major** (the text's member arm): the spine read, the head a constant `I.{us}`,
`I` the member `t`'s name, `us = SH_LVLS`, the first `nP` arguments the first `nP` of `fvs`. -/
theorem model_member {a : Args} {fe : EnvV} {σ : RState} {args : List Handle} {hd I us : Handle} {t : Nat}
    {ms : MemberShape} (hwf : σ.store.WF)
    (hA : @getAppArgs RState T.I coreWalkFuel a.mty σ = .ok (args, σ))
    (hF : @getAppFn RState T.I coreWalkFuel a.mty σ = .ok (hd, σ))
    (hv : σ.store.viewE? hd = some (.const I us))
    (hfi : a.p.memberNames.findIdx? (· == I) = some t)
    (hms : a.p.members[t]? = some ms)
    (hpl : ParamLvlsAt σ.store a.p.lps a.lv)
    (hus : us = a.lv) (hds : args.take a.p.nP = a.fvs.take a.p.nP) :
    model T a fe σ = .ok (ConLecheX86.Prove.F11.G4T.IbTargetMajorOf.memberM a I us t ms, σ) := by
  have hpl' := paramLevels_hit T hwf hpl
  have ht := tagOf_const T hv
  have hc := viewConst_const T hv
  unfold model targetMajorOfF2
  refine (RM.bind_ok hA).trans ((RM.bind_ok hF).trans ((RM.bind_ok ht).trans ?_))
  simp only [beq_self_eq_true, ↓reduceIte]
  refine (RM.bind_ok hc).trans ?_
  simp only [hfi, hms, unwrapOr]
  refine (RM.bind_ok (show (pure ms : AM RState MemberShape) σ = .ok (ms, σ) from rfl)).trans ?_
  refine (RM.bind_ok hpl').trans ?_
  simp only [hus, hds, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  rfl

end Runs

section Spine

variable (T : TierI)

open ConLecheX86.Prove.F5.Spine (appFnS_app appFnS_other appArgsAccS_app appArgsAccS_other numArgsS_app
  numArgsS_other app_kids node_of_viewE)

/-- An app node's function lies at least two words below it (the entries are apart, each takes two words). -/
theorem app_fn_gap {st : Store} (hwf : st.WF) {h f a : Handle} (hv : st.viewE? h = some (.app f a)) : f + 2 ≤ h := by
  obtain ⟨hf, -, hfv, -⟩ := app_kids hwf hv
  obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp hfv
  obtain ⟨e1, he1, hw1⟩ := ConLecheX86.Prove.Store.node?_eq_some (node_of_viewE hv')
  obtain ⟨e2, he2, -⟩ := ConLecheX86.Prove.Store.node?_eq_some (node_of_viewE hv)
  have := hwf.apart f e1 h e2 he1 he2 hf
  have := ConLecheX86.Prove.Store.two_le_words e1.node
  simp only [Handle] at *
  omega

theorem tagOf_app {σ : RState} {h f a : Handle} (hv : σ.store.viewE? h = some (.app f a)) :
    @tagOf RState T.I h σ = .ok (.app, σ) := by
  simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.pure, Except.bind]

theorem tagOf_other {σ : RState} {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v)
    (hna : ∀ f a, v ≠ .app f a) : ∃ tg, @tagOf RState T.I h σ = .ok (tg, σ) ∧ tg ≠ .app := by
  cases v with
  | app f a => exact absurd rfl (hna f a)
  | bvar => exact ⟨.bvar, by simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | fvar => exact ⟨.fvar, by simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | sort => exact ⟨.sort, by simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | const => exact ⟨.const, by simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | lam => exact ⟨.lam, by simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | forallE => exact ⟨.forallE, by simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | letE => exact ⟨.letE, by simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | natLit => exact ⟨.lit, by simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | strLit => exact ⟨.lit, by simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | proj => exact ⟨.proj, by simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind], by decide⟩

theorem viewApp_app {σ : RState} {h f a : Handle} (hv : σ.store.viewE? h = some (.app f a)) :
    @viewApp RState T.I h σ = .ok (some (f, a), σ) := by
  simp only [viewApp, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.pure, Except.bind]

/-- **The model's head is the machine's** (`spine_len`'s `rdx`): within the fuel, `getAppFn` reads the store only. -/
theorem getAppFn_hit {σ : RState} (hwf : σ.store.WF) : ∀ (fuel : Nat) {h r : Handle}, h < 2 * fuel →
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
          have ih := getAppFn_hit hwf fuel (h := f) (by have := app_fn_gap hwf hv; simp only [Handle] at *; omega) hr
          rw [show fuel + 1 = fuel.succ from rfl, @getAppFn.eq_2 RState T.I]
          refine (RM.bind_ok (tagOf_app T hv)).trans ?_
          simp only [beq_self_eq_true, ↓reduceIte]
          refine (RM.bind_ok (viewApp_app T hv)).trans ?_
          exact ih
        · rw [Red.appFnS, hv] at hr; simp [hf] at hr
      · have hna : ∀ f a, v ≠ .app f a := fun f a e => hap ⟨f, a, e⟩
        rw [appFnS_other hv hna] at hr; cases hr
        obtain ⟨tg, ht, hne⟩ := tagOf_other T hv hna
        rw [show fuel + 1 = fuel.succ from rfl, @getAppFn.eq_2 RState T.I]
        refine (RM.bind_ok ht).trans ?_
        simp only [beq_iff_eq, hne, ↓reduceIte]
        rfl

/-- **The model's arguments are the machine's** (`spine_fill`'s list): within the fuel, `getAppArgs` reads the
store only, and `appArgsAccS h acc` is its list followed by `acc`. -/
theorem getAppArgs_hit {σ : RState} (hwf : σ.store.WF) : ∀ (fuel : Nat) {h : Handle} {acc r : List Handle},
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
          obtain ⟨as, ih, hras⟩ := getAppArgs_hit hwf fuel (h := f)
            (by have := app_fn_gap hwf hv; simp only [Handle] at *; omega) hr
          refine ⟨as ++ [a], ?_, by rw [hras, List.append_assoc]; rfl⟩
          rw [show fuel + 1 = fuel.succ from rfl, @getAppArgs.eq_2 RState T.I]
          refine (RM.bind_ok (tagOf_app T hv)).trans ?_
          simp only [beq_self_eq_true, ↓reduceIte]
          refine (RM.bind_ok (viewApp_app T hv)).trans ?_
          exact (RM.bind_ok ih).trans rfl
        · rw [Red.appArgsAccS, hv] at hr; simp [hf] at hr
      · have hna : ∀ f a, v ≠ .app f a := fun f a e => hap ⟨f, a, e⟩
        rw [appArgsAccS_other hv hna] at hr; cases hr
        obtain ⟨tg, ht, hne⟩ := tagOf_other T hv hna
        refine ⟨[], ?_, rfl⟩
        rw [show fuel + 1 = fuel.succ from rfl, @getAppArgs.eq_2 RState T.I]
        refine (RM.bind_ok ht).trans ?_
        simp only [beq_iff_eq, hne, ↓reduceIte]
        rfl

/-- **The spine calls' answers are the model's first two steps** (`getAppArgs`, `getAppFn` at `coreWalkFuel`,
the state unchanged), for a handle below `2^32`. -/
theorem spine_model {σ : RState} (hwf : σ.store.WF) {e : Handle} (he : e < 2 ^ 32) {k hd : Nat}
    {args : List Handle} (hk : Red.numArgsS σ.store e 0 = some k) (hh : Red.appFnS σ.store e = some hd)
    (hA : Red.appArgsAccS σ.store e [] = some args) :
    @getAppArgs RState T.I coreWalkFuel e σ = .ok (args, σ) ∧
      @getAppFn RState T.I coreWalkFuel e σ = .ok (hd, σ) ∧ args.length = k := by
  have hf : e < 2 * coreWalkFuel := by simp only [Handle] at he ⊢; unfold coreWalkFuel; omega
  obtain ⟨as, h1, h2⟩ := getAppArgs_hit T hwf coreWalkFuel hf hA
  rw [List.append_nil] at h2
  subst h2
  have := ConLecheX86.Prove.F11.G4T.IbTargetMajorOf.numArgsS_len (st := σ.store) (e + 1) (Nat.lt_succ_self e) hk hA
  simp only [List.length_nil, Nat.add_zero, Nat.zero_add] at this
  exact ⟨h1, getAppFn_hit T hwf coreWalkFuel hf hh, this.symm⟩

end Spine

end ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf
