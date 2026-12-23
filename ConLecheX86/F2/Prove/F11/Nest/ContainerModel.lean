import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.M3a.RedBase
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Nest.CModel
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

open_if_ns ConLecheX86.F2.Prove.F11

variable (T : TierI)

/-- The function `nestContainer` filters the constructor names with (its text, at `T.I`). -/
def ctorF (fe : EnvV) (C : Handle) : Handle → AM RState (Option (CValH × Nat × Nat)) := fun n => do
  match ← @EnvV.find? RState T.I fe n with
  | some ci => @nestCtorEntry RState T.I C ci
  | none => pure none

/-! ## Helpers -/

/-- The store read at `T.I`. -/
theorem find_eq (fe : EnvV) (n : Handle) (σ : RState) :
    @EnvV.find? RState T.I fe n σ = .ok (fe.findV σ.store n, σ) := by
  simp only [EnvV.find?, getStore, T.store_eq, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.pure, Except.bind]

theorem tagOf_const' {σ : RState} {h n us : Handle} (hv : σ.store.viewE? h = some (.const n us)) :
    @tagOf RState T.I h σ = .ok (.const, σ) := by
  simp only [Ind.tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.pure, Except.bind]

theorem viewConst_const' {σ : RState} {h n us : Handle} (hv : σ.store.viewE? h = some (.const n us)) :
    @viewConst RState T.I h σ = .ok (some (n, us), σ) := by
  simp only [viewConst, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.pure, Except.bind]

theorem tagOf_app' {σ : RState} {h f a : Handle} (hv : σ.store.viewE? h = some (.app f a)) :
    @tagOf RState T.I h σ = .ok (.app, σ) := by
  simp only [Ind.tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.pure, Except.bind]

theorem viewApp_app' {σ : RState} {h f a : Handle} (hv : σ.store.viewE? h = some (.app f a)) :
    @viewApp RState T.I h σ = .ok (some (f, a), σ) := by
  simp only [viewApp, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.pure, Except.bind]

theorem tagOf_view {σ : RState} {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v) :
    ∃ tg, @tagOf RState T.I h σ = .ok (tg, σ) ∧ ((∀ f a, v ≠ .app f a) → tg ≠ .app) ∧
      ((∀ n us, v ≠ .const n us) → tg ≠ .const) := by
  cases v <;>
    simp only [Ind.tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, Except.pure, Except.bind] <;>
    exact ⟨_, rfl, fun hn => by first | decide | exact absurd rfl (hn _ _),
      fun hn => by first | decide | exact absurd rfl (hn _ _)⟩

theorem node_of_viewE' {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    st.node? h = some (.e v) := by
  unfold Store.viewE? at hv
  split at hv
  · rename_i w hw; cases hv; exact hw
  · cases hv

theorem appFnS_app' {st : Store} {h f a : Handle} (hv : st.viewE? h = some (.app f a)) (hf : f < h) :
    Red.appFnS st h = Red.appFnS st f := by
  rw [Red.appFnS, hv]; simp only [hf, ite_true]

theorem appFnS_other' {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hna : ∀ f a, v ≠ .app f a) : Red.appFnS st h = some h := by
  rw [Red.appFnS, hv]
  cases v <;> first | rfl | exact absurd rfl (hna _ _)

/-- A handle whose head read answers is a live expression node. -/
theorem appFnS_live {st : Store} {h r : Handle} (hr : Red.appFnS st h = some r) : ∃ v, st.viewE? h = some v := by
  cases hv : st.viewE? h with
  | none => rw [Red.appFnS, hv] at hr; cases hr
  | some v => exact ⟨v, rfl⟩

theorem app_fn_gap' {st : Store} (hwf : st.WF) {h f a : Handle} (hv : st.viewE? h = some (.app f a)) (hf : f < h)
    {w : NodeE} (hfv : st.viewE? f = some w) : f + 2 ≤ h := by
  obtain ⟨e1, he1, hw1⟩ := ConLecheX86.Prove.Store.node?_eq_some (node_of_viewE' hfv)
  obtain ⟨e2, he2, -⟩ := ConLecheX86.Prove.Store.node?_eq_some (node_of_viewE' hv)
  have := hwf.apart f e1 h e2 he1 he2 hf
  have := ConLecheX86.Prove.Store.two_le_words e1.node
  simp only [Handle] at *
  omega

theorem getAppFn_hit' {σ : RState} (hwf : σ.store.WF) : ∀ (fuel : Nat) {h r : Handle}, h < 2 * fuel →
    Red.appFnS σ.store h = some r → @getAppFn RState T.I fuel h σ = .ok (r, σ)
  | 0, _, _, hh, _ => absurd hh (Nat.not_lt_zero _)
  | fuel + 1, h, r, hh, hr => by
    cases hv : σ.store.viewE? h with
    | none => rw [Red.appFnS, hv] at hr; cases hr
    | some v =>
      by_cases hap : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hap
        by_cases hf : f < h
        · rw [appFnS_app' hv hf] at hr
          obtain ⟨w, hw⟩ := appFnS_live hr
          have ih := getAppFn_hit' hwf fuel (h := f)
            (by have := app_fn_gap' hwf hv hf hw; simp only [Handle] at *; omega) hr
          rw [show fuel + 1 = fuel.succ from rfl, @getAppFn.eq_2 RState T.I]
          refine (RM.bind_ok (tagOf_app' T hv)).trans ?_
          simp only [beq_self_eq_true, ↓reduceIte]
          refine (RM.bind_ok (viewApp_app' T hv)).trans ?_
          exact ih
        · rw [Red.appFnS, hv] at hr; simp [hf] at hr
      · have hna : ∀ f a, v ≠ .app f a := fun f a e => hap ⟨f, a, e⟩
        rw [appFnS_other' hv hna] at hr; cases hr
        obtain ⟨tg, ht, hne, -⟩ := tagOf_view T hv
        rw [show fuel + 1 = fuel.succ from rfl, @getAppFn.eq_2 RState T.I]
        refine (RM.bind_ok ht).trans ?_
        simp only [beq_iff_eq, hne hna, ↓reduceIte]
        rfl

/-! ## `filterMapM.loop` in the state monad -/

theorem loop_nil (fe : EnvV) (C : Handle) (acc : List (CValH × Nat × Nat)) (σ : RState) :
    List.filterMapM.loop (ctorF T fe C) [] acc σ = .ok (acc.reverse, σ) := by
  rfl

theorem loop_none {fe : EnvV} {C n : Handle} {ns : List Handle} {acc : List (CValH × Nat × Nat)} {σ : RState}
    (h : ctorF T fe C n σ = .ok (none, σ)) :
    List.filterMapM.loop (ctorF T fe C) (n :: ns) acc σ = List.filterMapM.loop (ctorF T fe C) ns acc σ := by
  rw [List.filterMapM.loop]
  exact RM.bind_ok h

theorem loop_some {fe : EnvV} {C n : Handle} {ns : List Handle} {acc : List (CValH × Nat × Nat)} {σ : RState}
    {b : CValH × Nat × Nat} (h : ctorF T fe C n σ = .ok (some b, σ)) :
    List.filterMapM.loop (ctorF T fe C) (n :: ns) acc σ = List.filterMapM.loop (ctorF T fe C) ns (b :: acc) σ := by
  rw [List.filterMapM.loop]
  exact RM.bind_ok h

/-! ## `nestContainer` -/

/-- Not an inductive: `none`, the state unchanged. -/
theorem container_none {fe : EnvV} {C : Handle} {σ : RState}
    (h : ∀ cv caps, fe.findV σ.store C ≠ some (.indInfo cv caps)) :
    @nestContainer RState T.I fe C σ = .ok (none, σ) := by
  unfold nestContainer
  refine (RM.bind_ok (find_eq T fe C σ)).trans ?_
  cases hc : fe.findV σ.store C with
  | none => rfl
  | some ci =>
    cases ci with
    | indInfo cv caps => exact absurd hc (h cv caps)
    | _ => rfl

/-- An inductive whose constructor names the filter maps to `ents` (the state unchanged): the answer. -/
theorem container_ind {fe : EnvV} {C : Handle} {σ : RState} {cv : CValH} {caps : IndCapsH}
    {ents : List (CValH × Nat × Nat)} (hf : fe.findV σ.store C = some (.indInfo cv caps))
    (hl : List.filterMapM.loop (ctorF T fe C) caps.ctors [] σ = .ok (ents, σ)) :
    @nestContainer RState T.I fe C σ =
      .ok ((match ents with
        | [] => some (caps.nparams, [])
        | c :: _ => some (c.2.1, ents.map fun c => (c.1, c.2.2))), σ) := by
  unfold nestContainer
  refine (RM.bind_ok (find_eq T fe C σ)).trans ?_
  rw [hf]
  refine (RM.bind_ok (m := List.filterMapM (ctorF T fe C) caps.ctors) hl).trans ?_
  cases ents <;> rfl

/-! ## `ctorF` at one name -/

theorem F_find_none {fe : EnvV} {C n : Handle} {σ : RState} (h : fe.findV σ.store n = none) :
    ctorF T fe C n σ = .ok (none, σ) := by
  unfold ctorF
  refine (RM.bind_ok (find_eq T fe n σ)).trans ?_
  rw [h]
  rfl

theorem F_not_ctor {fe : EnvV} {C n : Handle} {σ : RState} {ci : CInfoH} (h : fe.findV σ.store n = some ci)
    (hc : ∀ cv a b c, ci ≠ .ctorInfo cv a b c) : ctorF T fe C n σ = .ok (none, σ) := by
  unfold ctorF
  refine (RM.bind_ok (find_eq T fe n σ)).trans ?_
  rw [h]
  cases ci with
  | ctorInfo cv a b c => exact absurd rfl (hc cv a b c)
  | _ => rfl

theorem F_strip_none {fe : EnvV} {C n : Handle} {σ : RState} {cv : CValH} {nPc nF I : Nat}
    (h : fe.findV σ.store n = some (.ctorInfo cv nPc nF I))
    (hs : @stripPis RState T.I (nPc + nF) cv.type σ = .ok (none, σ)) : ctorF T fe C n σ = .ok (none, σ) := by
  unfold ctorF
  refine (RM.bind_ok (find_eq T fe n σ)).trans ?_
  rw [h]
  simp only [nestCtorEntry]
  exact (RM.bind_ok hs).trans rfl

/-- The constructor's body `q.2` (stripped of `nPc + nF` binders) has the spine head `h`, a node `v`: the entry is
the constructor exactly when `v` is a constant named `C`. -/
theorem F_head {fe : EnvV} {C n : Handle} {σ : RState} {cv : CValH} {nPc nF I : Nat}
    {q : List Handle × Handle} {h : Handle} {v : ConLecheX86.Model.NodeE} (hwf : σ.store.WF)
    (hf : fe.findV σ.store n = some (.ctorInfo cv nPc nF I))
    (hs : @stripPis RState T.I (nPc + nF) cv.type σ = .ok (some q, σ)) (hq : q.2 < 2 ^ 32)
    (ha : Red.appFnS σ.store q.2 = some h) (hv : σ.store.viewE? h = some v) :
    ctorF T fe C n σ = .ok ((match v with
      | .const n' _ => if n' = C then some (cv, nPc, nF) else none
      | _ => none), σ) := by
  have hg : @getAppFn RState T.I coreWalkFuel q.2 σ = .ok (h, σ) :=
    getAppFn_hit' T hwf coreWalkFuel (by unfold coreWalkFuel; simp only [Handle] at *; omega) ha
  unfold ctorF
  refine (RM.bind_ok (find_eq T fe n σ)).trans ?_
  rw [hf]
  simp only [nestCtorEntry]
  refine (RM.bind_ok hs).trans ?_
  refine (RM.bind_ok hg).trans ?_
  by_cases hk : ∃ n' us, v = .const n' us
  · obtain ⟨n', us, rfl⟩ := hk
    refine (RM.bind_ok (tagOf_const' T hv)).trans ?_
    simp only [beq_self_eq_true, ↓reduceIte]
    refine (RM.bind_ok (viewConst_const' T hv)).trans ?_
    by_cases hn : n' = C
    · simp only [hn, beq_self_eq_true, ↓reduceIte]; rfl
    · simp only [hn, ↓reduceIte, beq_iff_eq]; rfl
  · have hnc : ∀ n' us, v ≠ .const n' us := fun n' us e => hk ⟨n', us, e⟩
    obtain ⟨tg, ht, -, hne⟩ := tagOf_view T hv
    refine (RM.bind_ok ht).trans ?_
    simp only [beq_iff_eq, hne hnc, ↓reduceIte]
    cases v <;> first | rfl | exact absurd rfl (hnc _ _)

end ConLecheX86.F2.Prove.F11.Nest.CModel
