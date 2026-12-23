import ConLecheX86.Prove.F11.G4T.MSpec
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.M3a.RedBase
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F5.Spine

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4T.IbTargetMajorOf

open ConLecheX86.Prove.F11

/-! ## The H slot of `Quot` -/

/-- The handle in slot `j` of the H area. -/
abbrev hslotN (hs : List (BitVec 32)) (j : Nat) : Nat := (hs.getD j 0#32).toNat

section Tier

variable (T : TierI)

end Tier

end ConLecheX86.Prove.F11.G4T.IbTargetMajorOf

namespace ConLecheX86.Prove.F11.G4T.IbTargetMajorOf

open ConLecheX86.Prove.F11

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

/-- The member arm's record. -/
def memberM (a : Args) (I us : Handle) (t : Nat) (ms : MemberShape) : TargetMajor :=
  { ind := I, lvls := us, ds := a.fvs.take a.p.nP, nPc := a.p.nP, nIdx := ms.nIdx, ctors := ms.ctors,
    member := some t, nfs := [], pfvs := a.pfvs }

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

/-- `spine_len`'s count is the length of `spine_fill`'s list. -/
theorem numArgsS_len {st : Store} : ∀ (N : Nat) {h : Handle} {n k : Nat} {acc r : List Handle}, h < N →
    Red.numArgsS st h n = some k → Red.appArgsAccS st h acc = some r → k + acc.length = n + r.length
  | 0, _, _, _, _, _, hh, _, _ => absurd hh (Nat.not_lt_zero _)
  | N + 1, h, n, k, acc, r, hh, hk, hr => by
    cases hv : st.viewE? h with
    | none => rw [Red.numArgsS, hv] at hk; cases hk
    | some v =>
      by_cases hap : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hap
        by_cases hf : f < h
        · rw [numArgsS_app hv hf] at hk
          rw [appArgsAccS_app hv hf] at hr
          have := numArgsS_len N (Nat.lt_of_lt_of_le hf (Nat.le_of_lt_succ hh)) hk hr
          simp only [List.length_cons] at this
          omega
        · rw [Red.numArgsS, hv] at hk; simp [hf] at hk
      · have hna : ∀ f a, v ≠ .app f a := fun f a e => hap ⟨f, a, e⟩
        rw [numArgsS_other hv hna] at hk
        rw [appArgsAccS_other hv hna] at hr
        cases hk; cases hr; rfl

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
  have := numArgsS_len (st := σ.store) (e + 1) (Nat.lt_succ_self e) hk hA
  simp only [List.length_nil, Nat.add_zero, Nat.zero_add] at this
  exact ⟨h1, getAppFn_hit T hwf coreWalkFuel hf hh, this.symm⟩

end Spine

end ConLecheX86.Prove.F11.G4T.IbTargetMajorOf
