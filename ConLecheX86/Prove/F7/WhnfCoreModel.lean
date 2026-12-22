import ConLecheX86.M3a.WhnfCore
import ConLecheX86.M1.LinkIntern

open ConLeche

namespace ConLecheX86.Prove.F7.WhnfCore

open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH

section
variable (fe : EnvV) (e : Bool) (k : KnotH) (d : Nat)

/-- **What the loop does with a step's answer** when the term had a key (`key = true`: a not-stuck application,
`proj`, `letE`); `vapp`: the term is an application (then `storesDone` also asks `r ≠ cur`). -/
def contK (c : Bool) (m : Nat) (P : List Handle) (cur : Handle) (vapp : Bool) : WhnfStepH → RM Handle
  | .done r => do
    storeChainFH fe e c (pushKey (!c && (if vapp then !(r == cur) else true)) cur P) [] r
    pure r
  | .cont e' => whnfCoreLoopH fe e k d c m (pushKey (!c) cur P) e'

/-- The finish: the chain's stores, then the answer. -/
def finH (c : Bool) (P : List Handle) (r : Handle) : RM Handle := do
  storeChainFH fe e c P [] r
  pure r

end

end ConLecheX86.Prove.F7.WhnfCore

namespace ConLecheX86.Prove.F7.WhnfCore

open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH

/-- A live expression node (as the knot's `LiveE`, which this file does not import). -/
def LiveE' (st : Store) (h : Handle) : Prop := (st.viewE? h).isSome

section Loop
variable {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {c : Bool} {m : Nat} {P : List Handle} {cur : Handle}
  {σ : RState}

theorem view_run {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v) : Red.view h σ = .ok (v, σ) := by
  simp [Red.view, Red.readS, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    Except.pure, Except.bind]

theorem appFn_run {h a : Handle} (ha : Red.appFnS σ.store h = some a) : Red.appFn h σ = .ok (a, σ) := by
  simp [Red.appFn, Red.readS, ha, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    Except.pure, Except.bind]

theorem bind_ok {α β : Type} {x : RM α} {f : α → RM β} {a : α} {σ σ' : RState} (h : x σ = .ok (a, σ')) :
    (x >>= f) σ = f a σ' := by
  show StateT.bind x f σ = _
  simp only [StateT.bind, h]
  rfl

theorem isStuckHead_run {h : Handle} {hv : NodeE} {σ : RState} (hv2 : σ.store.viewE? h = some hv) :
    Red.isStuckHead h σ = .ok (Red.isStuckHeadN hv, σ) := by
  unfold Red.isStuckHead
  rw [bind_ok (view_run hv2)]
  rfl

theorem bind_congr_run {α β : Type} {x y : RM α} {f g : α → RM β} {σ : RState} (hxy : x σ = y σ)
    (hfg : ∀ a, f a = g a) : (x >>= f) σ = (y >>= g) σ := by
  show StateT.bind x f σ = StateT.bind y g σ
  simp only [StateT.bind, hxy, funext hfg]

theorem probeU_run {sl : Slot} {h : Handle} {σ : RState} :
    probeU fe e sl h σ =
      .ok (match ((σ.memos e).get sl).get? h with
        | some r => some r
        | none => if !fe.ovl.isEmpty then σ.getL (sl.sid e) h else none, σ) := by
  cases hq : ((σ.memos e).get sl).get? h with
  | some r =>
    simp only [probeU, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
      Except.pure, Except.bind, hq]
  | none =>
    simp only [probeU, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
      Except.pure, Except.bind, hq]
    split <;> rfl

theorem appFnS_self {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hna : ∀ f a, v ≠ .app f a) : Red.appFnS st h = some h := by
  rw [Red.appFnS, hv]
  cases v <;> simp_all

/-- A stuck application (its head is its own head normal form, not a λ): no key, the stuck arm. -/
theorem loop_stuck {f a h : Handle} {hv : NodeE} (hv1 : σ.store.viewE? cur = some (.app f a))
    (ha : Red.appFnS σ.store cur = some h) (hv2 : σ.store.viewE? h = some hv) (hs : Red.isStuckHeadN hv = true) :
    whnfCoreLoopH fe e k d c (m + 1) P cur σ =
      (do
        match ← whnfStuckH fe e k d h cur with
        | .done r => finH fe e c P r
        | .cont e' => whnfCoreLoopH fe e k d c m P e') σ := by
  rw [whnfCoreLoopH, bind_ok (view_run hv1)]
  simp only [easyN, Bool.false_eq_true, ↓reduceIte]
  rw [bind_ok (appFn_run ha), bind_ok (view_run hv2)]
  simp only [keyN, hs, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind]
  have hstep : whnfCoreStepH fe e k d c h cur σ = whnfStuckH fe e k d h cur σ := by
    rw [whnfCoreStepH, bind_ok (view_run hv1)]
    simp only []
    rw [bind_ok (isStuckHead_run hv2), hs]
    rfl
  refine bind_congr_run hstep ?_
  intro st
  cases st <;> simp [storesDone, pushKey, finH]

end Loop

section More

variable {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {c : Bool}

theorem readS_run {α : Type} {f : Store → Option α} {a : α} {σ : RState} (h : f σ.store = some a) :
    Red.readS f σ = .ok (a, σ) := by
  simp [Red.readS, h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    Except.pure, Except.bind]

theorem lsLen_run {us : Handle} {n : Nat} {σ : RState} (h : σ.store.lsLen? us = some n) :
    Red.lsLen us σ = .ok (n, σ) := readS_run h

theorem numArgs_run {h : Handle} {n : Nat} {σ : RState} (hn : Red.numArgsS σ.store h 0 = some n) :
    Red.numArgs h σ = .ok (n, σ) := readS_run hn

theorem findC_run {n : Handle} {σ : RState} : Red.findC fe n σ = .ok (fe.findV σ.store n, σ) := rfl

theorem appArgsArr_run {h : Handle} {L : List Handle} {σ : RState} (hL : Red.appArgsAccS σ.store h [] = some L) :
    Red.appArgsArr h σ = .ok (L.toArray, σ) := by
  unfold Red.appArgsArr Red.appArgs
  rw [bind_ok (readS_run hL)]
  rfl

theorem fuel_succ : whnfCoreLoopFuel = 4611686018427387903 + 1 := by
  unfold whnfCoreLoopFuel; rfl

/-- The stuck arm, a recursor that fits: ι once, its rest of the spine re-applied. -/
theorem stuck_iota {h cur cn us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH}
    {na : Nat} {args : List Handle} {σ : RState} (hv1 : σ.store.viewE? h = some (.const cn us))
    (hf : fe.findV σ.store cn = some (.recInfo cv mI rP isK rules)) (hus : σ.store.lsLen? us = some cv.lps.length)
    (hna : Red.numArgsS σ.store cur 0 = some na) (hle : mI + 1 ≤ na)
    (hargs : Red.appArgsAccS σ.store cur [] = some args) :
    whnfStuckH fe e k d h cur σ =
      (do
        match ← iotaRecH fe e k d cn us cv mI rP isK rules args.toArray with
        | some e'' => pure (WhnfStepH.cont (← Red.mkAppRange e'' args.toArray (mI + 1) args.toArray.size))
        | none => pure (.done cur)) σ := by
  rw [whnfStuckH, bind_ok (view_run hv1)]
  simp only []
  rw [bind_ok findC_run, hf]
  simp only []
  rw [bind_ok (lsLen_run hus), bind_ok (numArgs_run hna),
    ite_eq_left ⟨rfl, hle⟩]
  rw [bind_ok (appArgsArr_run hargs)]
  rfl

/-! ### The non-λ spine: the store facts its steps read (interning one application at a time) -/

namespace NL

open ConLecheX86.Link

/-- A store's expression handle that decodes. -/
abbrev DE (st : Store) (h : Handle) : Prop := (st.decodeE h).isSome = true

theorem viewE_ext {st st' : Store} (hx : Store.Ext st st') {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : st'.viewE? h = some v := by
  unfold Store.viewE? Store.node? at *
  cases hn : st.nodes[h]? with
  | none => simp [hn] at hv
  | some ent => rw [hx.nodes h ent hn]; simpa [hn] using hv

theorem lsLen_ext {st st' : Store} (hx : Store.Ext st st') {h : Handle} {n : Nat}
    (hv : st.lsLen? h = some n) : st'.lsLen? h = some n := by
  unfold Store.lsLen? Store.viewLs? Store.node? at *
  cases hn : st.nodes[h]? with
  | none => simp [hn] at hv
  | some ent => rw [hx.nodes h ent hn]; simpa [hn] using hv

theorem appFnS_ext {st st' : Store} (hx : Store.Ext st st') :
    ∀ h r, Red.appFnS st h = some r → Red.appFnS st' h = some r := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro r hr
  rw [Red.appFnS] at hr ⊢
  cases hv : st.viewE? h with
  | none => simp [hv] at hr
  | some v =>
    rw [hv] at hr
    rw [viewE_ext hx hv]
    cases v with
    | app f a =>
      by_cases hf : f < h
      · simp only [hf, ↓reduceIte] at hr ⊢
        exact ih f hf r hr
      · simp [hf] at hr
    | _ => exact hr

theorem numArgsS_ext {st st' : Store} (hx : Store.Ext st st') :
    ∀ h n r, Red.numArgsS st h n = some r → Red.numArgsS st' h n = some r := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro n r hr
  rw [Red.numArgsS] at hr ⊢
  cases hv : st.viewE? h with
  | none => simp [hv] at hr
  | some v =>
    rw [hv] at hr
    rw [viewE_ext hx hv]
    cases v with
    | app f a =>
      by_cases hf : f < h
      · simp only [hf, ↓reduceIte] at hr ⊢
        exact ih f hf _ r hr
      · simp [hf] at hr
    | _ => exact hr

theorem numArgsS_add (st : Store) : ∀ h n, Red.numArgsS st h n = (Red.numArgsS st h 0).map (· + n) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro n
  rw [Red.numArgsS, Red.numArgsS]
  cases hv : st.viewE? h with
  | none => rfl
  | some v =>
    cases v with
    | app f a =>
      by_cases hf : f < h
      · simp only [hf, ↓reduceIte]
        rw [ih f hf (n + 1), ih f hf 1, Option.map_map]
        congr 1
        funext x
        simp only [Function.comp]
        omega
      · simp [hf]
    | _ => simp

theorem appFnS_app {st : Store} {fa v a : Handle} (hv : st.viewE? fa = some (.app v a)) (hlt : v < fa) :
    Red.appFnS st fa = Red.appFnS st v := by
  conv => lhs; rw [Red.appFnS, hv]
  simp [hlt]

theorem numArgsS_app {st : Store} {fa v a : Handle} (hv : st.viewE? fa = some (.app v a)) (hlt : v < fa) :
    Red.numArgsS st fa 0 = (Red.numArgsS st v 0).map (· + 1) := by
  conv => lhs; rw [Red.numArgsS, hv]
  simp only [hlt, ↓reduceIte]
  exact numArgsS_add st v 1

theorem viewE_of_DE {st : Store} {h : Handle} (hd : DE st h) : ∃ w, st.viewE? h = some w := by
  unfold DE at hd
  rw [Store.decodeE.eq_def] at hd
  cases hv : st.viewE? h with
  | none => rw [hv] at hd; simp at hd
  | some w => exact ⟨w, rfl⟩

theorem DE_app {st : Store} {h f a : Handle} (hv : st.viewE? h = some (.app f a)) (hd : DE st h) :
    f < h ∧ DE st f ∧ DE st a := by
  unfold DE at hd
  rw [Store.decodeE.eq_def, hv] at hd
  by_cases hf : f < h
  · by_cases ha : a < h
    · simp only [hf, ha, dite_true, opt2_isSome, Bool.and_eq_true] at hd
      exact ⟨hf, hd.1, hd.2⟩
    · simp [hf, ha] at hd
  · simp [hf] at hd

theorem DE_const_lsLen {st : Store} {h n us : Handle} (hv : st.viewE? h = some (.const n us)) (hd : DE st h) :
    ∃ m, st.lsLen? us = some m := by
  unfold DE at hd
  rw [Store.decodeE.eq_def, hv] at hd
  simp only [opt2_isSome, below_isSome, Bool.and_eq_true, decide_eq_true_eq] at hd
  have h2 := hd.2.2
  unfold Store.decodeLs at h2
  cases hl : st.viewLs? us with
  | none => rw [hl] at h2; simp at h2
  | some L => exact ⟨L.length, by simp [Store.lsLen?, hl]⟩

theorem appFnS_DE {st : Store} : ∀ h, DE st h → ∃ r, Red.appFnS st h = some r ∧ DE st r := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro hd
  obtain ⟨w, hv⟩ := viewE_of_DE hd
  rw [Red.appFnS, hv]
  cases w with
  | app f a =>
    obtain ⟨hf, hdf, -⟩ := DE_app hv hd
    simp only [hf, ↓reduceIte]
    exact ih f hf hdf
  | _ => exact ⟨h, rfl, hd⟩

theorem numArgsS_DE {st : Store} : ∀ h, DE st h → ∃ r, Red.numArgsS st h 0 = some r := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro hd
  obtain ⟨w, hv⟩ := viewE_of_DE hd
  cases w with
  | app f a =>
    obtain ⟨hf, hdf, -⟩ := DE_app hv hd
    obtain ⟨r, hr⟩ := ih f hf hdf
    refine ⟨r + 1, ?_⟩
    rw [Red.numArgsS, hv]
    simp only [hf, ↓reduceIte]
    rw [numArgsS_add, hr]; rfl
  | _ => exact ⟨0, by rw [Red.numArgsS, hv]⟩

theorem DE_of_live {st : Store} (hwf : st.WF) {h : Handle} (hl : LiveE' st h) : DE st h := by
  unfold LiveE' at hl
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hl
  have hn : st.node? h = some (.e w) := by
    unfold Store.viewE? at hw
    cases hn : st.node? h with
    | none => rw [hn] at hw; cases hw
    | some x =>
      rw [hn] at hw
      cases x <;> simp at hw
      rw [hw]
  exact hwf.decodes_of_node hn

theorem findV_decl {st st' : Store} {V : EnvV} {n : Handle} (h : st'.decl = st.decl) :
    V.findV st' n = V.findV st n := by
  simp [EnvV.findV, EnvT.findH, Store.declOf, h]

theorem runW_some {α : Type} {f : Store → Option (α × Store)} {a : α} {st' : Store} {σ : RState}
    (h : f σ.store = some (a, st')) : Red.runW f σ = .ok (a, { σ with store := st' }) := by
  simp [Red.runW, h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set,
    StateT.set, pure, StateT.pure, Except.pure, Except.bind]

theorem runW_none {α : Type} {f : Store → Option (α × Store)} {σ : RState}
    (h : f σ.store = none) : Red.runW f σ = .error .exhausted := by
  simp [Red.runW, h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure,
    Except.bind, throw, throwThe, MonadExceptOf.throw, StateT.lift]

theorem bind_err {α β : Type} {x : RM α} {f : α → RM β} {σ : RState} {s : Stop} (h : x σ = .error s) :
    (x >>= f) σ = .error s := by
  show StateT.bind x f σ = _
  simp only [StateT.bind, h]
  rfl

/-- The spine walk's invariant against the start `σ0`: the store only grew, the declarations are those of
`σ0`, the head is `H`, the argument count is `c`. -/
def SInv (σ0 : RState) (H : Handle) (σ' : RState) (v' : Handle) (c : Nat) : Prop :=
  Store.Ext σ0.store σ'.store ∧ σ'.store.decl = σ0.store.decl ∧ Red.appFnS σ'.store v' = some H ∧
    Red.numArgsS σ'.store v' 0 = some c

theorem live_ext {st st' : Store} (hx : Store.Ext st st') {h : Handle} (hl : LiveE' st h) : LiveE' st' h := by
  unfold LiveE' at *
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hl
  rw [viewE_ext hx hw]; rfl

/-- The start's facts the steps read: the head's node, the head's level list (when a constant). -/
structure SHead (σ0 : RState) (H : Handle) (hvH : NodeE) : Prop where
  view : σ0.store.viewE? H = some hvH
  ls : ∀ cn us, hvH = .const cn us → ∃ m, σ0.store.lsLen? us = some m

/-- With `c + 1` arguments no ι test holds, read in the start's store. -/
def SFail (fe : EnvV) (σ0 : RState) (hvH : NodeE) (c : Nat) : Prop :=
  ∀ cn us, hvH = .const cn us → ∀ cv mI rP isK rules,
    fe.findV σ0.store cn = some (.recInfo cv mI rP isK rules) → ∀ nus, σ0.store.lsLen? us = some nus →
      ¬ (c + 1 = mI + 1 ∧ nus = cv.lps.length)

end NL

end More

end ConLecheX86.Prove.F7.WhnfCore
