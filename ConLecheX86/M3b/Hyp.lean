module

public import ConLecheX86.M3b.Runs
public import ConLecheX86.M3b.Infer
public import ConLecheX86.M4a.NamesLink
public import ConLecheX86.M1.LinkIntern
public import ConLecheX86.M2.ResOK
public import ConLecheX86.M3k.Grow
public import ConLecheX86.M3k.Caches

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

structure IfaceOK (P env : Env) (fe : EnvV) : Prop where
  /-- `Expr.instantiateList e vs.reverse` (CoreC `instListRevM`, M3a `instListRevH`) -/
  instListRevH : ∀ {s₀ : RState} {e : H} {vs : Array H} {E : Expr} {Vs : List Expr},
    KOKL P env fe s₀ → s₀.store.decodeE e = some E → vs.toList.map s₀.store.decodeE = Vs.map some →
    Runs P env fe s₀ (instListRevH e vs) (fun st r => st.decodeE r = some (E.instantiateList Vs.reverse))
  /-- `Expr.abstractRange e d k` (CoreC `abstractRangeM`, M3a `abstractRangeH`) -/
  abstractRangeH : ∀ {s₀ : RState} {e : H} {E : Expr} (d j : Nat),
    KOKL P env fe s₀ → s₀.store.decodeE e = some E →
    Runs P env fe s₀ (abstractRangeH e d j) (fun st r => st.decodeE r = some (E.abstractRange d j))
  /-- `Expr.abstract1 e d` (CoreC `abstract1M`, M3a `abstract1H`) -/
  abstract1H : ∀ {s₀ : RState} {e : H} {E : Expr} (d : Nat),
    KOKL P env fe s₀ → s₀.store.decodeE e = some E →
    Runs P env fe s₀ (abstract1H e d) (fun st r => st.decodeE r = some (E.abstract1 d))
  /-- `Expr.instantiate1 b v` (CoreC `inst1M`, M3a `inst1H`) -/
  inst1H : ∀ {s₀ : RState} {b v : H} {B V : Expr},
    KOKL P env fe s₀ → s₀.store.decodeE b = some B → s₀.store.decodeE v = some V →
    Runs P env fe s₀ (inst1H b v) (fun st r => st.decodeE r = some (B.instantiate1 V))
  /-- `e.instantiateLevelParams ks us` (CoreC `instLevelParamsM`, M3a `instLevelParamsH`) -/
  instLevelParamsH : ∀ {s₀ : RState} {ks : List H} {us e : H} {Ks : List Name} {Us : List Level}
      {E : Expr}, KOKL P env fe s₀ → s₀.store.decNs ks = some Ks → s₀.store.decodeLs us = some Us →
    s₀.store.decodeE e = some E →
    Runs P env fe s₀ (instLevelParamsH ks us e)
      (fun st r => st.decodeE r = some (E.instantiateLevelParams Ks Us))
  /-- `Expr.getAppFn` (M3a `getAppFnH`) -/
  getAppFnH : ∀ {s₀ : RState} {e : H} {E : Expr}, KOKL P env fe s₀ → s₀.store.decodeE e = some E →
    Runs P env fe s₀ (getAppFnH e) (fun st r => st.decodeE r = some E.getAppFn)
  /-- `Expr.getAppArgs` (M3a `getAppArgsH`) -/
  getAppArgsH : ∀ {s₀ : RState} {e : H} {E : Expr}, KOKL P env fe s₀ → s₀.store.decodeE e = some E →
    Runs P env fe s₀ (getAppArgsH e) (fun st r => r.map st.decodeE = E.getAppArgs.map some)

/-! ## A level record against a pure record (both grades) -/

def BodyRunsV (P env : Env) (fe : EnvV) (body : Nat → H → H → RM Bool)
    (spec : Nat → Expr → Expr → CheckM Bool) : Prop :=
  ∀ s₀ d i j a b, KOKL P env fe s₀ → s₀.store.decodeE i = some a → s₀.store.decodeE j = some b →
    Expr.WScoped d a → Expr.WScoped d b →
    Runs P env fe s₀ (body d i j) (fun _ x => SimV spec d a b x)

/-- **Every slot of the level record `k` simulates the field of the pure record `r`.** M3k's `KnotSpec
P env fe eager k` is this at `r = pureFns .verified eager env` (`KnotSpec.toRec`); the io grade runs the
bodies on `k.ioView` against `r.ioView` (`RecSpec.ioView`). The part lemmas are stated over `RecSpec`, so
one proof serves both grades. -/
structure RecSpec (P env : Env) (fe : EnvV) (k : KnotH) (r : CoreFns) : Prop where
  whnfCore : ∀ c, BodyRuns P env fe (k.whnfCore c) (r.whnfCore c)
  whnf : BodyRuns P env fe k.whnf r.whnf
  infer : BodyRuns P env fe k.infer r.infer
  inferIO : BodyRuns P env fe k.inferIO r.inferIO
  defeq : BodyRunsV P env fe k.defeq r.defeq
  defeqE : BodyRunsV P env fe k.defeqE r.defeqE

theorem KnotSpec.toRec {P env : Env} {fe : EnvV} {eager : Bool} {k : KnotH}
    (hk : KnotSpec P env fe eager k) : RecSpec P env fe k (pureFns CheckMode.verified eager env) where
  whnfCore c := fun s₀ d i e hs hd hw => triple_iff_run.mp (hk.whnfCore c s₀ d i e hs hd hw)
  whnf := fun s₀ d i e hs hd hw => triple_iff_run.mp (hk.whnf s₀ d i e hs hd hw)
  infer := fun s₀ d i e hs hd hw => triple_iff_run.mp (hk.infer s₀ d i e hs hd hw)
  inferIO := fun s₀ d i e hs hd hw => triple_iff_run.mp (hk.inferIO s₀ d i e hs hd hw)
  defeq := fun s₀ d i j a b hs ha hb hwa hwb => triple_iff_run.mp (hk.defeq s₀ d i j a b hs ha hb hwa hwb)
  defeqE := fun s₀ d i j a b hs ha hb hwa hwb =>
    triple_iff_run.mp (hk.defeqE s₀ d i j a b hs ha hb hwa hwb)

theorem RecSpec.ioView {P env : Env} {fe : EnvV} {k : KnotH} {r : CoreFns}
    (h : RecSpec P env fe k r) : RecSpec P env fe k.ioView r.ioView where
  whnfCore := h.whnfCore
  whnf := h.whnf
  infer := h.inferIO
  inferIO := h.inferIO
  defeq := h.defeq
  defeqE := h.defeqE

variable {P env : Env} {fe : EnvV}

/-- Interning a node whose children are in the store keeps the invariant and puts the node at the
handle. -/
theorem intern_runs {s₀ : RState} (hs : KOKL P env fe s₀) {v : Node} (hk : s₀.store.KidsOK v) :
    Runs P env fe s₀ (liftW (·.intern v)) (fun st h => st.node? h = some v) := by
  intro r s' h
  obtain ⟨st', hi, rfl⟩ := liftW_ok.mp h
  obtain ⟨hwf, hx, hn, -⟩ := intern_spec hs.wf hk hi
  exact ⟨KOKL.grow hs hwf (Kept.intern_grows hs.wf hk hi), hx, hn⟩

theorem mkE_runs {s₀ : RState} {v : NodeE} (hs : KOKL P env fe s₀) (hk : s₀.store.KidsOK (.e v)) :
    Runs P env fe s₀ (mkE v) (fun st h => st.viewE? h = some v) :=
  (intern_runs hs hk).mono (fun _ _ _ hn => by simp [Store.viewE?, hn])

theorem mkL_runs {s₀ : RState} {v : NodeL} (hs : KOKL P env fe s₀) (hk : s₀.store.KidsOK (.l v)) :
    Runs P env fe s₀ (mkL v) (fun st h => st.viewL? h = some v) :=
  (intern_runs hs hk).mono (fun _ _ _ hn => by simp [Store.viewL?, hn])

theorem lsNil_runs {s₀ : RState} (hs : KOKL P env fe s₀) :
    Runs P env fe s₀ lsNil (fun st h => st.decodeLs h = some []) := by
  intro r s' h
  obtain ⟨st', hi, rfl⟩ := liftW_ok.mp h
  have hk : s₀.store.KidsOK (.ls []) := by simp [Store.KidsOK]
  obtain ⟨hwf, hx, hd⟩ := internLs_spec hs.wf (by rfl) hi
  exact ⟨KOKL.grow hs hwf (Kept.intern_grows hs.wf hk hi), hx, hd⟩

theorem constTyAt_runs {s₀ : RState} {k : H} {n : Name} {us : List Level} {ci : ConstantInfo}
    {compute : H → RM H} (hs : KOKL P env fe s₀) (hk : s₀.store.decodeE k = some (.const n us))
    (hf : env.find? n = some ci)
    (hc : Runs P env fe s₀ (compute k) (fun st r => st.decodeE r =
      some (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us))) :
    Runs P env fe s₀ (constTyAtFH fe compute k) (fun st r => st.decodeE r =
      some (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us)) := by
  intro r s' hr
  rw [constTyAtFH_run] at hr
  cases hl : s₀.constTy.get? k with
  | some r₀ =>
    simp only [hl, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨n', us', ci', hk', -, hf', hi⟩ := hs.constTy k r₀ hl
    rw [hk] at hk'
    simp only [Option.some.injEq, Expr.const.injEq] at hk'
    obtain ⟨rfl, rfl⟩ := hk'
    rw [hf] at hf'; cases hf'
    exact ⟨hs, Store.Ext.refl _, hi⟩
  | none =>
    simp only [hl] at hr
    cases hb₁ : compute k s₀ with
    | error x => rw [hb₁] at hr; cases hr
    | ok p =>
      obtain ⟨r₁, s₁⟩ := p
      simp only [hb₁] at hr
      obtain ⟨hs₁, hx₁, hv⟩ := hc r₁ s₁ hb₁
      have hk₁ := decodeE_ext hx₁ hk
      cases hfr : s₁.freshFor fe k with
      | none => rw [hfr] at hr; cases hr
      | some s₂ =>
        simp only [hfr, Except.ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨hs₂, -, -, hx₂, -⟩ := hs₁.freshFor hk₁ hfr
        have hv₂ := decodeE_ext hx₂ hv
        have hput := hs₂.toKOK.putConstTy (decodeE_ext hx₂ hk₁) hf hv₂
        refine ⟨hs₂.frame hput (by split <;> rfl) (by split <;> rfl)
          (by split <;> exact Store.Ext.refl _) (by split <;> rfl), ?_, ?_⟩
        · split <;> exact hx₁.trans hx₂
        · split <;> exact hv₂

/-! ## Derived: the interns M3b's bodies make, with the decode of the result -/

theorem mkE_fvar_runs (hI : IfaceOK P env fe) {s₀ : RState} {idx : Nat} {ty : H} {Ty : Expr}
    (hs : KOKL P env fe s₀) (ht : s₀.store.decodeE ty = some Ty) :
    Runs P env fe s₀ (mkE (.fvar idx ty)) (fun st h => st.decodeE h = some (.fvar idx Ty)) := by
  refine (mkE_runs hs (by simp [Store.KidsOK, ht])).monoK ?_
  intro s' h hk hx hv
  have hd := decodeE_of_view hk.wf hv
  simp only at hd
  rw [hd, decodeE_ext hx ht]; rfl

theorem mkE_sort_runs (hI : IfaceOK P env fe) {s₀ : RState} {u : H} {U : Level}
    (hs : KOKL P env fe s₀) (hu : s₀.store.decodeL u = some U) :
    Runs P env fe s₀ (mkE (.sort u)) (fun st h => st.decodeE h = some (.sort U)) := by
  refine (mkE_runs hs (by simp [Store.KidsOK, hu])).monoK ?_
  intro s' h hk hx hv
  have hd := decodeE_of_view hk.wf hv
  simp only at hd
  rw [hd, decodeL_ext hx hu]; rfl

theorem mkE_forallE_runs (hI : IfaceOK P env fe) {s₀ : RState} {ty b : H} {Ty B : Expr}
    (hs : KOKL P env fe s₀) (ht : s₀.store.decodeE ty = some Ty) (hb : s₀.store.decodeE b = some B) :
    Runs P env fe s₀ (mkE (.forallE ty b)) (fun st h => st.decodeE h = some (.forallE Ty B)) := by
  refine (mkE_runs hs (by simp [Store.KidsOK, ht, hb])).monoK ?_
  intro s' h hk hx hv
  have hd := decodeE_of_view hk.wf hv
  simp only at hd
  rw [hd, decodeE_ext hx ht, decodeE_ext hx hb]; rfl

theorem mkE_const_runs (hI : IfaceOK P env fe) {s₀ : RState} {n us : H} {N : Name} {Us : List Level}
    (hs : KOKL P env fe s₀) (hn : s₀.store.decodeN n = some N) (hu : s₀.store.decodeLs us = some Us) :
    Runs P env fe s₀ (mkE (.const n us)) (fun st h => st.decodeE h = some (.const N Us)) := by
  refine (mkE_runs hs (by simp [Store.KidsOK, hn, hu])).monoK ?_
  intro s' h hk hx hv
  have hd := decodeE_of_view hk.wf hv
  simp only at hd
  rw [hd, decodeN_ext hx hn, decodeLs_ext hx hu]; rfl

theorem mkL_succ_runs (hI : IfaceOK P env fe) {s₀ : RState} {u : H} {U : Level}
    (hs : KOKL P env fe s₀) (hu : s₀.store.decodeL u = some U) :
    Runs P env fe s₀ (mkL (.succ u)) (fun st h => st.decodeL h = some (.succ U)) := by
  refine (mkL_runs hs (by simp [Store.KidsOK, hu])).monoK ?_
  intro s' h hk hx hv
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp (decodeL_isSome_of_view hk.wf hv)
  have hU := decodeL_ext hx hu
  have hi := decodeL_inv hL
  cases L with
  | succ L' =>
    obtain ⟨a, ha, -, haL⟩ := hi
    rw [hv] at ha; cases ha; rw [hU] at haL; cases haL; exact hL
  | _ => all_goals simp [hv] at hi

theorem mkL_imax_runs (hI : IfaceOK P env fe) {s₀ : RState} {u v : H} {U V : Level}
    (hs : KOKL P env fe s₀) (hu : s₀.store.decodeL u = some U) (hv : s₀.store.decodeL v = some V) :
    Runs P env fe s₀ (mkL (.imax u v)) (fun st h => st.decodeL h = some (.imax U V)) := by
  refine (mkL_runs hs (by simp [Store.KidsOK, hu, hv])).monoK ?_
  intro s' h hk hx hvw
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp (decodeL_isSome_of_view hk.wf hvw)
  have hU := decodeL_ext hx hu
  have hV := decodeL_ext hx hv
  have hi := decodeL_inv hL
  cases L with
  | imax L₁ L₂ =>
    obtain ⟨a, b, ha, -, -, haL, hbL⟩ := hi
    rw [hvw] at ha; cases ha; rw [hU] at haL; rw [hV] at hbL; cases haL; cases hbL; exact hL
  | _ => all_goals simp [hvw] at hi

theorem natLitH_runs {s₀ : RState} (hs : KOKL P env fe s₀) :
    Runs P env fe s₀ fe.natLitH (fun _ b => b = natLitStored env) := by
  intro r s' h
  simp only [EnvV.natLitH, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    Except.pure, Except.bind, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨hs, Store.Ext.refl _, natLitH_eq hs.wf hs.view.wk hs.view⟩

theorem strLitH_runs {s₀ : RState} (hs : KOKL P env fe s₀) :
    Runs P env fe s₀ fe.strLitH (fun _ b => b = strLitKept env) := by
  intro r s' h
  simp only [EnvV.strLitH, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    Except.pure, Except.bind, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨hs, Store.Ext.refl _, strLitH_eq hs.wf hs.view.wk hs.view⟩

theorem byteLitH_runs {s₀ : RState} (hs : KOKL P env fe s₀) :
    Runs P env fe s₀ fe.byteLitH (fun _ b => b = byteLitStored env) := by
  intro r s' h
  simp only [EnvV.byteLitH, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    Except.pure, Except.bind, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨hs, Store.Ext.refl _, byteLitH_eq hs.wf hs.view.wk hs.view⟩

theorem wkName_runs {s₀ : RState} (hs : KOKL P env fe s₀) (k : WkN) :
    Runs P env fe s₀ (pure (fe.wk.get k) : RM H) (fun st h => st.decodeN h = some k.name) :=
  Runs.pure' hs (hs.view.wk k)

theorem nameNat_runs {s₀ : RState} (hs : KOKL P env fe s₀) :
    Runs P env fe s₀ (nameNat fe) (fun st h => st.decodeN h = some natName) :=
  wkName_runs hs .natName

theorem nameString_runs {s₀ : RState} (hs : KOKL P env fe s₀) :
    Runs P env fe s₀ (nameString fe) (fun st h => st.decodeN h = some stringName) :=
  wkName_runs hs .stringName

theorem nameByteArray_runs {s₀ : RState} (hs : KOKL P env fe s₀) :
    Runs P env fe s₀ (nameByteArray fe) (fun st h => st.decodeN h = some byteArrayName) :=
  wkName_runs hs .byteArrayName

theorem nameEagerReduce_runs {s₀ : RState} (hs : KOKL P env fe s₀) :
    Runs P env fe s₀ (nameEagerReduce fe) (fun st h => st.decodeN h = some eagerReduceName) :=
  wkName_runs hs .eagerReduceName

/-- Decodes of a handle list survive store growth (shared by the spine and binder parts). -/
theorem map_decodeE_ext {st st' : Store} (hx : st.Ext st') :
    ∀ {l : List H} {L : List Expr}, l.map st.decodeE = L.map some → l.map st'.decodeE = L.map some
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: _, _ :: _, h => by
    simp only [List.map_cons, List.cons.injEq] at h ⊢
    exact ⟨decodeE_ext hx h.1, map_decodeE_ext hx h.2⟩

end ConLecheX86.Link
