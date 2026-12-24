module

public import ConLecheX86.M3k.Spec
public import ConLecheX86.M2.ResOK
public import ConLecheX86.M2.MaskExt

public section

namespace ConLecheX86.Link.Kept

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Link

/-- **A slot's pure entry point gives the same answer in an extension, on a resolving key.** -/
theorem slot_op_ext {P T : Env} (hx : EnvExtT P T) (eager : Bool) (sl : Slot) {a : Expr}
    (ha : ResT P a) (d : Nat) : sl.op eager T d a = sl.op eager P d a := by
  have K := knot_extT .verified hx eager
  cases sl
  · have := (K.whnfCore false d ha).1
    simpa [Slot.op, pureFns] using this
  · have := (K.whnfCore true d ha).1
    simpa [Slot.op, pureFns] using this
  · have := (K.whnf d ha).1
    simpa [Slot.op, pureFns] using this
  · have := (K.infer d ha).1
    simpa [Slot.op, pureFns] using this
  · have := (K.inferIO d ha).1
    simpa [Slot.op, pureFns] using this

/-- The same for the equality test. -/
theorem defeq_ext {P T : Env} (hx : EnvExtT P T) (eager : Bool) {a b : Expr} (ha : ResT P a)
    (hb : ResT P b) (d : Nat) :
    isDefEqCore .verified eager T d a b = isDefEqCore .verified eager P d a b := by
  have := ((knot_extT .verified hx eager).defeq d ha hb).1
  simpa [pureFns] using this

/-- A stored constant's record is the same in two extensions of the prefix. -/
theorem find_ext {P T₁ T₂ : Env} (h₁ : EnvExtT P T₁) (h₂ : EnvExtT P T₂) {n : Name} {ci : ConstantInfo}
    (hP : (P.find? n).isSome = true) (hf : T₁.find? n = some ci) : T₂.find? n = some ci := by
  obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp hP
  rw [h₁.find n c₀ hc₀] at hf
  rw [← Option.some.inj hf]
  exact h₂.find n c₀ hc₀

/-- **One tower's memo set stays backed.** -/
theorem MemoSetOK.kept {P P' env env' : Env} {eager : Bool} {st : Store} {ms : MemoSet}
    (hm : MemoSetOK P eager env st ms) (hP : EnvExtT P P') (h₁ : EnvExtT P env) (h₂ : EnvExtT P env') :
    MemoSetOK P' eager env' st ms := by
  have pair : ∀ {a b : Handle} {r : Bool} {G : List Handle}, BEntryOK P (isDefEqCore .verified eager env) (UnitAns (ResT P) env eager st) (st.withCtx G) a b r →
      BEntryOK P' (isDefEqCore .verified eager env') (UnitAns (ResT P') env' eager st) (st.withCtx G) a b r := by
    rintro a b r G ⟨ea, eb, hda, hdb, hra, hrb, hop⟩
    refine ⟨ea, eb, hda, hdb, res_ext hP hra, res_ext hP hrb, fun hab d hda' hdb' => ?_, fun hab => ?_⟩
    · rw [defeq_ext h₂ eager hra hrb d, ← defeq_ext h₁ eager hra hrb d]
      exact hop.1 hab d hda' hdb'
    · exact ((hop.2 hab).kept hra h₁ h₂).mono fun _ hE => res_ext hP hE
  refine ⟨fun sl k v hk G => ?_, fun a b r hk G => pair (hm.defeq a b r hk G), fun he k v hk G E hE => ?_, fun k W hk G => ?_,
    fun i a b r hk G => pair (hm.ways i a b r hk G), fun a b r hk G => pair (hm.defeq2 a b r hk G)⟩
  · obtain ⟨a, b, hda, hdb, hra, hop⟩ := hm.slot sl k v hk G
    refine ⟨a, b, hda, hdb, res_ext hP hra, fun d hd => ?_⟩
    rw [slot_op_ext h₂ eager sl hra d, ← slot_op_ext h₁ eager sl hra d]
    exact hop d hd
  · obtain ⟨a, -, hda, -, hra, -⟩ := hm.slot .whnf k v hk G
    obtain rfl := Option.some.inj (hda.symm.trans hE)
    exact ((hm.rounds he k v hk G _ hda).kept hra h₁ h₂).mono fun _ hE => res_ext hP hE
  · rcases hm.want k W hk G with ⟨hl, a, w, v, hda, hdw, hra, hrw, hrv, hi, he⟩ | ⟨f, x, w, hda, hdw, hra, hc, hcw, hk⟩
    rotate_left
    · exact .inr ⟨f, x, w, hda, hdw, res_ext hP hra, hc, hcw, hk.kept hP⟩
    refine .inl ⟨hl, a, w, v, hda, hdw, res_ext hP hra, res_ext hP hrw, res_ext hP hrv, fun d hd => ?_, fun d hv hw => ?_⟩
    · have h := hi d hd
      rw [show inferTypeCore .verified eager env d a = Slot.infer.op eager env d a from rfl, slot_op_ext h₁ eager .infer hra d, ← slot_op_ext h₂ eager .infer hra d] at h
      exact h
    · rw [defeq_ext h₂ eager hrv hrw d, ← defeq_ext h₁ eager hrv hrw d]
      exact he d hv hw

/-- A view over the prefix's table has the prefix's projection tables. -/
theorem view_tables {st : Store} {fe : EnvV} {P env : Env} (hb : EnvOK st fe.base P) (hv : EnvOKV st fe env) :
    env.tables = P.tables := by
  have h := hv.decode
  simp only [EnvV.decode, hb.decode, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨os, -, rfl⟩ := h
  rfl

/-- **THE KEPT STEP ON HANDLES**: the knot's invariant at the prefix `P` and the environment `env` gives it
at a later prefix `P'` and any environment `env'` extending `P`, on the same state. -/
theorem KOK.kept {P P' env env' : Env} {fe fe' : EnvV} {s : RState} (h : KOK P env fe s)
    (hP : EnvExtT P P') (h₁ : EnvExtT P env) (h₂ : EnvExtT P env')
    (hb : EnvOK s.store fe'.base P') (hv : EnvOKV s.store fe' env') (hT : HeadEnv P') (hT' : ViewEnv P' env') (h₃ : EnvExtT P' env') :
    KOK P' env' fe' s := by
  refine ⟨h.wf, hb, hv, ResOK.ext h.res hP, MemoSetOK.kept h.plain hP h₁ h₂, MemoSetOK.kept h.eagerM hP h₁ h₂,
    fun k i hk => ?_, fun k i hk => ?_, fun c j ls i hk => ?_, h.lsimp, h.lnz, h.eqv, h.inst, h.opened, h.names, h.strict, hT, hT', fun x hm G => (h.maskOK x hm G).kept hP,
    fun i a ha => (h.askOK i a ha).kept hP, fun i a ha => (h.rkOK i a ha).kept hP, h₃⟩
  · rcases h.constTy k i hk with h1 | ⟨n, us, ci, hd, hres, hf, hi⟩
    · exact .inl h1
    have hn : (P.find? n).isSome = true := by
      simp only [ResT, resolves] at hres; exact hres
    exact .inr ⟨n, us, ci, hd, res_ext hP hres, find_ext h₁ h₂ hn hf, hi⟩
  · obtain ⟨n, us, cv, v, hint, hd, hres, hf, hi, hl⟩ := h.constVal k i hk
    have hn : (P.find? n).isSome = true := by
      simp only [ResT, resolves] at hres; exact hres
    exact ⟨n, us, cv, v, hint, hd, res_ext hP hres, find_ext h₁ h₂ hn hf, hi, hl⟩
  · obtain ⟨nc, nj, us, cv, mI, rP, isK, rules, rl, hc, hj, hls, hPc, hf, hrl, hi⟩ :=
      h.ruleBody c j ls i hk
    have hP'c : (P'.find? nc).isSome = true := by
      obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp hPc
      rw [hP.find nc c₀ hc₀]; rfl
    exact ⟨nc, nj, us, cv, mI, rP, isK, rules, rl, hc, hj, hls, hP'c, find_ext h₁ h₂ hPc hf, hrl, hi⟩

/-- **At the boundary of the fold**: from the invariant at the prefix `P` (computing at `P`) to the
invariant at the environment after an accepted segment (computing there). -/
theorem KOK.boundary {pins : List NatOpPinSet} {ds : List Declaration} {P P' : Env} {fe fe' : EnvV}
    {s : RState} (h : KOK P P fe s) (hS : StoredFactsT P) (hrun : PureRun pins ds P P')
    (hb : EnvOK s.store fe'.base P') (hv : EnvOKV s.store fe' P') (hT : HeadEnv P') (hS' : StoredFactsT P') : KOK P' P' fe' s :=
  have hx := envExt_of_run hS hrun
  KOK.kept h hx (envExt_refl hS) hx hb hv hT hT.view (envExt_refl hS')

end ConLecheX86.Link.Kept
