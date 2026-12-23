module

public import ConLecheX86.M3k.Spec
public import ConLecheX86.M2.ResOK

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
  refine ⟨fun sl k v hk => ?_, fun a b r hk => ?_⟩
  · obtain ⟨a, b, hda, hdb, hra, hop⟩ := hm.slot sl k v hk
    refine ⟨a, b, hda, hdb, res_ext hP hra, fun d hd => ?_⟩
    rw [slot_op_ext h₂ eager sl hra d, ← slot_op_ext h₁ eager sl hra d]
    exact hop d hd
  · obtain ⟨ea, eb, hda, hdb, hra, hrb, hop⟩ := hm.defeq a b r hk
    refine ⟨ea, eb, hda, hdb, res_ext hP hra, res_ext hP hrb, fun d hda' hdb' => ?_⟩
    rw [defeq_ext h₂ eager hra hrb d, ← defeq_ext h₁ eager hra hrb d]
    exact hop d hda' hdb'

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
    (hb : EnvOK s.store fe'.base P') (hv : EnvOKV s.store fe' env') (hT : HeadEnv P') (hT' : ViewEnv P' env') :
    KOK P' env' fe' s := by
  refine ⟨h.wf, hb, hv, ResOK.ext h.res hP, MemoSetOK.kept h.plain hP h₁ h₂, MemoSetOK.kept h.eagerM hP h₁ h₂,
    fun k i hk => ?_, fun k i hk => ?_, fun c j ls i hk => ?_, h.lsimp, h.lnz, h.eqv, h.inst, hT, hT'⟩
  · obtain ⟨n, us, ci, hd, hres, hf, hi⟩ := h.constTy k i hk
    have hn : (P.find? n).isSome = true := by
      simp only [ResT, resolves] at hres; exact hres
    exact ⟨n, us, ci, hd, res_ext hP hres, find_ext h₁ h₂ hn hf, hi⟩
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
    (hb : EnvOK s.store fe'.base P') (hv : EnvOKV s.store fe' P') (hT : HeadEnv P') : KOK P' P' fe' s :=
  have hx := envExt_of_run hS hrun
  KOK.kept h hx (envExt_refl hS) hx hb hv hT hT.view

end ConLecheX86.Link.Kept
