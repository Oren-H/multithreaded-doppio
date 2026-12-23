module

public import ConLecheX86.F2.Models.Head.UnfoldLim
public import ConLecheX86.F2.Models.Head.LazyBody
public import ConLecheX86.F2.Models.Head.ForceLink
public import ConLecheX86.F2.Models.Head.Safe
import ConLecheX86.F2.Models.LamWantedLink
import ConLeche.Verify.InferLemmas

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Link.M3c Std.WP

/-- The machine's test against the limit's word is the limit's. -/
theorem limWord_lt {lim : Option Nat} {hint : ReducibilityHint} (h : limWord lim < rankOf hint) : ∃ r, lim = some r ∧ r < hintRank hint := by
  have hw : rankOf hint < 2 ^ 64 := by
    cases hint with
    | regular h => exact Nat.mod_lt _ (by decide)
    | _ => decide
  cases lim with
  | none =>
    have h' : 2 ^ 64 - 1 < rankOf hint := h
    omega
  | some r =>
    refine ⟨r, rfl, ?_⟩
    have h' : min r (2 ^ 64 - 1) < rankOf hint := h
    have hr : r < rankOf hint := by omega
    refine Nat.lt_of_lt_of_le hr ?_
    cases hint with
    | regular h => exact Nat.mod_le _ _
    | _ => exact Nat.le_refl _

variable {P env : Env} {fe : EnvV} {eager : Bool} {k : KnotH} {C : EnvV → Bool → KnotH → WmFns} {s₀ : RState}

/-- **What is asked of `wm_core`**: where it answers for the body `t` over the first `i` arguments, applied to the others, no argument with a loose variable, its answer is the cheap normal form of that term,
or stands behind at most 4096 unfoldings more, each at a definition above the limit. -/
def CoreOK (P env : Env) (fe : EnvV) (eager : Bool) (k : KnotH) (C : EnvV → Bool → KnotH → WmFns) : Prop :=
  ∀ {s₀ : RState} {d : Nat} {lim : Option Nat} {t L : Handle} {args : List Handle} {i : Nat} {T T' : Expr} {As : List Expr}, KOKL P env fe s₀ →
    s₀.store.decodeE t = some T → LvR s₀.store env L T T' → s₀.store.decodeList args = some As → 1 ≤ i → i ≤ As.length → Good d i T' → (∀ a ∈ As, Good d 0 a) →
    (∀ a ∈ args, s₀.store.lbr a = 0) → Runs P env fe s₀ (wmCoreH (wmPc C fe eager k d lim) t L args i) (fun st o => ∀ v, o = some v → ∃ j W, j ≤ 4096 ∧
      CoreChain .verified eager env true d (FromLimit env lim) j (Expr.mkAppN (T'.instantiateList (As.take i).reverse) (As.drop i)) W ∧
      st.decodeE v = some W ∧ W.WScoped d)

/-- **What is asked of the one walk** for levels and values. -/
def LrRuns (P env : Env) (fe : EnvV) (lr : Handle → Handle → Array Handle → RM Handle) : Prop :=
  ∀ {s₀ : RState} {t L : Handle} {args : Array Handle} {T T' : Expr} {As : Array Expr}, KOKL P env fe s₀ → s₀.store.decodeE t = some T → L ≠ 0 →
    LvR s₀.store env L T T' → T.looseBVarsBounded args.size = true → ArgsDec s₀.store args As →
    Runs P env fe s₀ (lr L t args) (fun st r => st.decodeE r = some (T'.instantiateList As.toList.reverse))

/-- The table of counts changes nothing that is known. -/
def AskOK (P env : Env) (fe : EnvV) (ask : Handle → RM Bool) : Prop := ∀ {s₀ : RState} (h : Handle), KOKL P env fe s₀ → Runs P env fe s₀ (ask h) (fun _ _ => True)

/-- The lambdas consumed. -/
theorem peelTo_runs : ∀ (n : Nat) {t : Handle} {e : Nat} {T : Expr}, KOKL P env fe s₀ → s₀.store.decodeE t = some T →
    Runs P env fe s₀ (peelTo n t e) (fun st r => st = s₀.store ∧ ∃ ts B, T = lams ts B ∧ ts.length ≤ n ∧ r.2 = e + ts.length ∧ s₀.store.decodeE r.1 = some B)
  | 0, t, e, T, hs, ht => by
    unfold peelTo; exact Runs.pure' hs ⟨rfl, [], T, rfl, Nat.le_refl _, rfl, ht⟩
  | n + 1, t, e, T, hs, ht => by
    unfold peelTo
    obtain ⟨X, hX⟩ := rd_view_some ht
    have sX := rd_shape hX ht
    have hstop : Runs P env fe s₀ (pure (t, e)) (fun st (r : Handle × Nat) => st = s₀.store ∧ ∃ ts B, T = lams ts B ∧ ts.length ≤ n + 1 ∧ r.2 = e + ts.length ∧
        s₀.store.decodeE r.1 = some B) := Runs.pure' hs ⟨rfl, [], T, rfl, Nat.zero_le _, rfl, ht⟩
    refine Runs.bind_read (fun _ _ h => (Red.view_ok.mp h).2) fun v hv => ?_
    have := (Red.view_ok.mp hv).1; rw [hX] at this; cases this
    cases X with
    | lam ty b =>
      obtain ⟨TY, B, -, hB, rfl⟩ := sX
      refine (peelTo_runs n hs hB).mono fun st r _ h => ?_
      obtain ⟨h0, ts, B', rfl, hl, hr, hd⟩ := h
      exact ⟨h0, TY :: ts, B', rfl, by simp; omega, by simp [hr]; omega, hd⟩
    | _ => exact hstop

/-- The look at the body only reads. -/
theorem coreLook_runs {lim : Option Nat} {t : Handle} {T : Expr} (hs : KOKL P env fe s₀) (ht : s₀.store.decodeE t = some T) :
    Runs P env fe s₀ (coreLook fe lim t) (fun st _ => st = s₀.store) := by
  unfold coreLook
  have hp : ∀ b : Bool, Runs P env fe s₀ (pure b) (fun st _ => st = s₀.store) := fun b => Runs.pure' hs rfl
  obtain ⟨X, hX⟩ := rd_view_some ht
  refine rd_bind_view hX ?_
  cases X with
  | app f x =>
    refine rd_bind_appFn ht fun g hg => ?_
    obtain ⟨Y, hY⟩ := rd_view_some hg
    refine rd_bind_view hY ?_
    cases Y with
    | const n us =>
      refine Runs.bind_read (fun _ _ h => by cases h; rfl) fun o _ => ?_
      split <;> exact hp _
    | _ => exact hp _
  | _ => exact hp _

/-- A value's levels put in, under its lambdas. -/
def LvFn (lp : Expr → Expr) : Prop := ∀ ts B, ∃ ts' : List Expr, ts'.length = ts.length ∧ lp (lams ts B) = lams ts' (lp B)

theorem lvFn_id : LvFn id := fun ts _ => ⟨ts, rfl, rfl⟩
theorem lvFn_inst (lps : List Name) (us : List Level) : LvFn (·.instantiateLevelParams lps us) :=
  fun ts B => ⟨ts.map (·.instantiateLevelParams lps us), by simp, lams_instantiateLevelParams lps us B ts⟩

theorem lams_bound : ∀ (ts : List Expr) (B : Expr) (n : Nat), (lams ts B).looseBVarsBounded n = true → B.looseBVarsBounded (n + ts.length) = true
  | [], B, n, h => h
  | t :: ts, B, n, h => by
    have h' : (Expr.lam t (lams ts B)).looseBVarsBounded n = true := h
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h'
    have := lams_bound ts B (n + 1) h'.2
    rwa [show n + 1 + ts.length = n + (t :: ts).length by simp; omega] at this

theorem lams_scope {d : Nat} : ∀ (ts : List Expr) (B : Expr), (lams ts B).WScoped d → B.WScoped d
  | [], _, h => h
  | t :: ts, B, h => by
    have h' : (Expr.lam t (lams ts B)).WScoped d := h
    simp only [Expr.WScoped] at h'
    exact lams_scope ts B h'.2

theorem noSat_args : ∀ {xs : List Expr} {f : Expr}, NoSat (Expr.mkAppN f xs) → NoSat f ∧ ∀ x ∈ xs, NoSat x
  | [], _, h => ⟨h, fun _ hx => nomatch hx⟩
  | x :: xs, f, h => by
    obtain ⟨h1, h2⟩ := noSat_args (xs := xs) (f := .app f x) h
    exact ⟨h1.1, fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h1.2
      · exact h2 y hy⟩

theorem bounded_args {n : Nat} : ∀ {xs : List Expr} {f : Expr}, (Expr.mkAppN f xs).looseBVarsBounded n = true →
    f.looseBVarsBounded n = true ∧ ∀ x ∈ xs, x.looseBVarsBounded n = true
  | [], _, h => ⟨h, fun _ hx => nomatch hx⟩
  | x :: xs, f, h => by
    obtain ⟨h1, h2⟩ := bounded_args (xs := xs) (f := .app f x) h
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h1
    exact ⟨h1.1, fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h1.2
      · exact h2 y hy⟩

/-- **A term whose stored range is 0 has no argument with another one.** -/
theorem args_lbr {st : Store} (hwf : st.WF) {e : Handle} {E : Expr} (he : st.decodeE e = some E) (h0 : st.lbr e = 0) {args : List Handle}
    (ha : st.decodeList args = some E.getAppArgs) : ∀ a ∈ args, st.lbr a = 0 := by
  have hs : NoSat E := (noSat_iff hwf he).mp (by rw [h0]; decide)
  have hb : E.looseBVarsBounded 0 = true := bounded_of_lbr hwf he h0
  rw [← Expr.mkAppN_getApp E] at hs hb
  intro a hm
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
  have hl : E.getAppArgs.length = args.length := rd_mapM_length (show args.mapM _ = some _ from ha)
  have hd : st.decodeE args[j] = some E.getAppArgs[j] := by
    have h := argsDec_of_decEs ha
    have := h.2 j (by simpa using hj) (by simpa [hl] using hj)
    simpa using this
  have hA := List.getElem_mem (l := E.getAppArgs) (n := j) (by omega)
  have g1 := (noSat_iff hwf hd).mpr ((noSat_args hs).2 _ hA)
  rw [(lbr_spec hwf hd).2 g1]
  have g2 : (E.getAppArgs[j]).looseBVarsBounded 0 = true := (bounded_args hb).2 _ hA
  have := bounded_iff.mp g2
  omega

/-- What the unfolding of `E₂`'s side hands back. -/
def UnfAns (eager : Bool) (env : Env) (d : Nat) (lim : Option Nat) (E₂ : Expr) (st : Store) (r : Handle × Nat) : Prop :=
  ∃ j' W, j' ≤ r.2 ∧ CoreChain .verified eager env true d (FromLimit env lim) j' E₂ W ∧ st.decodeE r.1 = some W ∧ W.WScoped d

/-- **From the value's first body on.** `V'`: the value at its levels; `lp`: what puts the levels in. -/
theorem unfoldGoH_runs (hk : KnotSpec P env fe eager k) (hC : CoreOK P env fe eager k C) {d : Nat} {lim : Option Nat} {e v L b : Handle} {args : List Handle}
    {inst : Handle → Nat → RM Handle} {E B TY : Expr} {As : List Expr} {lp : Expr → Expr} (hlp : LvFn lp) (hs : KOKL P env fe s₀)
    (he : s₀.store.decodeE e = some E) (hAs : As = E.getAppArgs) (hb : s₀.store.decodeE b = some B) (ha : s₀.store.decodeList args = some As) (hne : As ≠ [])
    (hL : ∀ T, LvR s₀.store env L T (lp T)) (hc : (lp (.lam TY B)).looseBVarsBounded 0 = true) (hwE : E.WScoped d)
    (hw : (Expr.mkAppN (lp (.lam TY B)) As).WScoped d) (hbd : ∀ T n, (lp T).looseBVarsBounded n = true → T.looseBVarsBounded n = true)
    (hinst : ∀ {s : RState} {t : Handle} {T : Expr} {i : Nat}, KOKL P env fe s → s₀.store.Ext s.store → s.store.decodeE t = some T → 1 ≤ i → i ≤ As.length →
      T.looseBVarsBounded i = true → Runs P env fe s (inst t i) (fun st r => st.decodeE r = some ((lp T).instantiateList (As.take i).reverse))) :
    Runs P env fe s₀ (unfoldGoH C fe eager k d lim e v L b args inst) (UnfAns eager env d lim (Expr.mkAppN (lp (.lam TY B)) As)) := by
  have hlen : As.length = args.length := rd_mapM_length (show args.mapM _ = some _ from ha)
  have hpos : 0 < As.length := List.length_pos_iff.mpr hne
  unfold unfoldGoH
  refine Runs.bind (peelTo_runs (args.length - 1) hs hb) fun ti s₁ _ hs₁ x₁ h => ?_
  obtain ⟨t, i⟩ := ti
  obtain ⟨h0, ts, T, rfl, hl, hi, ht⟩ := h
  simp only at hi ht
  obtain ⟨ts', hl', hV⟩ := hlp (TY :: ts) T
  have hV' : lp (.lam TY (lams ts T)) = lams ts' (lp T) := hV
  have hi1 : 1 ≤ i := by omega
  have hi2 : i ≤ As.length := by omega
  have hil : ts'.length = i := by rw [hl', hi]; simp; omega
  rw [hV'] at hw hc ⊢
  have hbT : (lp T).looseBVarsBounded i = true := by have := lams_bound ts' (lp T) 0 hc; rwa [hil, Nat.zero_add] at this
  have hwV : (lams ts' (lp T)).WScoped d := by
    have := Expr.WScoped.getAppFn hw
    rw [Expr.getAppFn_mkAppN] at this
    cases ts' with
    | nil => simp at hil; omega
    | cons t' ts' => exact this
  have hwT : (lp T).WScoped d := lams_scope ts' _ hwV
  have hwA : ∀ a ∈ As, a.WScoped d := by rw [hAs]; exact Expr.WScoped.getAppArgs hwE
  have hup : Up .verified eager env true d (Expr.mkAppN ((lp T).instantiateList (As.take i).reverse) (As.drop i)) (Expr.mkAppN (lams ts' (lp T)) As) := by
    have h := (CRun.lams (mode := .verified) (eager := eager) (env := env) (c := true) (d := d) ts' (lp T) (As.take i) [] (As.drop i) (by simp [hil]; omega)).up
    simpa only [TState.term, Expr.instantiateList_nil, List.append_nil, List.take_append_drop] using h
  have hwY : (Expr.mkAppN ((lp T).instantiateList (As.take i).reverse) (As.drop i)).WScoped d :=
    Expr.WScoped.mkAppN (Expr.WScoped.instantiateList (fun x hx => hwA x (List.mem_of_mem_take (List.mem_reverse.mp hx))) 0 hwT)
      (fun x hx => hwA x (List.mem_of_mem_drop hx))
  have hx1 : s₁.store = s₀.store := h0
  have hgo : ∀ {s : RState}, KOKL P env fe s → s₀.store.Ext s.store → Runs P env fe s (do
      let v ← inst t i
      let a ← Red.mkAppRange v args.toArray i args.length
      let r ← k.whnfCore true d a
      pure (r, 0)) (UnfAns eager env d lim (Expr.mkAppN (lams ts' (lp T)) As)) := by
    intro s hs hx
    refine Runs.bind (hinst hs hx (decodeE_ext hx ht) hi1 hi2 (hbd _ _ hbT)) fun v s₂ _ hs₂ x₂ hv => ?_
    have hdec : ArgsDec s₂.store args.toArray As.toArray := argsDec_of_decEs (certs_decodeList_ext (hx.trans x₂) ha)
    refine Runs.bind (Q := fun st h => st.decodeE h = some (Expr.mkAppN ((lp T).instantiateList (As.take i).reverse) (As.drop i)))
      (fun r s' h => by
        have := Red.mkAppRange_runs _ rfl hs₂ hv hdec r s' h
        rw [show args.length = As.toArray.size by simp [hlen], mkAppRange_size] at this
        exact this) fun a s₃ _ hs₃ x₃ hda => ?_
    refine Runs.bind (df_whnfCore_runs hk true hs₃ hda hwY) fun r s₄ _ hs₄ _ ⟨W, hW, hwW, hop⟩ => ?_
    exact Runs.pure' hs₄ ⟨0, W, Nat.le_refl _, (CoreChain.done hop).up hup, hW, hwW⟩
  refine Runs.bind (coreLook_runs hs₁ (by rw [hx1]; exact ht)) fun lk s₂ _ hs₂ x₂ _ => ?_
  cases lk with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hgo hs₂ (x₁.trans x₂)
  | true =>
    simp only [↓reduceIte]
    refine Runs.bind_read (fun _ _ h => by cases h; rfl) fun n hn => ?_
    have hn' : n = s₂.store.lbr e := by cases hn; rfl
    refine Runs.bind_read (fun _ _ h => by cases h; rfl) fun nv _ => ?_
    by_cases h0v : n = 0 ∧ nv = 0
    · rw [ite_eq_left h0v]
      have h0' := h0v.1
      have x02 := x₁.trans x₂
      have hbE : E.looseBVarsBounded 0 = true := bounded_of_lbr hs₂.wf (decodeE_ext x02 he) (by rw [← hn', h0'])
      have hgA : ∀ a ∈ As, Good d 0 a := by
        intro a h
        have hg : Good d 0 (Expr.mkAppN E.getAppFn E.getAppArgs) := by rw [Expr.mkAppN_getApp]; exact ⟨hbE, hwE⟩
        exact (Good.mkAppN.mp hg).2 a (by rw [← hAs]; exact h)
      have hz : ∀ a ∈ args, s₂.store.lbr a = 0 :=
        args_lbr hs₂.wf (decodeE_ext x02 he) (by rw [← hn', h0']) (certs_decodeList_ext x02 (by rw [← hAs]; exact ha))
      have hL2 : LvR s₂.store env L T (lp T) := by
        rcases hL T with h | ⟨h, K, us, cv, v, hint, h1, h2⟩
        · exact .inl h
        · exact .inr ⟨h, K, us, cv, v, hint, decodeE_ext x02 h1, h2⟩
      refine Runs.bind (hC (d := d) (lim := lim) hs₂ (decodeE_ext x02 ht) hL2 (certs_decodeList_ext x02 ha) hi1 hi2 ⟨hbT, hwT⟩ hgA hz) fun o s₃ _ hs₃ x₃ ho => ?_
      cases o with
      | none => exact hgo hs₃ (x02.trans x₃)
      | some r =>
        obtain ⟨j, W, hj, hch, hW, hwW⟩ := ho r rfl
        exact Runs.pure' hs₃ ⟨j, W, hj, hch.up hup, hW, hwW⟩
    · rw [ite_eq_right h0v]; exact hgo hs₂ (x₁.trans x₂)

/-- The value at its levels. -/
theorem unfoldValH_runs (hk : KnotSpec P env fe eager k) (hC : CoreOK P env fe eager k C) {d : Nat} {lim : Option Nat} {e v : Handle} {args : List Handle}
    {E V : Expr} {As : List Expr} (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E) (hAs : As = E.getAppArgs) (hv : s₀.store.decodeE v = some V)
    (ha : s₀.store.decodeList args = some As) (hc : V.looseBVarsBounded 0 = true) (hwE : E.WScoped d) (hw : (Expr.mkAppN V As).WScoped d) :
    Runs P env fe s₀ (unfoldValH C fe eager k d lim e v args) (UnfAns eager env d lim (Expr.mkAppN V As)) := by
  have hplain : Runs P env fe s₀ (do
      let a ← Red.mkAppN v args
      let r ← k.whnfCore true d a
      pure (r, 0)) (UnfAns eager env d lim (Expr.mkAppN V As)) := by
    refine Runs.bind (rd_mkAppN _ hs hv ha) fun a s₁ _ hs₁ _ hda => ?_
    refine Runs.bind (df_whnfCore_runs hk true hs₁ hda hw) fun r s₂ _ hs₂ _ ⟨W, hW, hwW, hop⟩ => ?_
    exact Runs.pure' hs₂ ⟨0, W, Nat.le_refl _, .done hop, hW, hwW⟩
  unfold unfoldValH
  cases args with
  | nil => exact hplain
  | cons a0 rest =>
    obtain ⟨X, hX⟩ := rd_view_some hv
    refine rd_bind_view hX ?_
    have sX := rd_shape hX hv
    cases X with
    | lam ty b =>
      obtain ⟨TY, B, -, hB, rfl⟩ := sX
      have hne : As ≠ [] := by
        intro h
        have := rd_mapM_length (show (a0 :: rest).mapM _ = some _ from ha)
        rw [h] at this; simp at this
      refine unfoldGoH_runs (lp := id) hk hC lvFn_id hs he hAs hB ha hne (fun T => Or.inl ⟨rfl, rfl⟩) hc hwE hw (fun _ _ h => h) fun hs₁ hx ht _ hi _ => ?_
      intro r s' h
      have hdec := argsDec_of_decEs (certs_decodeList_ext hx ha)
      have := Red.instRevRange_runs hs₁ ht hdec r s' h
      simpa using this
    | _ => exact hplain

theorem rawBodyH_runs {n e : Handle} {args : List Handle} {N : Name} (hlink : ∀ {n : Handle} {c : CInfoH}, fe.base.findH s₀.store n = some c → fe.findV s₀.store n = some c)
    (hs : KOKL P env fe s₀) (hn : s₀.store.decodeN n = some N) :
    Runs P env fe s₀ (rawBodyH fe n e args) (fun st o => st = s₀.store ∧ ∀ (x b : Handle), o = some (x, b) → args ≠ [] ∧ ∃ cv TY B hint,
      env.find? N = some (.defnInfo cv (.lam TY B) hint) ∧ s₀.store.decodeE b = some B) := by
  have hno : Runs P env fe s₀ (pure none) (fun st o => st = s₀.store ∧ ∀ (x b : Handle), o = some (x, b) → args ≠ [] ∧ ∃ cv TY B hint,
      env.find? N = some (.defnInfo cv (.lam TY B) hint) ∧ s₀.store.decodeE b = some B) := Runs.pure' hs ⟨rfl, fun _ _ h => nomatch h⟩
  unfold rawBodyH
  by_cases hl : args.length = 0 ∨ 255 < args.length
  · rw [ite_eq_left hl]; exact hno
  rw [ite_eq_right hl]
  have hne : args ≠ [] := by rintro rfl; exact hl (.inl rfl)
  refine Runs.bind_read (fun _ _ h => by cases h; rfl) fun o ho => ?_
  have ho' : o = fe.base.findH s₀.store n := by cases ho; rfl
  cases o with
  | none => exact hno
  | some c =>
    cases c with
    | defnInfo cvh x hint =>
      have hf := hlink ho'.symm
      have hrec : ∃ cv X, env.find? N = some (.defnInfo cv X hint) ∧ s₀.store.decodeE x = some X := by
        have h := rd_bind_findC (g := fun o => pure o) (Q := fun _ o => match o with
          | some (.defnInfo _ x hint) => ∃ cv X, env.find? N = some (.defnInfo cv X hint) ∧ s₀.store.decodeE x = some X
          | _ => True) hs hn (fun o ho => Runs.pure' hs (by
            cases o with
            | none => trivial
            | some c =>
              obtain ⟨ci, hci, hfind⟩ := ho
              cases c with
              | defnInfo v x hint =>
                obtain ⟨cv, val, -, hx, rfl⟩ := rd_decCI hci
                exact ⟨cv, val, hfind, hx⟩
              | _ => trivial))
        have := (h (some (.defnInfo cvh x hint)) s₀ (by
          rw [bind_pure]; exact findC_ok.mpr ⟨hf.symm, rfl⟩)).2.2
        exact this
      obtain ⟨cv, X, hfind, hx⟩ := hrec
      refine Runs.bind_read (fun _ _ h => by cases h; rfl) fun b1 _ => ?_
      refine Runs.bind_read (fun _ _ h => by cases h; rfl) fun b2 _ => ?_
      refine Runs.bind_read (fun _ _ h => by cases h; rfl) fun b3 _ => ?_
      split
      · obtain ⟨Y, hY⟩ := rd_view_some hx
        refine rd_bind_view hY ?_
        have sY := rd_shape hY hx
        cases Y with
        | lam ty b =>
          obtain ⟨TY, B, -, hB, rfl⟩ := sY
          exact Runs.pure' hs ⟨rfl, fun _ _ h => by cases h; exact ⟨hne, cv, TY, B, hint, hfind, hB⟩⟩
        | _ => exact hno
      · exact hno
    | _ => exact hno

/-- **`unfold_whnf_c` is an unfolding as the loop asks for it.** `hlink`: a constant found by its link is the one the view finds. -/
theorem unfoldLimH_ok {lr : Handle → Handle → Array Handle → RM Handle} (hk : KnotSpec P env fe eager k) (henv : EnvWF env) (hC : CoreOK P env fe eager k C)
    (hlr : LrRuns P env fe lr) (hask : AskOK P env fe (C fe eager k).askRaw)
    (hlink : ∀ {σ : RState} {n : Handle} {c : CInfoH}, KOKL P env fe σ → fe.base.findH σ.store n = some c → fe.findV σ.store n = some c) :
    UnfoldOK P env fe eager (unfoldLimH C fe eager k lr) := by
  intro s₀ d lim e E hs he hw
  unfold unfoldLimH
  refine rd_bind_appFn he fun hd hhd => ?_
  obtain ⟨X, hX⟩ := rd_view_some hhd
  refine rd_bind_view hX ?_
  generalize hGv : E.getAppFn = G at hhd
  have sG := rd_shape hX hhd
  cases X with
  | const n us =>
    obtain ⟨N, US, hN, hUS, rfl⟩ := sG
    refine rd_bind_findC hs hN fun o ho => ?_
    cases o with
    | none =>
      simp only at ho
      exact Runs.pure' hs (by unfold unfoldDefinition; rw [hGv]; simp [ho])
    | some c =>
      obtain ⟨ci, hci, hfind⟩ := ho
      have hdc := rd_decCI hci
      cases c with
      | defnInfo v x hint =>
        obtain ⟨cv, val, hcv, hx, rfl⟩ := hdc
        refine Runs.bind_read (fun _ _ h => (lsLen_ok.mp h).2) fun m hm => ?_
        obtain ⟨rfl, -⟩ := rd_lsLen_eq hUS hm
        have hl := rd_mapM_length (rd_decCV hcv).2.1
        by_cases hlen : US.length = v.lps.length
        · rw [ite_eq_left hlen]
          have hlen' : US.length = cv.levelParams.length := by rw [hlen, hl]
          refine Runs.bind_read (fun _ _ h => (rd_readS_ok.mp h).2) fun args hargs => ?_
          obtain ⟨l, hl', hdl⟩ := rd_appArgsAccS he (acc := []) (As := []) rfl
          have := (rd_readS_ok.mp hargs).1; rw [hl'] at this; cases this
          rw [List.append_nil] at hdl
          have hu : unfoldDefinition env E = some (Expr.mkAppN (val.instantiateLevelParams cv.levelParams US) E.getAppArgs) := by
            unfold unfoldDefinition; rw [hGv]; simp [hfind, hlen, hl]
          have hwE₂ := unfoldDefinition_WScoped henv hu hw
          have hvc : (val.instantiateLevelParams cv.levelParams US).looseBVarsBounded 0 = true :=
            (unfoldDefinition_value_wf henv hfind US).2
          have hans : ∀ {lim' : Option Nat}, (∀ x, FromLimit env lim' x → FromLimit env lim x) → ∀ st (r : Handle × Nat),
              UnfAns eager env d lim' (Expr.mkAppN (val.instantiateLevelParams cv.levelParams US) E.getAppArgs) st r →
              ∃ j' E₂ W, j' ≤ r.2 ∧ unfoldDefinition env E = some E₂ ∧ CoreChain .verified eager env true d (FromLimit env lim) j' E₂ W ∧
                st.decodeE r.1 = some W ∧ Expr.WScoped d W := by
            rintro lim' himp st r ⟨j', W, hj, hch, hW, hwW⟩
            exact ⟨j', _, W, hj, hu, hch.imp himp, hW, hwW⟩
          have hcopy : ∀ {s : RState}, KOKL P env fe s → s₀.store.Ext s.store → Runs P env fe s (do
              let v ← constValH fe hd
              unfoldValH C fe eager k d none e v args) (fun st r => ∃ j' E₂ W, j' ≤ r.2 ∧ unfoldDefinition env E = some E₂ ∧
                CoreChain .verified eager env true d (FromLimit env lim) j' E₂ W ∧ st.decodeE r.1 = some W ∧ Expr.WScoped d W) := by
            intro s hs hx
            unfold constValH
            have hcvr : Runs P env fe s (constValAtFH fe (constValMissH fe) hd) (fun st r => ∃ cv val hint,
                env.find? N = some (.defnInfo cv val hint) ∧ st.decodeE r = some (val.instantiateLevelParams cv.levelParams US)) :=
              triple_iff_run.mp (constValAtFH_step rd_constValMiss s hd N US hs (decodeE_ext hx hhd) fun _ _ _ hf' => by
                rw [hfind] at hf'; cases hf'; exact hlen')
            refine Runs.bind hcvr fun w s₁ _ hs₁ x₁ hw₁ => ?_
            obtain ⟨cv', val', hint', hf', hw'⟩ := hw₁
            rw [hfind] at hf'; cases hf'
            exact (unfoldValH_runs hk hC hs₁ (decodeE_ext (hx.trans x₁) he) rfl hw' (certs_decodeList_ext (hx.trans x₁) hdl) hvc hw hwE₂).mono
              fun st r _ h => hans (fun x h => by obtain ⟨_, _, _, _, _, _, _, h, _⟩ := h; cases h) st r h
          have hr : Runs P env fe s₀ (unfoldConstH C fe eager k lr d lim e hd n args) (fun st r => ∃ j' E₂ W, j' ≤ r.2 ∧ unfoldDefinition env E = some E₂ ∧
                CoreChain .verified eager env true d (FromLimit env lim) j' E₂ W ∧ st.decodeE r.1 = some W ∧ Expr.WScoped d W) := by
            unfold unfoldConstH
            refine Runs.bind_read (fun _ _ h => by cases h; rfl) fun o ho => ?_
            have ho' : o = s₀.constVal.get? hd := by cases ho; rfl
            cases o with
            | some v =>
              obtain ⟨n', us', cv', val', hint', hk', -, hf, hi, -⟩ := hs.constVal hd v ho'.symm
              rw [hhd] at hk'
              simp only [Option.some.injEq, Expr.const.injEq] at hk'
              obtain ⟨rfl, rfl⟩ := hk'
              rw [hfind] at hf; cases hf
              exact (unfoldValH_runs hk hC hs he rfl hi hdl hvc hw hwE₂).mono fun st r _ h => hans (fun _ h => h) st r h
            | none =>
              refine Runs.bind (rawBodyH_runs (e := e) (args := args) (fun h => hlink hs h) hs hN) fun o s₁ _ hs₁ x₁ h => ?_
              obtain ⟨h0, hb⟩ := h
              cases o with
              | none => exact hcopy hs₁ x₁
              | some xb =>
                obtain ⟨x, b⟩ := xb
                obtain ⟨hne, cv', TY, B, hint', hf, hB⟩ := hb x b rfl
                rw [hfind] at hf; cases hf
                refine Runs.bind (hask hd hs₁) fun a s₂ _ hs₂ x₂ _ => ?_
                cases a with
                | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hcopy hs₂ (x₁.trans x₂)
                | true =>
                  simp only [↓reduceIte]
                  have x02 := x₁.trans x₂
                  have hd2 := decodeE_ext x02 hhd
                  have hd0 : hd ≠ 0 := (dec_bounds hs₂.wf hd2).1
                  have hAne : E.getAppArgs ≠ [] := by
                    intro h
                    have h2 := rd_mapM_length (show args.mapM _ = some _ from hdl)
                    rw [h] at h2; exact hne (List.length_eq_zero_iff.mp h2.symm)
                  have hL : ∀ {st : Store}, st.decodeE hd = some (.const N US) → ∀ T, LvR st env hd T (T.instantiateLevelParams cv.levelParams US) :=
                    fun h T => .inr ⟨hd0, N, US, cv, _, hint, h, hfind, hlen', rfl⟩
                  refine (unfoldGoH_runs (lp := (·.instantiateLevelParams cv.levelParams US)) hk hC (lvFn_inst _ _) hs₂ (decodeE_ext x02 he) rfl
                    (decodeE_ext x02 hB) (certs_decodeList_ext x02 hdl) hAne (hL hd2) hvc hw hwE₂
                    (fun T n h => by rwa [Expr.looseBVarsBounded_instantiateLevelParams] at h) (@fun s₃ t T i hs₃ hx ht _ hi hbT => ?_)).mono fun st r _ h => hans (fun _ h => h) st r h
                  have hdec := argsDec_of_decEs (certs_decodeList_ext (x02.trans hx) hdl)
                  have hsz : args.length = E.getAppArgs.length := (rd_mapM_length (show args.mapM _ = some _ from hdl)).symm
                  refine (hlr hs₃ ht hd0 (hL (decodeE_ext (x02.trans hx) hhd) _) (As := (E.getAppArgs.toArray.extract 0 i)) (by simpa [hsz, Nat.min_eq_left hi] using hbT)
                    ⟨by simp [hsz], fun j h1 h2 => ?_⟩).mono fun st r _ h => by simpa using h
                  have h1' : j < args.length := by simp at h1; omega
                  have h2' : j < E.getAppArgs.length := by omega
                  have := hdec.2 j (by simpa using h1') (by simpa using h2')
                  simpa using this
          exact Runs.bind hr fun r s₁ _ hs₁ _ h => Runs.pure' hs₁ h
        · rw [ite_eq_right hlen]
          exact Runs.pure' hs (by unfold unfoldDefinition; rw [hGv]; simp [hfind, hl, hlen])
      | _ =>
        simp only at hdc; rd_dest hdc
        exact Runs.pure' hs (by unfold unfoldDefinition; rw [hGv]; simp [hfind])
  | _ =>
    simp only at sG; rd_dest sG
    exact Runs.pure' hs (by unfold unfoldDefinition; rw [hGv])

/-- **The loop on the head machine is con-leche's.** -/
theorem lazyLoopW_ok {lr : EnvV → Handle → Handle → Array Handle → RM Handle} (hk : KnotSpec P env fe eager k) (henv : EnvWF env) (hpt : ConLecheX86.Link.Head.TabCtor env)
    (hC : CoreOK P env fe eager k C) (hlr : LrRuns P env fe (lr fe)) (hask : AskOK P env fe (C fe eager k).askRaw)
    (hlink : ∀ {σ : RState} {n : Handle} {c : CInfoH}, KOKL P env fe σ → fe.base.findH σ.store n = some c → fe.findV σ.store n = some c) :
    LoopOK P env fe eager (lazyLoopW C fe eager k lr) :=
  lazyLoop_ok hk henv hpt (unfoldLimH_ok hk henv hC hlr hask hlink) codedH_ok

end ConLecheX86.Link.Head
