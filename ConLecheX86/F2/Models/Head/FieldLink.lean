module

public import ConLecheX86.F2.Models.Head.Field
public import ConLecheX86.F2.Models.Head.FieldH
public import ConLecheX86.F2.Models.Head.LazyRest
public import ConLecheX86.F2.Models.Head.MaskUse
import ConLecheX86.M2.Mark
import ConLecheX86.F2.Models.Head.ForceLink
import ConLeche.Verify.EnvWF
public import ConLecheX86.M3c.Link.Defeq
import ConLecheX86.M3b.ProjGuardLink
import ConLecheX86.Hand.Link.ProjOneDelta
import ConLeche.Verify.InferLemmas

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche

section Pure

variable {mode : CheckMode} {eager : Bool} {env : Env} {d : Nat} {sn : Name} {k : Nat} {K : Name} {us : List Level} {cv : ConstantVal} {v : Expr}
  {hint : ReducibilityHint} {ts ps qs xs ys : List Expr} {f f' : Expr}

/-- **Every projection table's constructor is stored as a constructor.** -/
def TabCtor (env : Env) : Prop := ∀ t ∈ env.tables, ∃ cv nP nF T, env.find? t.ctor = some (.ctorInfo cv nP nF T)

/-- A structure with a definition at the head gives no field as it stands. -/
theorem reduceProj_defn (hpt : TabCtor env) {K₂ : Name} {us₂ : List Level} {zs : List Expr} {cv₂ : ConstantVal} {v₂ : Expr} {h₂ : ReducibilityHint}
    (hf : env.find? K₂ = some (.defnInfo cv₂ v₂ h₂)) (sn : Name) (i : Nat) :
    reduceProjCore mode env sn i (Expr.mkAppN (.const K₂ us₂) zs) = none := by
  rw [ConLecheX86.Hand.Link.ProjOneDelta.reduceProjCore_head (getAppFn_const K₂ us₂ zs)]
  cases he : env.findProj? sn i with
  | none => rfl
  | some entry =>
    obtain ⟨tbl, ht, -, rfl⟩ := Env.findProj?_some he
    obtain ⟨cvC, nP, nF, T, hC⟩ := hpt tbl (Env.findTable?_mem ht).1
    have hne : K₂ ≠ (tbl.entry i).ctor := fun h => by rw [show (tbl.entry i).ctor = tbl.ctor from rfl] at h; rw [← h, hf] at hC; cases hC
    simp [hne]

/-- One structure and equal arguments behind it: the two unfolded sides are one term. -/
theorem rest_same {n : Nat} (hK : env.find? K = some (.defnInfo cv v hint)) (hl : us.length = cv.levelParams.length)
    (ha : Asked mode eager env d hint (Expr.mkAppN (.const K us) (ps ++ f :: xs)) (Expr.mkAppN (.const K us) (qs ++ f :: xs)))
    (hv : v.instantiateLevelParams cv.levelParams us = lams ts (.proj sn k (.bvar 0))) (hp : ts.length = ps.length + 1)
    (hq : ts.length = qs.length + 1) (hf : whnfCore mode eager env d f true = .ok f') (hf' : reduceProjCore mode env sn k f' = none) :
    rest mode eager env d (n + 1) (Expr.mkAppN (.const K us) (ps ++ f :: xs)) (Expr.mkAppN (.const K us) (qs ++ f :: xs)) = .ok true := by
  have h1 := cheap_projFn (xs := xs) hp hf hf'
  have h2 := cheap_projFn (xs := xs) hq hf hf'
  rw [← hv] at h1 h2
  rw [ha.unfold (n := n) hK hl h1 h2]
  exact quickRest_same n _

/-- One structure that gives no field: the arguments behind it are asked, all yes: yes. -/
theorem rest_noField {n : Nat} (hK : env.find? K = some (.defnInfo cv v hint)) (hl : us.length = cv.levelParams.length)
    (ha : Asked mode eager env d hint (Expr.mkAppN (.const K us) (ps ++ f :: xs)) (Expr.mkAppN (.const K us) (qs ++ f :: ys)))
    (hv : v.instantiateLevelParams cv.levelParams us = lams ts (.proj sn k (.bvar 0))) (hp : ts.length = ps.length + 1)
    (hq : ts.length = qs.length + 1) (hf : whnfCore mode eager env d f true = .ok f') (hf' : reduceProjCore mode env sn k f' = none)
    (hW : whnfCore mode eager env d (.proj sn k f) false = .ok (.proj sn k f)) (h : Asks mode eager env d xs ys) :
    rest mode eager env d (n + 2) (Expr.mkAppN (.const K us) (ps ++ f :: xs)) (Expr.mkAppN (.const K us) (qs ++ f :: ys)) = .ok true := by
  have h1 := cheap_projFn (xs := xs) hp hf hf'
  have h2 := cheap_projFn (xs := ys) hq hf hf'
  rw [← hv] at h1 h2
  rw [ha.unfold (n := n + 1) hK hl h1 h2]
  exact Loop.run (.stuck (proj_head sn k f) (fun _ _ h => nomatch h) (proj_ne_app sn k f) hW h) (n + 1) (Nat.succ_pos n)

/-- **The kept field**, from what the loop has found: the answer of the loop, yes or no, is the answer of the new comparison (`rest_keptField` with `Asked`). -/
theorem rest_keptField_asked {n : Nat} {g g' W W' a b : Expr} (hK : env.find? K = some (.defnInfo cv v hint)) (hl : us.length = cv.levelParams.length)
    (hq' : Asked mode eager env d hint (Expr.mkAppN (.const K us) (ps ++ f :: xs)) (Expr.mkAppN (.const K us) (qs ++ g :: ys)))
    (hv : v.instantiateLevelParams cv.levelParams us = lams ts (.proj sn k (.bvar 0))) (hp : ts.length = ps.length + 1)
    (hq : ts.length = qs.length + 1) (hx : xs ≠ []) (hy : ys ≠ [])
    (hf : whnfCore mode eager env d f true = .ok f') (hf' : reduceProjCore mode env sn k f' = none)
    (hg : whnfCore mode eager env d g true = .ok g') (hg' : reduceProjCore mode env sn k g' = none)
    (hW : whnfCore mode eager env d (.proj sn k f) false = .ok W) (hW' : whnfCore mode eager env d (.proj sn k g) false = .ok W')
    (hne : ¬(W = .proj sn k f ∧ W' = .proj sn k g))
    (ha : whnfCore mode eager env d (Expr.mkAppN W xs) false = .ok a) (hb : whnfCore mode eager env d (Expr.mkAppN W' ys) false = .ok b) :
    rest mode eager env d (n + 2) (Expr.mkAppN (.const K us) (ps ++ f :: xs)) (Expr.mkAppN (.const K us) (qs ++ g :: ys)) =
      isDefEqCore mode eager env d a b := by
  have h1 := cheap_projFn (xs := xs) hp hf hf'
  have h2 := cheap_projFn (xs := ys) hq hg hg'
  rw [← hv] at h1 h2
  have ha' : whnfCore mode eager env d (Expr.mkAppN (.proj sn k f) xs) false = .ok a := (Up.of_ok hW).mkAppN xs a |>.mp ha
  have hb' : whnfCore mode eager env d (Expr.mkAppN (.proj sn k g) ys) false = .ok b := (Up.of_ok hW').mkAppN ys b |>.mp hb
  rw [hq'.unfold (n := n + 1) hK hl h1 h2]
  unfold quickRest
  by_cases he : Expr.mkAppN (.proj sn k f) xs = Expr.mkAppN (.proj sn k g) ys
  · rw [← he, quick_same]
    rw [← he, ha'] at hb'
    cases hb'
    exact (defeq_same a).symm
  · rw [quick_app (isApp_mkAppN hx) (isApp_mkAppN hy) he]
    refine rest_field hx hy ha' hb' ?_
    rintro ⟨rfl, rfl⟩
    refine hne ⟨?_, ?_⟩
    · have := answer_head ha'; rw [hW] at this; cases this; rfl
    · have := answer_head hb'; rw [hW'] at this; cases this; rfl

/-- Levels are put into the lambdas and the body apart. -/
theorem lams_instantiateLevelParams (lps : List Name) (us : List Level) (b : Expr) :
    ∀ ts : List Expr, (lams ts b).instantiateLevelParams lps us = lams (ts.map (·.instantiateLevelParams lps us)) (b.instantiateLevelParams lps us)
  | [] => rfl
  | t :: ts => by
    show (Expr.lam t (lams ts b)).instantiateLevelParams lps us = _
    simp only [Expr.instantiateLevelParams, lams_instantiateLevelParams lps us b ts]; rfl

end Pure

end ConLecheX86.Link.Head

namespace ConLecheX86.Link.M3c

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Link.Head Std.WP

variable {P env : Env} {fe : EnvV} {eager : Bool} {k : KnotH} {s₀ : RState}

/-- A term of stored range 0 is closed. -/
theorem closed_of_range {st : Store} (hwf : st.WF) {t : H} {T : Expr} (hd : st.decodeE t = some T) (h : st.lbr t = 0) : T.looseBVarsBounded 0 = true :=
  bounded_iff.mpr (by rw [← (lbr_spec hwf hd).2 (by rw [h]; decide)]; omega)

theorem bounded_mkAppN {n : Nat} : ∀ {xs : List Expr} {f : Expr}, (Expr.mkAppN f xs).looseBVarsBounded n = true →
    f.looseBVarsBounded n = true ∧ ∀ x ∈ xs, x.looseBVarsBounded n = true
  | [], _, h => ⟨h, fun _ h => nomatch h⟩
  | x :: xs, f, h => by
    obtain ⟨h1, h2⟩ := bounded_mkAppN (xs := xs) (f := .app f x) h
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h1
    exact ⟨h1.1, List.forall_mem_cons.mpr ⟨h1.2, h2⟩⟩

/-- What `projFnGo` reads: lambdas over a projection of the last variable. -/
theorem projFnGo_runs : ∀ (fuel n : Nat) {s₀ : RState} {v : H} {V : Expr}, KOKL P env fe s₀ → s₀.store.decodeE v = some V →
    Runs P env fe s₀ (projFnGo fuel n v) (fun st r => ∀ m sn i, r = some (m, sn, i) → ∃ ts SN, V = lams ts (.proj SN i (.bvar 0)) ∧
      m = n + ts.length ∧ st.decodeN sn = some SN)
  | 0, _, _, _, _, _, _ => Runs.throw'
  | fuel + 1, n, s₀, v, V, hs, hv => by
    unfold projFnGo
    obtain ⟨X, hX⟩ := rd_view_some hv
    refine rd_bind_view hX ?_
    have sX := rd_shape hX hv
    cases X with
    | lam t b =>
      obtain ⟨T, B, -, hb, rfl⟩ := sX
      refine (projFnGo_runs fuel (n + 1) hs hb).mono fun st r _ h m sn i hr => ?_
      obtain ⟨ts, SN, rfl, hm, hsn⟩ := h m sn i hr
      exact ⟨T :: ts, SN, rfl, by simp; omega, hsn⟩
    | proj sn i e =>
      obtain ⟨SN, E, hSN, hE, rfl⟩ := sX
      obtain ⟨Y, hY⟩ := rd_view_some hE
      refine rd_bind_view hY ?_
      have sY := rd_shape hY hE
      cases Y with
      | bvar j =>
        cases j with
        | zero =>
          refine Runs.pure' hs fun m sn' i' hr => ?_
          simp only [Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl, rfl⟩ := hr
          exact ⟨[], SN, by rw [show E = .bvar 0 from sY]; rfl, rfl, hSN⟩
        | succ j => exact Runs.pure' hs fun _ _ _ hr => nomatch hr
      | _ => exact Runs.pure' hs fun _ _ _ hr => nomatch hr
    | _ => exact Runs.pure' hs fun _ _ _ hr => nomatch hr

/-- What the question for one field says. -/
def FieldAns (eager : Bool) (env : Env) (d : Nat) (F : Expr) (SN : Name) (i : Nat) (st : Store) : Option (Option H) → Prop
  | none => True
  | some o => (∃ K us zs cv v h, F = Expr.mkAppN (.const K us) zs ∧ env.find? K = some (.defnInfo cv v h)) ∧
      ∃ W, Expr.WScoped d W ∧ whnfCore .verified eager env d (.proj SN i F) false = .ok W ∧
        match o with
        | none => W = .proj SN i F
        | some w => W ≠ .proj SN i F ∧ st.decodeE w = some W

/-- The question whether a structure's head is a definition reads the state and leaves it. -/
theorem rd_bind_fieldDef {β : Type} (hs : KOKL P env fe s₀) {f : H} {F : Expr} (hf : s₀.store.decodeE f = some F) {g : Bool → RM β} {Q : Store → β → Prop}
    (h : ∀ b, Runs P env fe s₀ (g b) Q) : Runs P env fe s₀ (projFieldDefH fe f >>= g) Q := by
  unfold projFieldDefH
  simp only [bind_assoc]
  refine rd_bind_appFn hf fun hd hhd => ?_
  obtain ⟨X, hX⟩ := rd_view_some hhd
  refine rd_bind_view hX ?_
  have sX := rd_shape hX hhd
  cases X with
  | const n us =>
    obtain ⟨N, US, hN, -, -⟩ := sX
    simp only [bind_assoc]
    refine Runs.bind_read (fun _ _ h => by cases h; rfl) fun st _ => ?_
    by_cases hdn : st.store.declOf n = 0
    · simp only [hdn, ↓reduceIte, pure_bind]; exact h _
    simp only [hdn, ↓reduceIte, bind_assoc]
    refine rd_bind_findC hs hN fun o _ => ?_
    cases o with
    | none => simp only [pure_bind]; exact h _
    | some c => cases c <;> (simp only [pure_bind]; exact h _)
  | _ => simp only [pure_bind]; exact h _

/-- **The field of one structure.** -/
theorem projFieldOfH_runs (hk : KnotSpec P env fe eager k) (hs : KOKL P env fe s₀) {d i : Nat} {f sn : H} {F : Expr} {SN : Name}
    (hf : s₀.store.decodeE f = some F) (hsn : s₀.store.decodeN sn = some SN) (hw : Expr.WScoped d F) :
    Runs P env fe s₀ (projFieldOfH k fe d f sn i) (FieldAns eager env d F SN i) := by
  unfold projFieldOfH
  refine rd_bind_appFn hf fun hd hhd => ?_
  obtain ⟨X, hX⟩ := rd_view_some hhd
  refine rd_bind_view hX ?_
  have sX := rd_shape hX hhd
  cases X with
  | const n us =>
    obtain ⟨N, US, hN, -, hG⟩ := sX
    refine Runs.bind_read (fun _ _ h => by cases h; rfl) fun st _ => ?_
    by_cases hdn : st.store.declOf n = 0
    · rw [ite_eq_left hdn]; exact Runs.pure' hs trivial
    rw [ite_eq_right hdn]
    refine rd_bind_findC hs hN fun o ho => ?_
    cases o with
    | none => exact Runs.pure' hs trivial
    | some c =>
      cases c with
      | defnInfo cv' v' hint' =>
        obtain ⟨ci, hci, hfind⟩ := ho
        obtain ⟨cv, val, -, -, rfl⟩ := rd_decCI hci
        have hF : F = Expr.mkAppN (.const N US) F.getAppArgs := by rw [← hG]; exact (Expr.mkAppN_getApp F).symm
        refine Runs.bind (runs_of_step (certs_mkProj hs hsn hf)) fun p s₁ _ hs₁ x₁ hp => ?_
        have hwp : Expr.WScoped d (.proj SN i F) := by simpa [Expr.WScoped] using hw
        refine Runs.bind (df_whnfCore_runs hk false hs₁ hp hwp) fun w s₂ _ hs₂ x₂ ⟨W, hW, hwW, hop⟩ => ?_
        refine Runs.pure' hs₂ ⟨⟨N, US, F.getAppArgs, cv, val, _, hF, hfind⟩, W, hwW, hop, ?_⟩
        have hp₂ := decodeE_ext x₂ hp
        by_cases hwp' : w = p
        · subst hwp'
          simp only [↓reduceIte]
          rw [hW] at hp₂; exact Option.some.inj hp₂
        · simp only [hwp', ↓reduceIte]
          refine ⟨fun hWp => hwp' ?_, hW⟩
          rw [hWp] at hW
          exact decodeE_inj hs₂.wf hW hp₂
      | _ => exact Runs.pure' hs trivial
  | _ => exact Runs.pure' hs trivial

/-- The arguments behind the two fields. -/
theorem mkApp2H_runs : ∀ (xs ys : List H) {s₀ : RState} {p q : H} {W W' : Expr} {XS YS : List Expr}, KOKL P env fe s₀ →
    s₀.store.decodeE p = some W → s₀.store.decodeE q = some W' → s₀.store.decodeList xs = some XS → s₀.store.decodeList ys = some YS →
    xs.length = ys.length →
    Runs P env fe s₀ (mkApp2H p q (xs.zip ys)) (fun st r => st.decodeE r.1 = some (Expr.mkAppN W XS) ∧ st.decodeE r.2 = some (Expr.mkAppN W' YS))
  | [], [], s₀, p, q, W, W', XS, YS, hs, hp, hq, hx, hy, _ => by
    simp only [Store.decodeList, List.mapM_nil, pure, Option.some.injEq] at hx hy
    subst hx; subst hy
    exact Runs.pure' hs ⟨hp, hq⟩
  | x :: xs, y :: ys, s₀, p, q, W, W', XS, YS, hs, hp, hq, hx, hy, hl => by
    unfold Store.decodeList at hx hy
    obtain ⟨X, XS', hX, hXS, rfl⟩ := certs_mapM_cons hx
    obtain ⟨Y, YS', hY, hYS, rfl⟩ := certs_mapM_cons hy
    simp only [List.zip_cons_cons, mkApp2H]
    refine Runs.bind (rd_redMkApp hs hp hX) fun p' s₁ _ hs₁ x₁ hp' => ?_
    refine Runs.bind (rd_redMkApp hs₁ (decodeE_ext x₁ hq) (decodeE_ext x₁ hY)) fun q' s₂ _ hs₂ x₂ hq' => ?_
    have x₁₂ := x₁.trans x₂
    exact mkApp2H_runs xs ys (W := W.app X) (W' := W'.app Y) (XS := XS') (YS := YS') hs₂ (decodeE_ext x₂ hp') hq'
      (certs_decodeList_ext x₁₂ hXS) (certs_decodeList_ext x₁₂ hYS) (by simpa using hl)
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, hl => by simp at hl

/-- **The comparison goes on with the two fields**: both applications have their answers of `whnfCore`, and the result is the comparison of these two. -/
theorem projFieldTwoH_runs (hk : KnotSpec P env fe eager k) {d : Nat} {xs ys : List H} {w w' : H} {W W' : Expr} {XS YS : List Expr} (hs : KOKL P env fe s₀)
    (hw : s₀.store.decodeE w = some W) (hw' : s₀.store.decodeE w' = some W') (hx : s₀.store.decodeList xs = some XS)
    (hy : s₀.store.decodeList ys = some YS) (hl : xs.length = ys.length) (hwW : Expr.WScoped d W) (hwW' : Expr.WScoped d W')
    (hwX : ∀ x ∈ XS, Expr.WScoped d x) (hwY : ∀ y ∈ YS, Expr.WScoped d y) :
    Runs P env fe s₀ (projFieldTwoH k d w w' (xs.zip ys)) (fun _ r => ∃ a b, whnfCore .verified eager env d (Expr.mkAppN W XS) false = .ok a ∧
      whnfCore .verified eager env d (Expr.mkAppN W' YS) false = .ok b ∧ isDefEqCore .verified eager env d a b = .ok r) := by
  unfold projFieldTwoH
  refine Runs.bind (mkApp2H_runs xs ys hs hw hw' hx hy hl) fun pq s₁ _ hs₁ _ hpq => ?_
  obtain ⟨p, q⟩ := pq
  obtain ⟨hp, hq⟩ := hpq
  refine Runs.bind (df_whnfCore_runs hk false hs₁ hp (Expr.WScoped.mkAppN hwW hwX)) fun a s₂ _ hs₂ x₂ ⟨A, hA, hwA, ha⟩ => ?_
  refine Runs.bind (df_whnfCore_runs hk false hs₂ (decodeE_ext x₂ hq) (Expr.WScoped.mkAppN hwW' hwY)) fun b s₃ _ hs₃ x₃ ⟨B, hB, hwB, hb⟩ => ?_
  have hA₃ := decodeE_ext x₃ hA
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    rw [hB] at hA₃; cases hA₃
    exact Runs.pure' hs₃ ⟨_, _, ha, hb, defeq_same _⟩
  · simp only [hab, ↓reduceIte]
    exact (hk.defeq_runs hs₃ hA₃ hB hwA hwB).mono fun _ r _ h => ⟨_, _, ha, hb, h⟩

/-- **The arguments that differ are asked**: all yes. -/
theorem askPairsH_runs (hk : KnotSpec P env fe eager k) {d : Nat} : ∀ (xs ys : List H) {s₀ : RState} {XS YS : List Expr}, KOKL P env fe s₀ →
    s₀.store.decodeList xs = some XS → s₀.store.decodeList ys = some YS → xs.length = ys.length →
    (∀ x ∈ XS, Expr.WScoped d x) → (∀ y ∈ YS, Expr.WScoped d y) →
    Runs P env fe s₀ (askPairsH k d (xs.zip ys)) (fun _ r => r = true → Asks .verified eager env d XS YS)
  | [], [], s₀, XS, YS, hs, hx, hy, _, _, _ => by
    simp only [Store.decodeList, List.mapM_nil, pure, Option.some.injEq] at hx hy
    subst hx; subst hy
    exact Runs.pure' hs fun _ => .nil
  | x :: xs, y :: ys, s₀, XS, YS, hs, hx, hy, hl, hwX, hwY => by
    unfold Store.decodeList at hx hy
    obtain ⟨X, XS', hX, hXS, rfl⟩ := certs_mapM_cons hx
    obtain ⟨Y, YS', hY, hYS, rfl⟩ := certs_mapM_cons hy
    have hl' : xs.length = ys.length := by simpa using hl
    have hwX' : ∀ x ∈ XS', Expr.WScoped d x := fun x h => hwX x (by simp [h])
    have hwY' : ∀ y ∈ YS', Expr.WScoped d y := fun y h => hwY y (by simp [h])
    simp only [List.zip_cons_cons, askPairsH]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      rw [hX] at hY; cases hY
      exact (askPairsH_runs hk xs ys hs hXS hYS hl' hwX' hwY').mono fun _ r _ h hr => .cons (.same _) (h hr)
    · simp only [hxy, ↓reduceIte]
      refine Runs.bind (hk.defeq_runs hs hX hY (hwX X (by simp)) (hwY Y (by simp))) fun b s₁ _ hs₁ x₁ hb => ?_
      cases b with
      | false => exact Runs.pure' hs₁ fun h => nomatch h
      | true =>
        exact (askPairsH_runs hk xs ys hs₁ (certs_decodeList_ext x₁ hXS) (certs_decodeList_ext x₁ hYS) hl' hwX' hwY').mono
          fun _ r _ h hr => .cons (.yes hb) (h hr)
  | [], _ :: _, _, _, _, _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, _, _, _, _, hl, _, _ => by simp at hl

/-! ## One field on both sides: the arguments that its mask names -/

/-- What a walk that has come to its end leaves, wherever the overlay is empty: a right row. -/
def WalkOK (P : Env) (fe : EnvV) : Prop := ∀ {s : RState} {w m d : Nat} {W : Expr}, EnvWF P → KOKL P P fe s → fe.ovl = [] → s.store.decodeE w = some W → s.store.lbr w = 0 →
  Expr.WScoped d W → m ≤ 16 → Runs P P fe s (maskWalkH fe w m) (fun _ r => r.1 = true → MaskRow P W m r.2.row)

/-- What the link of the two fields asks of the environment and of the walk. -/
def FieldOK (P env : Env) (fe : EnvV) : Prop := ConLecheX86.Link.Head.TabCtor env ∧ WalkOK P fe

/-- The `j`th argument, of any number. -/
def argOf (XS : List Expr) (j : Nat) : Expr := XS.getD j (.sort .zero)

theorem argOf_range (XS : List Expr) : (List.range XS.length).map (argOf XS) = XS := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [argOf, List.getElem_map, List.getElem_range, h2]

theorem argOf_cl {XS : List Expr} (h : ∀ x ∈ XS, x.looseBVarsBounded 0 = true) : Cl (argOf XS) := fun j => by
  unfold argOf
  rw [List.getD_eq_getElem?_getD]
  cases hj : XS[j]? with
  | none => rfl
  | some x => exact h x (List.mem_of_getElem? hj)

theorem mapM_get {α β : Type} {f : α → Option β} : ∀ {as : List α} {bs : List β}, as.mapM f = some bs → ∀ {i : Nat} {a : α}, as[i]? = some a →
    ∃ b, f a = some b ∧ bs[i]? = some b
  | [], _, _, _, _, hi => by simp at hi
  | a₀ :: as, bs, h, i, a, hi => by
    obtain ⟨b, bs', h1, h2, rfl⟩ := certs_mapM_cons h
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨b, h1, rfl⟩
    | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact mapM_get h2 hi

theorem askRowH_runs (hk : KnotSpec P env fe eager k) {d : Nat} {xs ys : List H} {XS YS : List Expr} (hl : xs.length = ys.length)
    (hwX : ∀ x ∈ XS, Expr.WScoped d x) (hwY : ∀ y ∈ YS, Expr.WScoped d y) : ∀ (row : List Nat) {s₀ : RState}, KOKL P env fe s₀ →
    s₀.store.decodeList xs = some XS → s₀.store.decodeList ys = some YS →
    Runs P env fe s₀ (askRowH k d (xs.zip ys) row) (fun _ r => r = true → ∀ j ∈ row, E .verified eager env d (argOf XS j) (argOf YS j))
  | [], _, hs, _, _ => Runs.pure' hs fun _ _ h => nomatch h
  | j :: row, s₀, hs, hx, hy => by
    unfold askRowH
    cases hj : (xs.zip ys)[j]? with
    | none => exact Runs.throw'
    | some xy =>
      obtain ⟨x, y⟩ := xy
      dsimp only
      obtain ⟨hxj, hyj⟩ := List.getElem?_zip_eq_some.mp hj
      obtain ⟨X, hX, hXj⟩ := mapM_get (show xs.mapM s₀.store.decodeE = some XS from hx) hxj
      obtain ⟨Y, hY, hYj⟩ := mapM_get (show ys.mapM s₀.store.decodeE = some YS from hy) hyj
      have eX : argOf XS j = X := by simp [argOf, List.getD_eq_getElem?_getD, hXj]
      have eY : argOf YS j = Y := by simp [argOf, List.getD_eq_getElem?_getD, hYj]
      by_cases hxy : x = y
      · subst hxy
        rw [ite_eq_left rfl]
        rw [hX] at hY; cases hY
        refine (askRowH_runs hk hl hwX hwY row hs hx hy).mono fun _ r _ h hr i hi => ?_
        rcases List.mem_cons.mp hi with rfl | hi
        · rw [eX, eY]; exact defeq_same _
        · exact h hr i hi
      · rw [ite_eq_right hxy]
        refine Runs.bind (hk.defeq_runs hs hX hY (hwX X (List.mem_of_getElem? hXj)) (hwY Y (List.mem_of_getElem? hYj))) fun b s₁ _ hs₁ x₁ hb => ?_
        cases b with
        | false => exact Runs.pure' hs₁ fun h => nomatch h
        | true =>
          refine (askRowH_runs hk hl hwX hwY row hs₁ (certs_decodeList_ext x₁ hx) (certs_decodeList_ext x₁ hy)).mono fun _ r _ h hr i hi => ?_
          rcases List.mem_cons.mp hi with rfl | hi
          · rw [eX, eY]; exact hb
          · exact h hr i hi

/-- **One field on both sides**: the answer is that of the comparison of the two applications, by the row or by themselves. -/
theorem projFieldMaskH_runs (hk : KnotSpec P env fe eager k) (henv : EnvWF env) (hwalk : WalkOK P fe) {d : Nat} {xs ys : List H} {w : H} {W : Expr} {XS YS : List Expr}
    (hs : KOKL P env fe s₀) (hw : s₀.store.decodeE w = some W) (hx : s₀.store.decodeList xs = some XS)
    (hy : s₀.store.decodeList ys = some YS) (hl : xs.length = ys.length) (hm1 : 1 ≤ xs.length) (hm : xs.length ≤ 16) (hwW : Expr.WScoped d W)
    (hwX : ∀ x ∈ XS, Expr.WScoped d x) (hwY : ∀ y ∈ YS, Expr.WScoped d y) (hcX : ∀ x ∈ XS, x.looseBVarsBounded 0 = true)
    (hcY : ∀ y ∈ YS, y.looseBVarsBounded 0 = true) :
    Runs P env fe s₀ (projFieldMaskH k fe eager d w (xs.zip ys)) (fun _ r => ∃ a b, whnfCore .verified eager env d (Expr.mkAppN W XS) false = .ok a ∧
      whnfCore .verified eager env d (Expr.mkAppN W YS) false = .ok b ∧ isDefEqCore .verified eager env d a b = .ok r) := by
  unfold projFieldMaskH
  by_cases he : (eager || !fe.ovl.isEmpty) = true
  · rw [ite_eq_left he]
    exact projFieldTwoH_runs hk hs hw hw hx hy hl hwW hwW hwX hwY
  rw [ite_eq_right he]
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_true'] at he
  obtain ⟨rfl, hov⟩ := he
  have hov : fe.ovl = [] := by simpa using hov
  have hP := Kept.view_env_of_nil hov hs.base hs.view
  subst hP
  have hzl : (xs.zip ys).length = xs.length := by simp [hl]
  have hXl : XS.length = xs.length := rd_mapM_length (show xs.mapM _ = some _ from hx)
  have hYl : YS.length = xs.length := (rd_mapM_length (show ys.mapM _ = some _ from hy)).trans hl.symm
  rw [hzl]
  refine Runs.bind (projMaskH_runs henv hwW hs hw hm1 hm fun s h1 h2 h3 => hwalk henv h1 hov (by rw [h2]; exact hw) (by rw [h2]; exact h3) hwW hm) fun x s₁ _ hs₁ x₁ hx₁ => ?_
  have hx' := certs_decodeList_ext x₁ hx
  have hy' := certs_decodeList_ext x₁ hy
  cases hrow : rowR x with
  | none => exact projFieldTwoH_runs hk hs₁ (decodeE_ext x₁ hw) (decodeE_ext x₁ hw) hx' hy' hl hwW hwW hwX hwY
  | some row =>
    refine Runs.bind (askRowH_runs hk hl hwX hwY row hs₁ hx' hy') fun b s₂ _ hs₂ x₂ hb => ?_
    cases b with
    | false =>
      exact projFieldTwoH_runs hk hs₂ (decodeE_ext x₂ (decodeE_ext x₁ hw)) (decodeE_ext x₂ (decodeE_ext x₁ hw)) (certs_decodeList_ext x₂ hx')
        (certs_decodeList_ext x₂ hy') hl hwW hwW hwX hwY
    | true =>
      refine Runs.pure' hs₂ ?_
      obtain ⟨t, h1, h2⟩ := maskRow_red (d := d) henv hs.tabP (hx₁ row hrow) hwW
      have := mask_yes (ctorsOK henv hs.tabP) hwW h1 h2 (argOf_cl hcX) (argOf_cl hcY) (hb rfl)
      rw [show List.range xs.length = List.range XS.length by rw [hXl], argOf_range] at this
      rw [show List.range XS.length = List.range YS.length by rw [hXl, hYl], argOf_range] at this
      exact this

/-- The arguments of an application as handles. -/
theorem appArgs_split {st : Store} {as : List H} {A : Expr} (h : st.decodeList as = some A.getAppArgs) {n : Nat} {f : H} {xs : List H}
    (hd : as.drop n = f :: xs) : ∃ PS F XS, A.getAppArgs = PS ++ F :: XS ∧ PS.length = n ∧ st.decodeE f = some F ∧ st.decodeList xs = some XS := by
  have hdr := certs_mapM_drop n (show as.mapM st.decodeE = some _ from h)
  rw [hd] at hdr
  obtain ⟨F, XS, hF, hXS, he⟩ := certs_mapM_cons hdr
  have hlen : n < as.length := by
    have := congrArg List.length hd; simp only [List.length_drop, List.length_cons] at this; omega
  have hl := rd_mapM_length (show as.mapM st.decodeE = some _ from h)
  exact ⟨A.getAppArgs.take n, F, XS, by rw [← he, List.take_append_drop], by simp; omega, hF, hXS⟩

/-- **`proj_field`: where it answers, its answer is the loop's**, yes and no. -/
theorem projFieldH_runs (hk : KnotSpec P env fe eager k) (henv : EnvWF env) (hwalk : WalkOK P fe) (hpt : ConLecheX86.Link.Head.TabCtor env) {d : Nat} {a b v : H} {A B V : Expr} {K : Name} {us : List Level}
    {cv : ConstantVal} {hint : ReducibilityHint} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A) (hb : s₀.store.decodeE b = some B)
    (hv : s₀.store.decodeE v = some V) (hvl : ∃ t c, V = .lam t c) (hwA : Expr.WScoped d A) (hwB : Expr.WScoped d B) (hA : A.getAppFn = .const K us)
    (hK : env.find? K = some (.defnInfo cv V hint)) (hl : us.length = cv.levelParams.length)
    (hq0 : Asked .verified eager env d hint A B) :
    Runs P env fe s₀ (projFieldH k fe eager d a b v) (fun _ r => ∀ x, r = some x → ∀ n, rest .verified eager env d (n + 2) A B = .ok x) := by
  have hno : ∀ {s : RState} (_ : KOKL P env fe s),
      Runs P env fe s (pure none) (fun _ r => ∀ x, r = some x → ∀ n, rest .verified eager env d (n + 2) A B = .ok x) :=
    fun hs => Runs.pure' hs fun _ h => nomatch h
  unfold projFieldH projFnH
  refine Runs.bind (projFnGo_runs _ _ hs hv) fun o s₁ _ hs₁ x₁ ho => ?_
  cases o with
  | none => exact hno hs₁
  | some nsi =>
    obtain ⟨n, sn, i⟩ := nsi
    obtain ⟨ts, SN, rfl, hn, hsn⟩ := ho n sn i rfl
    have hts : ts ≠ [] := by rintro rfl; obtain ⟨t, c, h⟩ := hvl; exact nomatch h
    have hn1 : ts.length = (n - 1) + 1 := by have := List.length_pos_iff.mpr hts; omega
    have ha₁ := decodeE_ext x₁ ha
    have hb₁ := decodeE_ext x₁ hb
    refine rd_bind_appFn ha₁ fun ga hga => ?_
    refine rd_bind_appFn hb₁ fun gb hgb => ?_
    refine Runs.bind_read (fun _ _ h => (rd_readS_ok.mp h).2) fun as has => ?_
    refine Runs.bind_read (fun _ _ h => (rd_readS_ok.mp h).2) fun bs hbs => ?_
    obtain ⟨as', has', hAs⟩ := rd_appArgsAccS ha₁ (acc := []) (As := []) rfl
    obtain ⟨bs', hbs', hBs⟩ := rd_appArgsAccS hb₁ (acc := []) (As := []) rfl
    have := (rd_readS_ok.mp has).1; rw [has'] at this; cases this
    have := (rd_readS_ok.mp hbs).1; rw [hbs'] at this; cases this
    rw [List.append_nil] at hAs hBs
    by_cases hc : ga = gb ∧ as.length = bs.length ∧ n < as.length ∧ as.length ≤ n + 16
    · rw [ite_eq_left hc]
      obtain ⟨rfl, hlen, hnl, hn16⟩ := hc
      refine Runs.bind_read (fun _ _ h => by cases h; rfl) fun la hla => ?_
      cases hla
      by_cases hra : s₁.store.lbr a ≠ 0
      · rw [ite_eq_left hra]; exact hno hs₁
      rw [ite_eq_right hra]
      refine Runs.bind_read (fun _ _ h => by cases h; rfl) fun lb hlb => ?_
      cases hlb
      by_cases hrb : s₁.store.lbr b ≠ 0
      · rw [ite_eq_left hrb]; exact hno hs₁
      rw [ite_eq_right hrb]
      have hcA := closed_of_range hs₁.wf ha₁ (by omega)
      have hcB := closed_of_range hs₁.wf hb₁ (by omega)
      have hB : B.getAppFn = .const K us := by rw [hA] at hga; rw [hga] at hgb; exact (Option.some.inj hgb).symm
      cases hda : as.drop (n - 1) with
      | nil => exact hno hs₁
      | cons f xs =>
        cases hdb : bs.drop (n - 1) with
        | nil => exact hno hs₁
        | cons g ys =>
          obtain ⟨PS, F, XS, hAA, hPS, hF, hXS⟩ := appArgs_split hAs hda
          obtain ⟨QS, G, YS, hBB, hQS, hG, hYS⟩ := appArgs_split hBs hdb
          have eA : A = Expr.mkAppN (.const K us) (PS ++ F :: XS) := by rw [← hAA, ← hA]; exact (Expr.mkAppN_getApp A).symm
          have eB : B = Expr.mkAppN (.const K us) (QS ++ G :: YS) := by rw [← hBB, ← hB]; exact (Expr.mkAppN_getApp B).symm
          have hwAs : ∀ x ∈ PS ++ F :: XS, Expr.WScoped d x := by rw [← hAA]; exact Expr.WScoped.getAppArgs hwA
          have hwBs : ∀ x ∈ QS ++ G :: YS, Expr.WScoped d x := by rw [← hBB]; exact Expr.WScoped.getAppArgs hwB
          have hcAs : ∀ x ∈ PS ++ F :: XS, x.looseBVarsBounded 0 = true := by rw [eA] at hcA; exact (bounded_mkAppN hcA).2
          have hcBs : ∀ x ∈ QS ++ G :: YS, x.looseBVarsBounded 0 = true := by rw [eB] at hcB; exact (bounded_mkAppN hcB).2
          have hcX : ∀ x ∈ XS, x.looseBVarsBounded 0 = true := fun x h => hcAs x (by simp [h])
          have hcY : ∀ y ∈ YS, y.looseBVarsBounded 0 = true := fun y h => hcBs y (by simp [h])
          have hwF := hwAs F (by simp)
          have hwG := hwBs G (by simp)
          have hwX : ∀ x ∈ XS, Expr.WScoped d x := fun x h => hwAs x (by simp [h])
          have hwY : ∀ y ∈ YS, Expr.WScoped d y := fun y h => hwBs y (by simp [h])
          have hxy : xs.length = ys.length := by
            have h1 := congrArg List.length hda; have h2 := congrArg List.length hdb
            simp only [List.length_drop, List.length_cons] at h1 h2; omega
          have hXl : XS.length = xs.length := rd_mapM_length (show xs.mapM _ = some _ from hXS)
          have hYl : YS.length = ys.length := rd_mapM_length (show ys.mapM _ = some _ from hYS)
          have hxn : xs.length ≠ 0 := by
            have h1 := congrArg List.length hda
            simp only [List.length_drop, List.length_cons] at h1; omega
          have hx16 : xs.length ≤ 16 := by
            have h1 := congrArg List.length hda
            simp only [List.length_drop, List.length_cons] at h1; omega
          have hX0 : XS ≠ [] := fun h => hxn (by rw [← hXl, h]; rfl)
          have hY0 : YS ≠ [] := fun h => hxn (by rw [hxy, ← hYl, h]; rfl)
          subst eA; subst eB
          have hvv := lams_instantiateLevelParams cv.levelParams us (.proj SN i (.bvar 0)) ts
          have hp : (ts.map (·.instantiateLevelParams cv.levelParams us)).length = PS.length + 1 := by rw [List.length_map]; omega
          have hq : (ts.map (·.instantiateLevelParams cv.levelParams us)).length = QS.length + 1 := by rw [List.length_map]; omega
          have hv' : (lams ts (.proj SN i (.bvar 0))).instantiateLevelParams cv.levelParams us =
              lams (ts.map (·.instantiateLevelParams cv.levelParams us)) (.proj SN i (.bvar 0)) := hvv
          have hcheap : ∀ {S : Expr}, (∃ K us zs cv v h, S = Expr.mkAppN (.const K us) zs ∧ env.find? K = some (.defnInfo cv v h)) →
              whnfCore .verified eager env d S true = .ok S ∧ reduceProjCore .verified env SN i S = none := by
            rintro _ ⟨K₂, us₂, zs, cv₂, v₂, h₂, rfl, hf₂⟩
            exact ⟨whnfCore_const zs (fun _ _ _ _ _ h => by rw [hf₂] at h; cases h), reduceProj_defn hpt hf₂ SN i⟩
          by_cases h0 : f = g ∧ xs = ys
          · simp only [h0, and_self, ↓reduceIte]; exact hno hs₁
          simp only [h0, ↓reduceIte]
          refine rd_bind_fieldDef hs₁ hG fun b => ?_
          cases b with
          | false => simp only [Bool.not_false, ↓reduceIte]; exact hno hs₁
          | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          refine Runs.bind (projFieldOfH_runs hk hs₁ hF hsn hwF) fun wf s₂ _ hs₂ x₂ hwf => ?_
          cases wf with
          | none => exact hno hs₂
          | some wf =>
            obtain ⟨hFd, W, hwW, hW, hwfW⟩ := hwf
            obtain ⟨hF1, hF2⟩ := hcheap hFd
            by_cases hfg : f = g
            · subst hfg
              rw [hF] at hG; cases hG
              simp only [↓reduceIte]
              by_cases hxe : xs = ys
              · subst hxe
                rw [hXS] at hYS; cases hYS
                simp only [↓reduceIte]
                exact Runs.pure' hs₂ fun x h n => by
                  cases h; exact rest_same (n := n + 1) hK hl hq0 hv' hp hq hF1 hF2
              · simp only [hxe, ↓reduceIte]
                cases wf with
                | none =>
                  refine Runs.bind (askPairsH_runs hk xs ys hs₂ (certs_decodeList_ext x₂ hXS) (certs_decodeList_ext x₂ hYS) hxy hwX hwY)
                    fun r s₃ _ hs₃ _ hr => ?_
                  cases r with
                  | false => exact hno hs₃
                  | true =>
                    refine Runs.pure' hs₃ fun x h n => ?_
                    cases h
                    rw [hwfW] at hW
                    exact rest_noField hK hl hq0 hv' hp hq hF1 hF2 hW (hr rfl)
                | some w =>
                  obtain ⟨hne, hdw⟩ := hwfW
                  refine Runs.bind (projFieldMaskH_runs hk henv hwalk hs₂ hdw (certs_decodeList_ext x₂ hXS) (certs_decodeList_ext x₂ hYS) hxy (by omega) hx16 hwW hwX hwY hcX hcY)
                    fun r s₃ _ hs₃ _ hr => ?_
                  refine Runs.pure' hs₃ fun x h n => ?_
                  cases h
                  obtain ⟨u, u', h1, h2, h3⟩ := hr
                  rw [rest_keptField_asked hK hl hq0 hv' hp hq hX0 hY0 hF1 hF2 hF1 hF2 hW hW (fun h => hne h.1) h1 h2]; exact h3
            · simp only [hfg, ↓reduceIte]
              cases wf with
              | none => exact hno hs₂
              | some w =>
                obtain ⟨hne, hdw⟩ := hwfW
                refine Runs.bind (projFieldOfH_runs hk hs₂ (decodeE_ext x₂ hG) (decodeN_ext x₂ hsn) hwG) fun wg s₃ _ hs₃ x₃ hwg => ?_
                cases wg with
                | none => exact hno hs₃
                | some wg =>
                  cases wg with
                  | none => exact hno hs₃
                  | some w' =>
                    obtain ⟨hGd, W', hwW', hW', hne', hdw'⟩ := hwg
                    obtain ⟨hG1, hG2⟩ := hcheap hGd
                    have x₂₃ := x₂.trans x₃
                    have htwo : Runs P env fe s₃ (if w = w' ∧ xs ≠ ys then projFieldMaskH k fe eager d w (xs.zip ys) else projFieldTwoH k d w w' (xs.zip ys))
                        (fun _ r => ∃ a b, whnfCore .verified eager env d (Expr.mkAppN W XS) false = .ok a ∧
                          whnfCore .verified eager env d (Expr.mkAppN W' YS) false = .ok b ∧ isDefEqCore .verified eager env d a b = .ok r) := by
                      split
                      · rename_i hww
                        obtain ⟨rfl, -⟩ := hww
                        have h1 := decodeE_ext x₃ hdw
                        rw [hdw'] at h1; cases h1
                        exact projFieldMaskH_runs hk henv hwalk hs₃ hdw' (certs_decodeList_ext x₂₃ hXS) (certs_decodeList_ext x₂₃ hYS) hxy (by omega) hx16 hwW hwX hwY hcX hcY
                      · exact projFieldTwoH_runs hk hs₃ (decodeE_ext x₃ hdw) hdw' (certs_decodeList_ext x₂₃ hXS) (certs_decodeList_ext x₂₃ hYS) hxy hwW hwW' hwX hwY
                    refine Runs.bind htwo fun r s₄ _ hs₄ _ hr => ?_
                    refine Runs.pure' hs₄ fun x h n => ?_
                    cases h
                    obtain ⟨u, u', h1, h2, h3⟩ := hr
                    rw [rest_keptField_asked hK hl hq0 hv' hp hq hX0 hY0 hF1 hF2 hG1 hG2 hW hW' (fun h => hne h.1) h1 h2]; exact h3
    · rw [ite_eq_right hc]; exact hno hs₁

end ConLecheX86.Link.M3c
