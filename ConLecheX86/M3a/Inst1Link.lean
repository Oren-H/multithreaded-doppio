module

public import ConLecheX86.M3a.Inst1
public import ConLecheX86.M3a.WalkLinkBase
public import ConLecheX86.M3a.WalkGrowLink
public import ConLeche.Verify.Cached.OpsC

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

/-- con-leche's `instantiate1` leaves a term with no loose bvar at or above the cursor unchanged. -/
theorem instantiate1_cut {e v : Expr} {d : Nat} (h : e.bvarB ≤ d) : e.instantiate1 v d = e := by
  rw [← Expr.instantiate1P_spec]; exact Expr.instantiate1P_cut h

/-- The walk's invariant: a well-formed store, the value decodes, the memo is backed. -/
structure Inst1Inv (V : Expr) (v : Handle) (s : WS) : Prop where
  wf : s.st.WF
  hv : s.st.decodeE v = some V
  memo : MemoOK (fun K c => K.instantiate1 V c) s

theorem Inst1Inv.ext {V : Expr} {v : Handle} {s : WS} (hi : Inst1Inv V v s) {st' : Store}
    (hwf : st'.WF) (hx : Ext s.st st') : Inst1Inv V v { s with st := st' } :=
  ⟨hwf, decodeE_ext hx hi.hv, hi.memo.ext hx⟩

/-- The post of one walk step. -/
def Inst1Post (V : Expr) (v : Handle) (s : WS) (E : Expr) (d : Nat) (r : Handle) (s' : WS) : Prop :=
  Inst1Inv V v s' ∧ Kept.Grows s.st s'.st ∧ s'.st.decodeE r = some (E.instantiate1 V d)

/-- A rebuild is the input handle (no child changed) or an intern of the new node. -/
theorem WS.rebuild_cases {s : WS} {h : Handle} {orig new : NodeE} {r : Handle} {s' : WS}
    (hr : s.rebuild h orig new = some (r, s')) :
    (new = orig ∧ r = h ∧ s' = s) ∨
      ∃ st', s.st.internE new = some (r, st') ∧ s' = { s with st := st' } := by
  unfold WS.rebuild at hr
  split at hr
  · rename_i heq
    cases hr
    exact Or.inl ⟨heq, rfl, rfl⟩
  · exact Or.inr (WS.intern_eq hr)

/-- The rebuild of an `app` node from walked children. -/
theorem inst1_rebuild_app {V : Expr} {v : Handle} {s : WS} {h f a f' a' r : Handle} {s' : WS}
    {F A : Expr} {d : Nat} (hi : Inst1Inv V v s)
    (hh : s.st.decodeE h = some (.app F A)) (hf : s.st.decodeE f = some F)
    (ha : s.st.decodeE a = some A)
    (hf' : s.st.decodeE f' = some (F.instantiate1 V d)) (ha' : s.st.decodeE a' = some (A.instantiate1 V d))
    (hr : s.rebuild h (.app f a) (.app f' a') = some (r, s')) :
    Inst1Inv V v s' ∧ Kept.Grows s.st s'.st ∧
      s'.st.decodeE r = some ((Expr.app F A).instantiate1 V d) := by
  unfold WS.rebuild at hr
  split at hr
  · rename_i heq
    simp only [NodeE.app.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    cases hr
    refine ⟨hi, Kept.Grows.refl _, ?_⟩
    rw [hf] at hf'; rw [ha] at ha'
    simp only [Option.some.injEq] at hf' ha'
    simp only [Expr.instantiate1, ← hf', ← ha', hh]
  · obtain ⟨st', hin, rfl⟩ := WS.intern_eq hr
    obtain ⟨hwf', hx, hd⟩ := grows_mkApp hi.wf hf' ha' hin
    exact ⟨hi.ext hwf' hx.ext, hx, by simpa [Expr.instantiate1] using hd⟩

/-- The rebuild of a `lam` node from walked children. -/
theorem inst1_rebuild_lam {V : Expr} {v : Handle} {s : WS} {h ty b ty' b' r : Handle} {s' : WS}
    {T B : Expr} {d : Nat} (hi : Inst1Inv V v s)
    (hh : s.st.decodeE h = some (.lam T B)) (ht : s.st.decodeE ty = some T)
    (hb : s.st.decodeE b = some B)
    (ht' : s.st.decodeE ty' = some (T.instantiate1 V d))
    (hb' : s.st.decodeE b' = some (B.instantiate1 V (d + 1)))
    (hr : s.rebuild h (.lam ty b) (.lam ty' b') = some (r, s')) :
    Inst1Inv V v s' ∧ Kept.Grows s.st s'.st ∧
      s'.st.decodeE r = some ((Expr.lam T B).instantiate1 V d) := by
  rcases WS.rebuild_cases hr with ⟨heq, rfl, rfl⟩ | ⟨st', hin, rfl⟩
  · simp only [NodeE.lam.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    refine ⟨hi, Kept.Grows.refl _, ?_⟩
    rw [ht] at ht'; rw [hb] at hb'
    simp only [Option.some.injEq] at ht' hb'
    simp only [Expr.instantiate1, ← ht', ← hb', hh]
  · obtain ⟨hwf', hx, hd⟩ := grows_mkLam hi.wf ht' hb' hin
    exact ⟨hi.ext hwf' hx.ext, hx, by simpa [Expr.instantiate1] using hd⟩

/-- The rebuild of a `forallE` node from walked children. -/
theorem inst1_rebuild_forallE {V : Expr} {v : Handle} {s : WS} {h ty b ty' b' r : Handle} {s' : WS}
    {T B : Expr} {d : Nat} (hi : Inst1Inv V v s)
    (hh : s.st.decodeE h = some (.forallE T B)) (ht : s.st.decodeE ty = some T)
    (hb : s.st.decodeE b = some B)
    (ht' : s.st.decodeE ty' = some (T.instantiate1 V d))
    (hb' : s.st.decodeE b' = some (B.instantiate1 V (d + 1)))
    (hr : s.rebuild h (.forallE ty b) (.forallE ty' b') = some (r, s')) :
    Inst1Inv V v s' ∧ Kept.Grows s.st s'.st ∧
      s'.st.decodeE r = some ((Expr.forallE T B).instantiate1 V d) := by
  rcases WS.rebuild_cases hr with ⟨heq, rfl, rfl⟩ | ⟨st', hin, rfl⟩
  · simp only [NodeE.forallE.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    refine ⟨hi, Kept.Grows.refl _, ?_⟩
    rw [ht] at ht'; rw [hb] at hb'
    simp only [Option.some.injEq] at ht' hb'
    simp only [Expr.instantiate1, ← ht', ← hb', hh]
  · obtain ⟨hwf', hx, hd⟩ := grows_mkForallE hi.wf ht' hb' hin
    exact ⟨hi.ext hwf' hx.ext, hx, by simpa [Expr.instantiate1] using hd⟩

/-- The rebuild of a `letE` node from walked children. -/
theorem inst1_rebuild_letE {V : Expr} {v : Handle} {s : WS} {h ty x b ty' x' b' r : Handle}
    {s' : WS} {T X B : Expr} {d : Nat} (hi : Inst1Inv V v s)
    (hh : s.st.decodeE h = some (.letE T X B)) (ht : s.st.decodeE ty = some T)
    (hx : s.st.decodeE x = some X) (hb : s.st.decodeE b = some B)
    (ht' : s.st.decodeE ty' = some (T.instantiate1 V d))
    (hx' : s.st.decodeE x' = some (X.instantiate1 V d))
    (hb' : s.st.decodeE b' = some (B.instantiate1 V (d + 1)))
    (hr : s.rebuild h (.letE ty x b) (.letE ty' x' b') = some (r, s')) :
    Inst1Inv V v s' ∧ Kept.Grows s.st s'.st ∧
      s'.st.decodeE r = some ((Expr.letE T X B).instantiate1 V d) := by
  rcases WS.rebuild_cases hr with ⟨heq, rfl, rfl⟩ | ⟨st', hin, rfl⟩
  · simp only [NodeE.letE.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    refine ⟨hi, Kept.Grows.refl _, ?_⟩
    rw [ht] at ht'; rw [hx] at hx'; rw [hb] at hb'
    simp only [Option.some.injEq] at ht' hx' hb'
    simp only [Expr.instantiate1, ← ht', ← hx', ← hb', hh]
  · obtain ⟨hwf', hxt, hd⟩ := grows_mkLetE hi.wf ht' hx' hb' hin
    exact ⟨hi.ext hwf' hxt.ext, hxt, by simpa [Expr.instantiate1] using hd⟩

/-- The rebuild of a `proj` node from its walked child. -/
theorem inst1_rebuild_proj {V : Expr} {v : Handle} {s : WS} {h sn e e' r : Handle} {s' : WS}
    {N : Name} {i : Nat} {X : Expr} {d : Nat} (hi : Inst1Inv V v s)
    (hh : s.st.decodeE h = some (.proj N i X)) (hn : s.st.decodeN sn = some N)
    (he : s.st.decodeE e = some X)
    (he' : s.st.decodeE e' = some (X.instantiate1 V d))
    (hr : s.rebuild h (.proj sn i e) (.proj sn i e') = some (r, s')) :
    Inst1Inv V v s' ∧ Kept.Grows s.st s'.st ∧
      s'.st.decodeE r = some ((Expr.proj N i X).instantiate1 V d) := by
  rcases WS.rebuild_cases hr with ⟨heq, rfl, rfl⟩ | ⟨st', hin, rfl⟩
  · simp only [NodeE.proj.injEq, true_and] at heq
    subst heq
    refine ⟨hi, Kept.Grows.refl _, ?_⟩
    rw [he] at he'
    simp only [Option.some.injEq] at he'
    simp only [Expr.instantiate1, ← he', hh]
  · obtain ⟨hwf', hx, hd⟩ := grows_mkProj hi.wf hn he' hin
    exact ⟨hi.ext hwf' hx.ext, hx, by simpa [Expr.instantiate1] using hd⟩

/-- A leaf of the walk: the input handle, unchanged, is the answer. -/
theorem inst1_leaf {V : Expr} {v : Handle} {s : WS} {h : Handle} {E : Expr} {d : Nat}
    (hi : Inst1Inv V v s) (hd : s.st.decodeE h = some E) (hE : E.instantiate1 V d = E) :
    Inst1Post V v s E d h s :=
  ⟨hi, Kept.Grows.refl _, by rw [hE]; exact hd⟩

/-- **`inst1Go` computes `Expr.instantiate1`**, or gives up. -/
theorem inst1Go_spec {V : Expr} {v : Handle} :
    ∀ (h : Handle) (d : Nat) (s : WS) (E : Expr) (r : Handle) (s' : WS),
    Inst1Inv V v s → s.st.decodeE h = some E → inst1Go v h d s = some (r, s') →
    Inst1Post V v s E d r s' := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro d s E r s' hi hd hrun
  rw [inst1Go] at hrun
  by_cases hcut : lbrCut s.st h d = true
  · rw [if_pos hcut] at hrun
    cases hrun
    refine ⟨hi, Kept.Grows.refl _, ?_⟩
    rw [instantiate1_cut (lbrCut_bvarB hi.wf hd hcut)]; exact hd
  rw [if_neg hcut] at hrun
  cases E with
  | bvar i =>
    have hv := decodeE_bvar_inv hd
    simp only [hv] at hrun
    by_cases hid : i = d
    · rw [if_pos hid] at hrun
      cases hrun
      refine ⟨hi, Kept.Grows.refl _, ?_⟩
      simp only [Expr.instantiate1, if_pos hid]; exact hi.hv
    rw [if_neg hid] at hrun
    by_cases hdi : d < i
    · rw [if_pos hdi] at hrun
      obtain ⟨st', hin, rfl⟩ := WS.intern_eq hrun
      obtain ⟨hwf', hx, hb⟩ := grows_mkBVar hi.wf hin
      refine ⟨hi.ext hwf' hx.ext, hx, ?_⟩
      simp only [Expr.instantiate1, if_neg hid, if_pos (show i > d from hdi)]; exact hb
    · rw [if_neg hdi] at hrun
      cases hrun
      exact inst1_leaf hi hd (by simp only [Expr.instantiate1, if_neg hid,
        if_neg (show ¬ i > d from hdi)])
  | fvar idx T =>
    obtain ⟨_, ty, -, hv, -, -⟩ := decodeE_fvar_inv hd
    simp only [hv] at hrun
    cases hrun
    exact inst1_leaf hi hd (by simp only [Expr.instantiate1])
  | sort u =>
    obtain ⟨uh, hv, -, -⟩ := decodeE_sort_inv hd
    simp only [hv] at hrun
    cases hrun
    exact inst1_leaf hi hd (by simp only [Expr.instantiate1])
  | const nm us =>
    obtain ⟨nh, ush, hv, -, -, -, -⟩ := decodeE_const_inv hd
    simp only [hv] at hrun
    cases hrun
    exact inst1_leaf hi hd (by simp only [Expr.instantiate1])
  | lit l =>
    cases l with
    | natVal k =>
      have hv := decodeE_natLit_inv hd
      simp only [hv] at hrun
      cases hrun
      exact inst1_leaf hi hd (by simp only [Expr.instantiate1])
    | strVal x =>
      obtain ⟨sh, hv, -, -⟩ := decodeE_strLit_inv hd
      simp only [hv] at hrun
      cases hrun
      exact inst1_leaf hi hd (by simp only [Expr.instantiate1])
    | byteArrayVal x =>
      obtain ⟨sh, hv, -, -, -⟩ := decodeE_byteLit_inv hd
      simp only [hv] at hrun
      cases hrun
      exact inst1_leaf hi hd (by simp only [Expr.instantiate1])
  | app F A =>
    obtain ⟨f, a, hv, hfl, hal, hf, ha⟩ := decodeE_app_inv hd
    simp only [hv, dif_pos hfl, dif_pos hal] at hrun
    split at hrun
    ·
      rename_i r₀ hm
      cases hrun
      obtain ⟨K, hk, hr⟩ := hi.memo h d r hm
      rw [hd] at hk; cases hk
      exact ⟨hi, Kept.Grows.refl _, hr⟩
    ·
      split at hrun
      · cases hrun
      rename_i f' s₁ hr₁
      obtain ⟨hi₁, hx₁, hf'⟩ := ih f hfl d s F f' s₁ hi hf hr₁
      split at hrun
      · cases hrun
      rename_i a' s₂ hr₂
      obtain ⟨hi₂, hx₂, ha'⟩ := ih a hal d s₁ A a' s₂ hi₁ (decodeE_ext hx₁.ext ha) hr₂
      split at hrun
      · cases hrun
      rename_i r₃ s₃ hr₃
      have hx₁₂ := Kept.Grows.trans hx₁ hx₂
      obtain ⟨hi₃, hx₃, hr⟩ := inst1_rebuild_app hi₂ (decodeE_ext hx₁₂.ext hd) (decodeE_ext hx₁₂.ext hf)
        (decodeE_ext hx₂.ext (decodeE_ext hx₁.ext ha)) (decodeE_ext hx₂.ext hf') ha' hr₃
      cases hrun
      refine ⟨⟨hi₃.wf, hi₃.hv, hi₃.memo.record (decodeE_ext (Kept.Grows.trans hx₁₂ hx₃).ext hd) hr⟩,
        (Kept.Grows.trans hx₁₂ hx₃), hr⟩
  | lam T B =>
    obtain ⟨ty, b, hv, htl, hbl, ht, hb⟩ := decodeE_lam_inv hd
    simp only [hv, dif_pos htl, dif_pos hbl] at hrun
    split at hrun
    · rename_i r₀ hm
      cases hrun
      obtain ⟨K, hk, hr⟩ := hi.memo h d r hm
      rw [hd] at hk; cases hk
      exact ⟨hi, Kept.Grows.refl _, hr⟩
    · split at hrun
      · cases hrun
      rename_i ty' s₁ hr₁
      obtain ⟨hi₁, hx₁, ht'⟩ := ih ty htl d s T ty' s₁ hi ht hr₁
      split at hrun
      · cases hrun
      rename_i b' s₂ hr₂
      obtain ⟨hi₂, hx₂, hb'⟩ := ih b hbl (d + 1) s₁ B b' s₂ hi₁ (decodeE_ext hx₁.ext hb) hr₂
      split at hrun
      · cases hrun
      rename_i r₃ s₃ hr₃
      have hx₁₂ := Kept.Grows.trans hx₁ hx₂
      obtain ⟨hi₃, hx₃, hr⟩ := inst1_rebuild_lam hi₂ (decodeE_ext hx₁₂.ext hd) (decodeE_ext hx₁₂.ext ht)
        (decodeE_ext hx₂.ext (decodeE_ext hx₁.ext hb)) (decodeE_ext hx₂.ext ht') hb' hr₃
      cases hrun
      refine ⟨⟨hi₃.wf, hi₃.hv, hi₃.memo.record (decodeE_ext (Kept.Grows.trans hx₁₂ hx₃).ext hd) hr⟩,
        (Kept.Grows.trans hx₁₂ hx₃), hr⟩
  | forallE T B =>
    obtain ⟨ty, b, hv, htl, hbl, ht, hb⟩ := decodeE_forallE_inv hd
    simp only [hv, dif_pos htl, dif_pos hbl] at hrun
    split at hrun
    · rename_i r₀ hm
      cases hrun
      obtain ⟨K, hk, hr⟩ := hi.memo h d r hm
      rw [hd] at hk; cases hk
      exact ⟨hi, Kept.Grows.refl _, hr⟩
    · split at hrun
      · cases hrun
      rename_i ty' s₁ hr₁
      obtain ⟨hi₁, hx₁, ht'⟩ := ih ty htl d s T ty' s₁ hi ht hr₁
      split at hrun
      · cases hrun
      rename_i b' s₂ hr₂
      obtain ⟨hi₂, hx₂, hb'⟩ := ih b hbl (d + 1) s₁ B b' s₂ hi₁ (decodeE_ext hx₁.ext hb) hr₂
      split at hrun
      · cases hrun
      rename_i r₃ s₃ hr₃
      have hx₁₂ := Kept.Grows.trans hx₁ hx₂
      obtain ⟨hi₃, hx₃, hr⟩ := inst1_rebuild_forallE hi₂ (decodeE_ext hx₁₂.ext hd)
        (decodeE_ext hx₁₂.ext ht) (decodeE_ext hx₂.ext (decodeE_ext hx₁.ext hb))
        (decodeE_ext hx₂.ext ht') hb' hr₃
      cases hrun
      refine ⟨⟨hi₃.wf, hi₃.hv, hi₃.memo.record (decodeE_ext (Kept.Grows.trans hx₁₂ hx₃).ext hd) hr⟩,
        (Kept.Grows.trans hx₁₂ hx₃), hr⟩
  | letE T X B =>
    obtain ⟨ty, x, b, hv, htl, hxl, hbl, ht, hx, hb⟩ := decodeE_letE_inv hd
    simp only [hv, dif_pos htl, dif_pos hxl, dif_pos hbl] at hrun
    split at hrun
    · rename_i r₀ hm
      cases hrun
      obtain ⟨K, hk, hr⟩ := hi.memo h d r hm
      rw [hd] at hk; cases hk
      exact ⟨hi, Kept.Grows.refl _, hr⟩
    · split at hrun
      · cases hrun
      rename_i ty' s₁ hr₁
      obtain ⟨hi₁, hx₁, ht'⟩ := ih ty htl d s T ty' s₁ hi ht hr₁
      split at hrun
      · cases hrun
      rename_i x' s₂ hr₂
      obtain ⟨hi₂, hx₂, hx'⟩ := ih x hxl d s₁ X x' s₂ hi₁ (decodeE_ext hx₁.ext hx) hr₂
      split at hrun
      · cases hrun
      rename_i b' s₃ hr₃
      have hx₁₂ := Kept.Grows.trans hx₁ hx₂
      obtain ⟨hi₃, hx₃, hb'⟩ := ih b hbl (d + 1) s₂ B b' s₃ hi₂ (decodeE_ext hx₁₂.ext hb) hr₃
      split at hrun
      · cases hrun
      rename_i r₄ s₄ hr₄
      have hx₁₃ := Kept.Grows.trans hx₁₂ hx₃
      obtain ⟨hi₄, hx₄, hr⟩ := inst1_rebuild_letE hi₃ (decodeE_ext hx₁₃.ext hd)
        (decodeE_ext hx₁₃.ext ht) (decodeE_ext hx₁₃.ext hx) (decodeE_ext hx₁₃.ext hb)
        (decodeE_ext (Kept.Grows.trans hx₂ hx₃).ext ht') (decodeE_ext hx₃.ext hx') hb' hr₄
      cases hrun
      refine ⟨⟨hi₄.wf, hi₄.hv, hi₄.memo.record (decodeE_ext (Kept.Grows.trans hx₁₃ hx₄).ext hd) hr⟩,
        (Kept.Grows.trans hx₁₃ hx₄), hr⟩
  | proj N i X =>
    obtain ⟨nh, eh, hv, -, hel, hn, he⟩ := decodeE_proj_inv hd
    simp only [hv, dif_pos hel] at hrun
    split at hrun
    · rename_i r₀ hm
      cases hrun
      obtain ⟨K, hk, hr⟩ := hi.memo h d r hm
      rw [hd] at hk; cases hk
      exact ⟨hi, Kept.Grows.refl _, hr⟩
    · split at hrun
      · cases hrun
      rename_i e' s₁ hr₁
      obtain ⟨hi₁, hx₁, he'⟩ := ih eh hel d s X e' s₁ hi he hr₁
      split at hrun
      · cases hrun
      rename_i r₂ s₂ hr₂
      obtain ⟨hi₂, hx₂, hr⟩ := inst1_rebuild_proj hi₁ (decodeE_ext hx₁.ext hd) (decodeN_ext hx₁.ext hn)
        (decodeE_ext hx₁.ext he) he' hr₂
      cases hrun
      refine ⟨⟨hi₂.wf, hi₂.hv, hi₂.memo.record (decodeE_ext (Kept.Grows.trans hx₁ hx₂).ext hd) hr⟩,
        (Kept.Grows.trans hx₁ hx₂), hr⟩

theorem inst1W_spec {st st' : Store} {e v r : Handle} {E V : Expr} {d : Nat} (hwf : st.WF)
    (he : st.decodeE e = some E) (hv : st.decodeE v = some V) (hrun : inst1W st e v d = some (r, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE r = some (E.instantiate1 V d) := by
  unfold inst1W at hrun
  cases hq : inst1Go v e d { st := st } with
  | none => rw [hq] at hrun; cases hrun
  | some p =>
    obtain ⟨r₀, s⟩ := p
    rw [hq] at hrun
    cases hrun
    obtain ⟨hi, hx, hr⟩ := inst1Go_spec e d { st := st } E _ _ ⟨hwf, hv, MemoOK.empty _ _⟩ he hq
    exact ⟨hi.wf, hx, hr⟩

theorem inst1W_spec_ext {st st' : Store} {e v r : Handle} {E V : Expr} {d : Nat} (hwf : st.WF)
    (he : st.decodeE e = some E) (hv : st.decodeE v = some V) (hrun : inst1W st e v d = some (r, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE r = some (E.instantiate1 V d) :=
  have h := inst1W_spec hwf he hv hrun
  ⟨h.1, h.2.1.ext, h.2.2⟩

end ConLecheX86.Link
