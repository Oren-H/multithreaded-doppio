module

public import ConLecheX86.M3a.IotaLinkShared
public import ConLecheX86.M3b.Hyp

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

variable {P env : Env} {fe : EnvV} {k : KnotH}

/-- The level answer relation in `ProjIfaceOK`'s form. -/
theorem simOL_map {st : Store} {o : Option Handle} {oL : Option Level} (h : SimOL st o oL) :
    o.map st.decodeL = oL.map some := by
  cases o <;> cases oL <;> simp_all [SimOL]

theorem formerSortLoopH_simW {wh : Nat → Expr → CheckM Expr}
    (hwh : ∀ {s₀ : RState} {d : Nat} {i : Handle} {e : Expr}, KOKL P env fe s₀ →
      s₀.store.decodeE i = some e → Expr.WScoped d e → RunsA P env fe s₀ (k.whnf d i) (SimE wh d e)) :
    ∀ (n d : Nat) (e : Handle) (eE : Expr) (s₀ : RState), KOKL P env fe s₀ →
      s₀.store.decodeE e = some eE → Expr.WScoped d eE →
      RunsA P env fe s₀ (formerSortLoopH k d n e)
        (fun st o => ∃ oL, SimOL st o oL ∧ formerSortLoop wh d n eE = .ok oL) := by
  intro n
  induction n with
  | zero =>
    intro d e eE s₀ hs he hw
    simp only [formerSortLoopH]
    refine SharedL.runs_bind (hwh hs he hw) ?_
    rintro w s₁ hs₁ hx₁ ⟨W, hW, hwW, hop⟩
    have hop' : wh d eE = .ok W := hop
    refine SharedL.runs_view_bind fun v hv => ?_
    by_cases hsv : ∃ u, v = .sort u
    · obtain ⟨u, rfl⟩ := hsv
      obtain ⟨U, rfl, hu⟩ := SharedL.decodeE_sort_of_view hs₁.wf hv hW
      refine SharedL.runs_pure hs₁ ⟨some U, hu, ?_⟩
      simp only [formerSortLoop, hop', bind, Except.bind]
      rfl
    · have hns : ∀ u, v ≠ .sort u := fun u h => hsv ⟨u, h⟩
      have hnE := SharedL.not_sort_of_view hv hns hW
      have hpure : formerSortLoop wh d 0 eE = .ok none := by
        simp only [formerSortLoop, hop', bind, Except.bind] <;> rfl
      cases v <;> first | exact absurd rfl (hns _) | exact SharedL.runs_pure hs₁ ⟨none, trivial, hpure⟩
  | succ n ih =>
    intro d e eE s₀ hs he hw
    simp only [formerSortLoopH]
    refine SharedL.runs_bind (hwh hs he hw) ?_
    rintro w s₁ hs₁ hx₁ ⟨W, hW, hwW, hop⟩
    have hop' : wh d eE = .ok W := hop
    refine SharedL.runs_view_bind fun v hv => ?_
    by_cases hfv : ∃ t b, v = .forallE t b
    · obtain ⟨t, b, rfl⟩ := hfv
      obtain ⟨T, B, rfl, hT, hB⟩ := SharedL.decodeE_forallE_of_view hs₁.wf hv hW
      refine SharedL.runs_bind (SharedL.mkFVar_runs (i := d) hs₁ hT) fun fv s₂ hs₂ hx₂ hfv => ?_
      refine SharedL.runs_bind (SharedL.inst1_runs hs₂ (decodeE_ext hx₂ hB) hfv) ?_
      intro b' s₃ hs₃ hx₃ hb'
      refine SharedL.runs_mono (ih (d + 1) b' _ s₃ hs₃ hb' (SharedL.wsc_open hwW)) ?_
      rintro st o - ⟨oL, hsim, hl⟩
      refine ⟨oL, hsim, ?_⟩
      simp only [formerSortLoop, hop', bind, Except.bind]
      exact hl
    · have hnf : ∀ t b, v ≠ .forallE t b := fun t b h => hfv ⟨t, b, h⟩
      have hnE := SharedL.not_forallE_of_view hv hnf hW
      have hpure : formerSortLoop wh d (n + 1) eE = .ok none := by
        simp only [formerSortLoop, hop', bind, Except.bind] <;> rfl
      cases v <;> first | exact absurd rfl (hnf _ _) | exact SharedL.runs_pure hs₁ ⟨none, trivial, hpure⟩

theorem formerSortLoopH_runs : ∀ {k : KnotH} {r : CoreFns}, RecSpec P env fe k r →
    ∀ {s₀ : RState} {d n : Nat} {e : H} {E : Expr}, KOKL P env fe s₀ → s₀.store.decodeE e = some E →
    Expr.WScoped d E →
    Runs P env fe s₀ (formerSortLoopH k d n e)
      (fun st o => ∃ O, formerSortLoop r.whnf d n E = .ok O ∧ o.map st.decodeL = O.map some) := by
  intro k r hk s₀ d n e E hs he hw x s' hx
  have hwh : ∀ {s₀ : RState} {d : Nat} {i : Handle} {e : Expr}, KOKL P env fe s₀ →
      s₀.store.decodeE i = some e → Expr.WScoped d e →
      RunsA P env fe s₀ (k.whnf d i) (SimE r.whnf d e) :=
    fun hs hd hw => hk.whnf _ _ _ _ hs hd hw
  obtain ⟨h1, h2, oL, hsim, hl⟩ := formerSortLoopH_simW hwh n d e E s₀ hs he hw x s' hx
  exact ⟨h1, h2, oL, hl, simOL_map hsim⟩

theorem formerResSortH_runs : ∀ {s₀ : RState} {t : H} {T : Expr}, KOKL P env fe s₀ →
    s₀.store.decodeE t = some T →
    Runs P env fe s₀ (formerResSortH t) (fun st o => o.map st.decodeL = (formerResSort T).map some) := by
  intro s₀ t T hs ht x s' hx
  obtain ⟨h1, h2, h3⟩ := formerResSortH_sim hs ht x s' hx
  exact ⟨h1, h2, simOL_map h3⟩

end ConLecheX86.Link
