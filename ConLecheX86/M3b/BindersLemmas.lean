-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
module

public import ConLecheX86.M3b.Hyp
public import ConLeche.Verify.BinderLoop
public import ConLeche.Verify.InferLeaves

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

variable {P env : Env} {fe : EnvV} {k : KnotH} {r : CoreFns}

/-! ## Decodes of handle lists survive store growth -/

theorem map_decodeL_ext {st st' : Store} (hx : st.Ext st') :
    ∀ {l : List H} {L : List Level}, l.map st.decodeL = L.map some → l.map st'.decodeL = L.map some
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l, A :: L, h => by
    simp only [List.map_cons, List.cons.injEq] at h ⊢
    exact ⟨decodeL_ext hx h.1, map_decodeL_ext hx h.2⟩

/-! ## Reading a node off its decode -/

theorem decodeE_view_forallE {st : Store} (hwf : st.WF) {t ty body : H} {T : Expr}
    (ht : st.decodeE t = some T) (hv : st.viewE? t = some (.forallE ty body)) :
    ∃ TY BODY, T = .forallE TY BODY ∧ st.decodeE ty = some TY ∧ st.decodeE body = some BODY := by
  have hd := decodeE_of_view hwf hv
  simp only at hd
  rw [ht] at hd
  obtain ⟨x, y, hx, hy, he⟩ := opt2_eq_some.mp hd.symm
  exact ⟨x, y, he.symm, hx, hy⟩

theorem decodeE_view_lam {st : Store} (hwf : st.WF) {t ty body : H} {T : Expr}
    (ht : st.decodeE t = some T) (hv : st.viewE? t = some (.lam ty body)) :
    ∃ TY BODY, T = .lam TY BODY ∧ st.decodeE ty = some TY ∧ st.decodeE body = some BODY := by
  have hd := decodeE_of_view hwf hv
  simp only at hd
  rw [ht] at hd
  obtain ⟨x, y, hx, hy, he⟩ := opt2_eq_some.mp hd.symm
  exact ⟨x, y, he.symm, hx, hy⟩

theorem decodeE_view_sort {st : Store} (hwf : st.WF) {t u : H} {T : Expr}
    (ht : st.decodeE t = some T) (hv : st.viewE? t = some (.sort u)) :
    ∃ U, T = .sort U ∧ st.decodeL u = some U := by
  have hd := decodeE_of_view hwf hv
  simp only at hd
  rw [ht] at hd
  cases hu : st.decodeL u with
  | none => rw [hu] at hd; cases hd
  | some U => rw [hu] at hd; cases hd; exact ⟨U, rfl, rfl⟩

theorem decodeE_not_forallE {st : Store} {t : H} {T : Expr} {v : NodeE}
    (ht : st.decodeE t = some T) (hv : st.viewE? t = some v)
    (hne : ∀ ty body, v = .forallE ty body → False) : ∀ TY BODY, T ≠ .forallE TY BODY := by
  intro TY BODY he
  subst he
  obtain ⟨ty, b, hv', -⟩ := decodeE_forallE_inv ht
  rw [hv] at hv'
  cases hv'
  exact hne _ _ rfl

theorem decodeE_not_lam {st : Store} {t : H} {T : Expr} {v : NodeE}
    (ht : st.decodeE t = some T) (hv : st.viewE? t = some v)
    (hne : ∀ ty body, v = .lam ty body → False) : ∀ TY BODY, T ≠ .lam TY BODY := by
  intro TY BODY he
  subst he
  obtain ⟨ty, b, hv', -⟩ := decodeE_lam_inv ht
  rw [hv] at hv'
  cases hv'
  exact hne _ _ rfl

/-! ## Scoping of one opened binder -/

theorem wscoped_open_forallE {n : Nat} {TY BODY : Expr} {FVS : List Expr}
    (hw : Expr.WScoped n ((Expr.forallE TY BODY).instantiateList FVS)) :
    Expr.WScoped n (TY.instantiateList FVS) ∧
      Expr.WScoped (n + 1) (BODY.instantiateList
        (.fvar n (TY.instantiateList FVS) :: FVS)) := by
  have hpi : (Expr.forallE TY BODY).instantiateList FVS
      = Expr.forallE (TY.instantiateList FVS) (BODY.instantiateList FVS 1) := by
    simp [Expr.instantiateList]
  rw [hpi] at hw
  simp only [Expr.WScoped] at hw
  refine ⟨hw.1, ?_⟩
  rw [Expr.instantiateList_cons]
  exact Expr.WScoped.instantiate1 hw.1 0 hw.2

theorem wscoped_open_lam {n : Nat} {TY BODY : Expr} {FVS : List Expr}
    (hw : Expr.WScoped n ((Expr.lam TY BODY).instantiateList FVS)) :
    Expr.WScoped n (TY.instantiateList FVS) ∧
      Expr.WScoped (n + 1) (BODY.instantiateList
        (.fvar n (TY.instantiateList FVS) :: FVS)) := by
  have hl : (Expr.lam TY BODY).instantiateList FVS
      = Expr.lam (TY.instantiateList FVS) (BODY.instantiateList FVS 1) := by
    simp [Expr.instantiateList]
  rw [hl] at hw
  simp only [Expr.WScoped] at hw
  refine ⟨hw.1, ?_⟩
  rw [Expr.instantiateList_cons]
  exact Expr.WScoped.instantiate1 hw.1 0 hw.2

/-! ## The ∀ telescope -/

/-- `inferPisOutH` is con-leche's pure `inferPisOut`. -/
theorem inferPisOutH_runs (hI : IfaceOK P env fe) :
    ∀ (stk : List H) {v : H} {s₀ : RState} {STK : List Level} {V : Level},
      KOKL P env fe s₀ → stk.map s₀.store.decodeL = STK.map some → s₀.store.decodeL v = some V →
      Runs P env fe s₀ (inferPisOutH stk v)
        (fun st res => ∃ L, st.decodeL res = some L ∧ inferPisOut STK V = .ok L)
  | [], v, s₀, STK, V, hs, hstk, hv => by
    cases STK with
    | nil => exact Runs.pure' hs ⟨V, hv, rfl⟩
    | cons _ _ => simp at hstk
  | u :: rest, v, s₀, STK, V, hs, hstk, hv => by
    cases STK with
    | nil => simp at hstk
    | cons U REST =>
      simp only [List.map_cons, List.cons.injEq] at hstk
      rw [inferPisOutH]
      refine Runs.bind (mkL_imax_runs hI hs hstk.1 hv) ?_
      intro v' s₁ _ hs₁ hx₁ hv'
      exact inferPisOutH_runs hI rest (STK := REST) (V := .imax U V) hs₁ (map_decodeL_ext hx₁ hstk.2) hv'

/-- `inferPisLeafH` is con-leche's pure `inferPisLeaf`. -/
theorem inferPisLeafH_runs (hI : IfaceOK P env fe) (hk : RecSpec P env fe k r) {d : Nat} {t : H}
    {n : Nat} {fvs : Array H} {stk : List H} {s₀ : RState} {T : Expr} {FV : List Expr}
    {STK : List Level} (hs : KOKL P env fe s₀) (ht : s₀.store.decodeE t = some T)
    (hfv : fvs.toList.map s₀.store.decodeE = FV.map some)
    (hstk : stk.map s₀.store.decodeL = STK.map some)
    (hw : Expr.WScoped (d + n) (T.instantiateList FV.reverse)) :
    Runs P env fe s₀ (inferPisLeafH k d t n fvs stk)
      (fun st res => ∃ v, st.decodeE res = some v ∧ inferPisLeaf r d T n FV.reverse STK = .ok v) := by
  unfold inferPisLeafH
  refine Runs.bind (hI.instListRevH hs ht hfv) ?_
  rintro ob s₁ - hs₁ hx₁ hob
  refine Runs.bind (hk.infer s₁ (d + n) ob _ hs₁ hob hw) ?_
  rintro bt s₂ - hs₂ hx₂ ⟨BT, hbt, hwbt, hpbt⟩
  refine Runs.bind (hk.whnf s₂ (d + n) bt BT hs₂ hbt hwbt) ?_
  rintro wbt s₃ - hs₃ hx₃ ⟨W, hW, -, hpW⟩
  refine Runs.bind_read (fun a s' h => (viewE_ok.mp h).2) ?_
  intro vw hvw
  have hvw' := (viewE_ok.mp hvw).1
  cases vw with
  | sort v =>
    obtain ⟨V, rfl, hV⟩ := decodeE_view_sort hs₃.wf hW hvw'
    refine Runs.bind (inferPisOutH_runs hI stk hs₃
      (map_decodeL_ext (hx₁.trans (hx₂.trans hx₃)) hstk) hV) ?_
    rintro iv s₄ - hs₄ hx₄ ⟨IV, hiv, hpiv⟩
    refine (mkE_sort_runs hI hs₄ hiv).mono ?_
    rintro st res - hres
    refine ⟨_, hres, ?_⟩
    rw [inferPisLeaf, hpbt, okB_bind, hpW, okB_bind]
    dsimp only
    rw [hpiv, okB_bind]
    rfl
  | _ => exact Runs.failE'

/-- **The ∀ loop**: `inferPisH` is con-leche's pure mirror `inferPis`,
`n` binders opened, the fvar array decoding to `FV` (push order) and the sort stack to `STK`. -/
theorem inferPisH_loop (hI : IfaceOK P env fe) (hk : RecSpec P env fe k r) {d : Nat} :
    ∀ (fuel : Nat) {t : H} {n : Nat} {fvs : Array H} {stk : List H} {s₀ : RState} {T : Expr}
      {FV : List Expr} {STK : List Level},
      KOKL P env fe s₀ → s₀.store.decodeE t = some T →
      fvs.toList.map s₀.store.decodeE = FV.map some → stk.map s₀.store.decodeL = STK.map some →
      Expr.WScoped (d + n) (T.instantiateList FV.reverse) →
      Runs P env fe s₀ (inferPisH k d fuel t n fvs stk)
        (fun st res => ∃ v, st.decodeE res = some v ∧
          inferPis r d fuel T n FV.reverse STK = .ok v) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t n fvs stk s₀ T FV STK hs ht hfv hstk hw
    rw [inferPisH]
    exact inferPisLeafH_runs hI hk hs ht hfv hstk hw
  | succ fuel ih =>
    intro t n fvs stk s₀ T FV STK hs ht hfv hstk hw
    rw [inferPisH]
    refine Runs.bind_read (fun a s' h => (viewE_ok.mp h).2) ?_
    intro vt hvt
    have hvt' := (viewE_ok.mp hvt).1
    cases vt with
    | forallE ty body =>
      obtain ⟨TY, BODY, rfl, hTY, hBODY⟩ := decodeE_view_forallE hs.wf ht hvt'
      obtain ⟨hwty, hwbody⟩ := wscoped_open_forallE hw
      refine Runs.bind (hI.instListRevH hs hTY hfv) ?_
      rintro tyo s₁ - hs₁ hx₁ htyo
      refine Runs.bind (hk.infer s₁ (d + n) tyo _ hs₁ htyo hwty) ?_
      rintro tty s₂ - hs₂ hx₂ ⟨TTY, htty, hwtty, hptty⟩
      refine Runs.bind (hk.whnf s₂ (d + n) tty TTY hs₂ htty hwtty) ?_
      rintro wtty s₃ - hs₃ hx₃ ⟨W, hW, -, hpW⟩
      refine Runs.bind_read (fun a s' h => (viewE_ok.mp h).2) ?_
      intro vw hvw
      have hvw' := (viewE_ok.mp hvw).1
      cases vw with
      | sort u =>
        obtain ⟨U, rfl, hU⟩ := decodeE_view_sort hs₃.wf hW hvw'
        have hx₁₃ := hx₂.trans hx₃
        refine Runs.bind (mkE_fvar_runs hI (idx := d + n) hs₃ (decodeE_ext hx₁₃ htyo)) ?_
        rintro fv s₄ - hs₄ hx₄ hfv4
        have hx := hx₁.trans (hx₁₃.trans hx₄)
        have hrev : (FV ++ [Expr.fvar (d + n) (TY.instantiateList FV.reverse)]).reverse
            = Expr.fvar (d + n) (TY.instantiateList FV.reverse) :: FV.reverse := by simp
        refine (ih (t := body) (n := n + 1) (fvs := fvs.push fv) (stk := u :: stk) (T := BODY)
          (FV := FV ++ [Expr.fvar (d + n) (TY.instantiateList FV.reverse)]) (STK := U :: STK)
          hs₄ (decodeE_ext hx hBODY) ?_ ?_ ?_).mono ?_
        · rw [Array.toList_push, List.map_append, List.map_append, map_decodeE_ext hx hfv]
          simp [hfv4]
        · simp only [List.map_cons, List.cons.injEq]
          exact ⟨decodeL_ext hx₄ hU, map_decodeL_ext hx hstk⟩
        · rw [hrev]; exact hwbody
        · rintro st res - ⟨v, hv, hp⟩
          refine ⟨v, hv, ?_⟩
          rw [hrev] at hp
          rw [inferPis_succ_pi, hptty, okB_bind, hpW, okB_bind]
          exact hp
      | _ => exact Runs.failE'
    | _ =>
      refine (inferPisLeafH_runs hI hk hs ht hfv hstk hw).mono ?_
      rintro st res - ⟨v, hv, hp⟩
      refine ⟨v, hv, ?_⟩
      rw [inferPis_succ_ne_pi _ (decodeE_not_forallE ht hvt' (by intro _ _ h; cases h))]
      exact hp

/-! ## The λ telescope -/

/-- `inferLamsOutH` is con-leche's pure `inferLamsOut`. -/
theorem inferLamsOutH_runs (hI : IfaceOK P env fe) {d : Nat} :
    ∀ (stk : List H) {j : Nat} {cur : H} {s₀ : RState} {STK : List Expr} {CUR : Expr},
      KOKL P env fe s₀ → stk.map s₀.store.decodeE = STK.map some → s₀.store.decodeE cur = some CUR →
      Runs P env fe s₀ (inferLamsOutH d stk j cur)
        (fun st res => ∃ v, st.decodeE res = some v ∧ inferLamsOut d STK j CUR = .ok v)
  | [], j, cur, s₀, STK, CUR, hs, hstk, hc => by
    cases STK with
    | nil => exact Runs.pure' hs ⟨CUR, hc, rfl⟩
    | cons _ _ => simp at hstk
  | tyo :: rest, j, cur, s₀, STK, CUR, hs, hstk, hc => by
    cases STK with
    | nil => simp at hstk
    | cons TYO REST =>
      simp only [List.map_cons, List.cons.injEq] at hstk
      rw [inferLamsOutH]
      refine Runs.bind (hI.abstractRangeH d j hs hstk.1) ?_
      rintro ta s₁ - hs₁ hx₁ hta
      refine Runs.bind (mkE_forallE_runs hI hs₁ hta (decodeE_ext hx₁ hc)) ?_
      rintro node s₂ - hs₂ hx₂ hnode
      exact inferLamsOutH_runs hI rest (j := j - 1) (STK := REST)
        (CUR := .forallE (TYO.abstractRange d j) CUR) hs₂ (map_decodeE_ext (hx₁.trans hx₂) hstk.2)
        hnode

/-- `inferLamsLeafH` is con-leche's pure `inferLamsLeaf`. -/
theorem inferLamsLeafH_runs (hI : IfaceOK P env fe) (hk : RecSpec P env fe k r) {d : Nat} {t : H}
    {n : Nat} {fvs : Array H} {stk : List H} {s₀ : RState} {T : Expr} {FV : List Expr}
    {STK : List Expr} (hs : KOKL P env fe s₀) (ht : s₀.store.decodeE t = some T)
    (hfv : fvs.toList.map s₀.store.decodeE = FV.map some)
    (hstk : stk.map s₀.store.decodeE = STK.map some)
    (hw : Expr.WScoped (d + n) (T.instantiateList FV.reverse)) :
    Runs P env fe s₀ (inferLamsLeafH k d t n fvs stk)
      (fun st res => ∃ v, st.decodeE res = some v ∧ inferLamsLeaf r d T n FV.reverse STK = .ok v) := by
  unfold inferLamsLeafH
  refine Runs.bind (hI.instListRevH hs ht hfv) ?_
  rintro ob s₁ - hs₁ hx₁ hob
  refine Runs.bind (hk.infer s₁ (d + n) ob _ hs₁ hob hw) ?_
  rintro bt s₂ - hs₂ hx₂ ⟨BT, hbt, -, hpbt⟩
  refine Runs.bind (hI.abstractRangeH d n hs₂ hbt) ?_
  rintro cur s₃ - hs₃ hx₃ hcur
  refine (inferLamsOutH_runs hI stk hs₃ (map_decodeE_ext (hx₁.trans (hx₂.trans hx₃)) hstk)
    hcur).mono ?_
  rintro st res - ⟨v, hv, hp⟩
  refine ⟨v, hv, ?_⟩
  rw [inferLamsLeaf, hpbt, okB_bind]
  exact hp

/-- **The λ loop**: `inferLamsH` is con-leche's pure mirror `inferLams`, `n` binders opened, the fvar array decoding to `FV` (push order) and the domain
stack to `STK`. -/
theorem inferLamsH_loop (hI : IfaceOK P env fe) (hk : RecSpec P env fe k r) {d : Nat} :
    ∀ (fuel : Nat) {t : H} {n : Nat} {fvs : Array H} {stk : List H} {s₀ : RState} {T : Expr}
      {FV : List Expr} {STK : List Expr},
      KOKL P env fe s₀ → s₀.store.decodeE t = some T →
      fvs.toList.map s₀.store.decodeE = FV.map some → stk.map s₀.store.decodeE = STK.map some →
      Expr.WScoped (d + n) (T.instantiateList FV.reverse) →
      Runs P env fe s₀ (inferLamsH k d fuel t n fvs stk)
        (fun st res => ∃ v, st.decodeE res = some v ∧
          inferLams r d fuel T n FV.reverse STK = .ok v) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t n fvs stk s₀ T FV STK hs ht hfv hstk hw
    rw [inferLamsH]
    exact inferLamsLeafH_runs hI hk hs ht hfv hstk hw
  | succ fuel ih =>
    intro t n fvs stk s₀ T FV STK hs ht hfv hstk hw
    rw [inferLamsH]
    refine Runs.bind_read (fun a s' h => (viewE_ok.mp h).2) ?_
    intro vt hvt
    have hvt' := (viewE_ok.mp hvt).1
    cases vt with
    | lam ty body =>
      obtain ⟨TY, BODY, rfl, hTY, hBODY⟩ := decodeE_view_lam hs.wf ht hvt'
      obtain ⟨hwty, hwbody⟩ := wscoped_open_lam hw
      refine Runs.bind (hI.instListRevH hs hTY hfv) ?_
      rintro tyo s₁ - hs₁ hx₁ htyo
      refine Runs.bind (hk.infer s₁ (d + n) tyo _ hs₁ htyo hwty) ?_
      rintro tty s₂ - hs₂ hx₂ ⟨TTY, htty, hwtty, hptty⟩
      refine Runs.bind (hk.whnf s₂ (d + n) tty TTY hs₂ htty hwtty) ?_
      rintro wtty s₃ - hs₃ hx₃ ⟨W, hW, -, hpW⟩
      refine Runs.bind_read (fun a s' h => (viewE_ok.mp h).2) ?_
      intro vw hvw
      have hvw' := (viewE_ok.mp hvw).1
      cases vw with
      | sort u =>
        obtain ⟨U, rfl, -⟩ := decodeE_view_sort hs₃.wf hW hvw'
        have hx₁₃ := hx₂.trans hx₃
        refine Runs.bind (mkE_fvar_runs hI (idx := d + n) hs₃ (decodeE_ext hx₁₃ htyo)) ?_
        rintro fv s₄ - hs₄ hx₄ hfv4
        have hx := hx₁.trans (hx₁₃.trans hx₄)
        have hrev : (FV ++ [Expr.fvar (d + n) (TY.instantiateList FV.reverse)]).reverse
            = Expr.fvar (d + n) (TY.instantiateList FV.reverse) :: FV.reverse := by simp
        refine (ih (t := body) (n := n + 1) (fvs := fvs.push fv) (stk := tyo :: stk) (T := BODY)
          (FV := FV ++ [Expr.fvar (d + n) (TY.instantiateList FV.reverse)])
          (STK := TY.instantiateList FV.reverse :: STK)
          hs₄ (decodeE_ext hx hBODY) ?_ ?_ ?_).mono ?_
        · rw [Array.toList_push, List.map_append, List.map_append, map_decodeE_ext hx hfv]
          simp [hfv4]
        · simp only [List.map_cons, List.cons.injEq]
          exact ⟨decodeE_ext (hx₁₃.trans hx₄) htyo, map_decodeE_ext hx hstk⟩
        · rw [hrev]; exact hwbody
        · rintro st res - ⟨v, hv, hp⟩
          refine ⟨v, hv, ?_⟩
          rw [hrev] at hp
          rw [inferLams_succ_lam, hptty, okB_bind, hpW, okB_bind]
          exact hp
      | _ => exact Runs.failE'
    | _ =>
      refine (inferLamsLeafH_runs hI hk hs ht hfv hstk hw).mono ?_
      rintro st res - ⟨v, hv, hp⟩
      refine ⟨v, hv, ?_⟩
      rw [inferLams_succ_ne_lam _ (decodeE_not_lam ht hvt' (by intro _ _ h; cases h))]
      exact hp

end ConLecheX86.Link
