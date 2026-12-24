-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
module
public import ConLecheX86.M3b.Hyp
public import ConLecheX86.M3k.OpenKeep
public import ConLecheX86.M3a.CloseLink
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

theorem Runs.withOpen {α : Type} (henv : EnvWF env) {first : Bool} {s₀ : RState} {d : Nat} {T : H} {DOM : Expr} {body : H → RM α} {Q Q' : Store → α → Prop}
    (hs : KOKL P env fe s₀) (hT : s₀.store.decodeE T = some DOM) (hw : Expr.WScoped d DOM)
    (hb : ∀ v s₁, OpenOK P env fe s₀ s₁ d v DOM → Runs P env fe s₁ (body v) Q')
    (hq : ∀ (st : Store) r, (s₀.store.withCtx st.ctx).Ext st → Q' st r →
      (∀ g E, st.decodeE g = some E → Expr.WScoped d E → (st.withCtx s₀.store.ctx).decodeE g = some E) → Q (st.withCtx s₀.store.ctx) r) :
    Runs P env fe s₀ (Model.withOpen d T body first) Q := by
  have h : RunsA P env fe s₀ (Model.withOpen d T body first) Q := withOpen_runs henv hs hT hw (fun v s₁ hO => hb v s₁ hO) hq
  exact h

theorem Runs.closeH {s₀ : RState} {vs : List H} {d : Nat} {e : H} {E : Expr} (hs : KOKL P env fe s₀) (hN : Nest s₀.store vs d)
    (he : s₀.store.decodeE e = some E) : Runs P env fe s₀ (Model.closeH d vs e) (fun st r => st.decodeE r = some (E.abstractRange d vs.length)) := by
  have h : RunsA P env fe s₀ (Model.closeH d vs e) (fun st r => st.decodeE r = some (E.abstractRange d vs.length)) := closeH_runs hs hN he
  exact h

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
      (fun st res => ∃ v, st.decodeE res = some v ∧ (∀ d, Expr.WScoped d v) ∧ inferPisLeaf r d T n FV.reverse STK = .ok v) := by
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
    refine ⟨_, hres, fun _ => by rw [Expr.WScoped]; trivial, ?_⟩
    rw [inferPisLeaf, hpbt, okB_bind, hpW, okB_bind]
    dsimp only
    rw [hpiv, okB_bind]
    rfl
  | _ => exact Runs.failE'

/-- **The ∀ loop**: `inferPisH` is con-leche's pure mirror `inferPis`,
`n` binders opened, the fvar array decoding to `FV` (push order) and the sort stack to `STK`. -/
theorem inferPisH_loop (henv : EnvWF env) (hI : IfaceOK P env fe) (hk : RecSpec P env fe k r) {d : Nat} :
    ∀ (fuel : Nat) {t : H} {n : Nat} {fvs : Array H} {stk : List H} {s₀ : RState} {T : Expr}
      {FV : List Expr} {STK : List Level},
      KOKL P env fe s₀ → s₀.store.decodeE t = some T →
      fvs.toList.map s₀.store.decodeE = FV.map some → stk.map s₀.store.decodeL = STK.map some →
      Expr.WScoped (d + n) (T.instantiateList FV.reverse) → Expr.WScoped d T → (∀ x ∈ FV, Expr.WScoped (d + n) x) →
      Runs P env fe s₀ (inferPisH k d fuel t n fvs stk)
        (fun st res => ∃ v, st.decodeE res = some v ∧ (∀ d, Expr.WScoped d v) ∧
          inferPis r d fuel T n FV.reverse STK = .ok v) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t n fvs stk s₀ T FV STK hs ht hfv hstk hw hwT hwFV
    rw [inferPisH]
    exact inferPisLeafH_runs hI hk hs ht hfv hstk hw
  | succ fuel ih =>
    intro t n fvs stk s₀ T FV STK hs ht hfv hstk hw hwT hwFV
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
        have hx := hx₁.trans hx₁₃
        have hwT' := hwT
        rw [Expr.WScoped] at hwT'
        have hle : d ≤ d + n := Nat.le_add_right d n
        have hrev : (FV ++ [Expr.fvar (d + n) (TY.instantiateList FV.reverse)]).reverse
            = Expr.fvar (d + n) (TY.instantiateList FV.reverse) :: FV.reverse := by simp
        refine Runs.withOpen henv hs₃ (decodeE_ext hx₁₃ htyo) hwty (Q' := fun st res => ∃ v, st.decodeE res = some v ∧ (∀ d, Expr.WScoped d v) ∧
          inferPis r d fuel BODY (n + 1) (FV ++ [Expr.fvar (d + n) (TY.instantiateList FV.reverse)]).reverse (U :: STK) = .ok v) (fun fv s₄ hO => ?_) ?_
        · refine ih (t := body) (n := n + 1) (fvs := fvs.push fv) (stk := u :: stk) (T := BODY)
            (FV := FV ++ [Expr.fvar (d + n) (TY.instantiateList FV.reverse)]) (STK := U :: STK)
            hO.ok (hO.keep hs₃.wf (decodeE_ext hx hBODY) (hwT'.2.mono hle)) ?_ ?_ ?_ (hwT'.2) ?_
          · rw [Array.toList_push, List.map_append, List.map_append, hO.keepMap hs₃.wf (map_decodeE_ext hx hfv) hwFV]
            simp [hO.var]
          · simp only [List.map_cons, List.cons.injEq]
            refine ⟨hO.keepL hU, ?_⟩
            have h5 := map_decodeL_ext hx hstk
            rw [← h5]
            exact List.map_congr_left fun g hg => by
              obtain ⟨L, hL⟩ : ∃ L, s₃.store.decodeL g = some L := by
                have h6 : s₃.store.decodeL g ∈ STK.map some := by rw [← h5]; exact List.mem_map_of_mem hg
                obtain ⟨L, -, hL⟩ := List.mem_map.mp h6
                exact ⟨L, hL.symm⟩
              rw [hL]; exact hO.keepL hL
          · rw [hrev]; exact hwbody
          · intro x hx'
            rcases List.mem_append.mp hx' with h1 | h1
            · exact (hwFV x h1).mono (Nat.le_succ _)
            · obtain rfl := List.mem_singleton.mp h1
              rw [Expr.WScoped]; exact ⟨Nat.lt_succ_self _, hwty⟩
        · rintro st res - ⟨v, hv, hwv, hp⟩ hback
          refine ⟨v, hback _ _ hv (hwv _), hwv, ?_⟩
          rw [hrev] at hp
          rw [inferPis_succ_pi, hptty, okB_bind, hpW, okB_bind]
          exact hp
      | _ => exact Runs.failE'
    | _ =>
      refine (inferPisLeafH_runs hI hk hs ht hfv hstk hw).mono ?_
      rintro st res - ⟨v, hv, hwv, hp⟩
      refine ⟨v, hv, hwv, ?_⟩
      rw [inferPis_succ_ne_pi _ (decodeE_not_forallE ht hvt' (by intro _ _ h; cases h))]
      exact hp

/-! ## The λ telescope -/

/-- The stack of domains, the innermost first: the domain number `j` is well scoped under the `j` binders before it. -/
def StkWS (d : Nat) : Nat → List Expr → Prop
  | _, [] => True
  | j, T :: rest => Expr.WScoped (d + j) T ∧ StkWS d (j - 1) rest

theorem StkWS.all {d : Nat} : ∀ {STK : List Expr} {j m : Nat}, StkWS d j STK → j ≤ m → ∀ x ∈ STK, Expr.WScoped (d + m) x
  | [], _, _, _, _, x, hx => absurd hx (by simp)
  | T :: rest, j, m, h, hj, x, hx => by
    rcases List.mem_cons.mp hx with rfl | h1
    · exact h.1.mono (by omega)
    · exact StkWS.all h.2 (by omega) x h1

/-- `inferLamsOutH` is con-leche's pure `inferLamsOut`. -/
theorem inferLamsOutH_runs (hI : IfaceOK P env fe) {d : Nat} {vs : List H} :
    ∀ (stk : List H) {j : Nat} {cur : H} {s₀ : RState} {STK : List Expr} {CUR : Expr},
      KOKL P env fe s₀ → Nest s₀.store vs d → j ≤ vs.length → stk.map s₀.store.decodeE = STK.map some → s₀.store.decodeE cur = some CUR →
      StkWS d j STK → Expr.WScoped d CUR →
      Runs P env fe s₀ (inferLamsOutH d vs stk j cur)
        (fun st res => ∃ v, st.decodeE res = some v ∧ Expr.WScoped d v ∧ inferLamsOut d STK j CUR = .ok v)
  | [], j, cur, s₀, STK, CUR, hs, _, _, hstk, hc, _, hwc => by
    cases STK with
    | nil => exact Runs.pure' hs ⟨CUR, hc, hwc, rfl⟩
    | cons _ _ => simp at hstk
  | tyo :: rest, j, cur, s₀, STK, CUR, hs, hN, hj, hstk, hc, hws, hwc => by
    cases STK with
    | nil => simp at hstk
    | cons TYO REST =>
      simp only [List.map_cons, List.cons.injEq] at hstk
      rw [inferLamsOutH]
      have hcl := Runs.closeH hs (hN.take j) hstk.1
      rw [show (vs.take j).length = j by rw [List.length_take]; omega] at hcl
      refine Runs.bind hcl ?_
      rintro ta s₁ - hs₁ hx₁ hta
      refine Runs.bind (mkE_forallE_runs hI hs₁ hta (decodeE_ext hx₁ hc)) ?_
      rintro node s₂ - hs₂ hx₂ hnode
      exact inferLamsOutH_runs hI rest (j := j - 1) (STK := REST)
        (CUR := .forallE (TYO.abstractRange d j) CUR) hs₂ (hN.ext (hx₁.trans hx₂)) (by omega) (map_decodeE_ext (hx₁.trans hx₂) hstk.2)
        hnode hws.2 (by rw [Expr.WScoped]; exact ⟨wscoped_abstractRange 0 hws.1, hwc⟩)

/-- `inferLamsLeafH` is con-leche's pure `inferLamsLeaf`. -/
theorem inferLamsLeafH_runs (hI : IfaceOK P env fe) (hk : RecSpec P env fe k r) {d : Nat} {t : H}
    {n : Nat} {fvs : Array H} {stk : List H} {s₀ : RState} {T : Expr} {FV : List Expr}
    {STK : List Expr} (hs : KOKL P env fe s₀) (ht : s₀.store.decodeE t = some T)
    (hfv : fvs.toList.map s₀.store.decodeE = FV.map some)
    (hstk : stk.map s₀.store.decodeE = STK.map some)
    (hw : Expr.WScoped (d + n) (T.instantiateList FV.reverse)) (hN : Nest s₀.store fvs.toList d) (hn : fvs.toList.length = n) (hws : StkWS d (n - 1) STK) :
    Runs P env fe s₀ (inferLamsLeafH k d t n fvs stk)
      (fun st res => ∃ v, st.decodeE res = some v ∧ Expr.WScoped d v ∧ inferLamsLeaf r d T n FV.reverse STK = .ok v) := by
  unfold inferLamsLeafH
  refine Runs.bind (hI.instListRevH hs ht hfv) ?_
  rintro ob s₁ - hs₁ hx₁ hob
  refine Runs.bind (hk.infer s₁ (d + n) ob _ hs₁ hob hw) ?_
  rintro bt s₂ - hs₂ hx₂ ⟨BT, hbt, hwbt, hpbt⟩
  have hcl := Runs.closeH hs₂ (hN.ext (hx₁.trans hx₂)) hbt
  rw [hn] at hcl
  refine Runs.bind hcl ?_
  rintro cur s₃ - hs₃ hx₃ hcur
  refine (inferLamsOutH_runs hI stk hs₃ (hN.ext (hx₁.trans (hx₂.trans hx₃))) (by omega) (map_decodeE_ext (hx₁.trans (hx₂.trans hx₃)) hstk)
    hcur hws (wscoped_abstractRange 0 hwbt)).mono ?_
  rintro st res - ⟨v, hv, hwv, hp⟩
  refine ⟨v, hv, hwv, ?_⟩
  rw [inferLamsLeaf, hpbt, okB_bind]
  exact hp

/-- **The λ loop**: `inferLamsH` is con-leche's pure mirror `inferLams`, `n` binders opened, the fvar array decoding to `FV` (push order) and the domain
stack to `STK`. -/
theorem inferLamsH_loop (henv : EnvWF env) (hI : IfaceOK P env fe) (hk : RecSpec P env fe k r) {d : Nat} :
    ∀ (fuel : Nat) {t : H} {n : Nat} {fvs : Array H} {stk : List H} {s₀ : RState} {T : Expr}
      {FV : List Expr} {STK : List Expr},
      KOKL P env fe s₀ → s₀.store.decodeE t = some T →
      fvs.toList.map s₀.store.decodeE = FV.map some → stk.map s₀.store.decodeE = STK.map some →
      Expr.WScoped (d + n) (T.instantiateList FV.reverse) → Expr.WScoped d T → (∀ x ∈ FV, Expr.WScoped (d + n) x) →
      Nest s₀.store fvs.toList d → fvs.toList.length = n → StkWS d (n - 1) STK →
      Runs P env fe s₀ (inferLamsH k d fuel t n fvs stk)
        (fun st res => ∃ v, st.decodeE res = some v ∧ Expr.WScoped d v ∧
          inferLams r d fuel T n FV.reverse STK = .ok v) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t n fvs stk s₀ T FV STK hs ht hfv hstk hw hwT hwFV hN hn hws
    rw [inferLamsH]
    exact inferLamsLeafH_runs hI hk hs ht hfv hstk hw hN hn hws
  | succ fuel ih =>
    intro t n fvs stk s₀ T FV STK hs ht hfv hstk hw hwT hwFV hN hn hws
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
        have hx := hx₁.trans hx₁₃
        have hwT' := hwT
        rw [Expr.WScoped] at hwT'
        have hle : d ≤ d + n := Nat.le_add_right d n
        have hrev : (FV ++ [Expr.fvar (d + n) (TY.instantiateList FV.reverse)]).reverse
            = Expr.fvar (d + n) (TY.instantiateList FV.reverse) :: FV.reverse := by simp
        refine Runs.withOpen henv hs₃ (decodeE_ext hx₁₃ htyo) hwty (Q' := fun st res => ∃ v, st.decodeE res = some v ∧ Expr.WScoped d v ∧
          inferLams r d fuel BODY (n + 1) (FV ++ [Expr.fvar (d + n) (TY.instantiateList FV.reverse)]).reverse (TY.instantiateList FV.reverse :: STK) = .ok v)
          (fun fv s₄ hO => ?_) ?_
        · refine ih (t := body) (n := n + 1) (fvs := fvs.push fv) (stk := tyo :: stk) (T := BODY)
            (FV := FV ++ [Expr.fvar (d + n) (TY.instantiateList FV.reverse)])
            (STK := TY.instantiateList FV.reverse :: STK)
            hO.ok (hO.keep hs₃.wf (decodeE_ext hx hBODY) (hwT'.2.mono hle)) ?_ ?_ ?_ (hwT'.2) ?_ ?_ ?_ ⟨hwty, hws⟩
          · rw [Array.toList_push, List.map_append, List.map_append, hO.keepMap hs₃.wf (map_decodeE_ext hx hfv) hwFV]
            simp [hO.var]
          · simp only [List.map_cons, List.cons.injEq]
            exact ⟨hO.keep hs₃.wf (decodeE_ext hx₁₃ htyo) hwty, hO.keepMap hs₃.wf (map_decodeE_ext hx hstk) (hws.all (by omega))⟩
          · rw [hrev]; exact hwbody
          · intro x hx'
            rcases List.mem_append.mp hx' with h1 | h1
            · exact (hwFV x h1).mono (Nat.le_succ _)
            · obtain rfl := List.mem_singleton.mp h1
              rw [Expr.WScoped]; exact ⟨Nat.lt_succ_self _, hwty⟩
          · rw [Array.toList_push]; exact (hN.ext hx).snoc (by rw [hn]) hO
          · rw [Array.toList_push, List.length_append, hn]; rfl
        · rintro st res - ⟨v, hv, hwv, hp⟩ hback
          refine ⟨v, hback _ _ hv (hwv.mono hle), hwv, ?_⟩
          rw [hrev] at hp
          rw [inferLams_succ_lam, hptty, okB_bind, hpW, okB_bind]
          exact hp
      | _ => exact Runs.failE'
    | _ =>
      refine (inferLamsLeafH_runs hI hk hs ht hfv hstk hw hN hn hws).mono ?_
      rintro st res - ⟨v, hv, hwv, hp⟩
      refine ⟨v, hv, hwv, ?_⟩
      rw [inferLams_succ_ne_lam _ (decodeE_not_lam ht hvt' (by intro _ _ h; cases h))]
      exact hp

end ConLecheX86.Link
