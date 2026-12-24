-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.F2.Models.Strict
public import ConLecheX86.M3b.Final
public import ConLecheX86.M3k.OpenKeep
public import ConLecheX86.Hand.Models.InferClosed

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

variable {P env : Env} {fe : EnvV} {k : KnotH} {r : CoreFns}

/-! ## The key lemma: opening at the binders' fvars and closing back is the identity -/

/-- **Opening then closing**: a fvar-free term whose loose bvars are below `c + j`, opened at cursor `c` with
the fvars `vs` (`vs[m] = fvar (d + (j - 1 - m)) _`: the binders `0 .. j-1` innermost first) and closed over the
range `[d, d + j)` at the same cursor, is itself. -/
theorem abstractRange_instantiateList_fvars {d j : Nat} {vs : List Expr} (hlen : vs.length = j)
    (hvs : ∀ m (hm : m < vs.length), ∃ ty, vs[m] = Expr.fvar (d + (j - 1 - m)) ty) :
    ∀ (A : Expr) (c : Nat), A.hasFvar = false → A.looseBVarsBounded (c + j) = true →
      (A.instantiateList vs c).abstractRange d j c = A := by
  intro A
  induction A with
  | bvar i =>
    intro c _ hb
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb
    by_cases hic : i < c
    · rw [Expr.instantiateList, ite_eq_left hic]
      rfl
    · have hlt : i - c < vs.length := by omega
      obtain ⟨ty, hty⟩ := hvs (i - c) hlt
      rw [Expr.instantiateList, ite_eq_right hic, dite_eq_left hlt, hty, Expr.instantiateList,
        Expr.abstractRange, ite_eq_left (by omega)]
      congr 1
      omega
  | fvar _ _ _ => intro c h; simp [Expr.hasFvar] at h
  | sort u => intro c _ _; rw [Expr.instantiateList, Expr.abstractRange]
  | const n us => intro c _ _; rw [Expr.instantiateList, Expr.abstractRange]
  | lit l => intro c _ _; rw [Expr.instantiateList, Expr.abstractRange]
  | app f a ihf iha =>
    intro c hf hb
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hf
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    rw [Expr.instantiateList, Expr.abstractRange, ihf c hf.1 hb.1, iha c hf.2 hb.2]
  | lam ty body iht ihb =>
    intro c hf hb
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hf
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    have hb2 : body.looseBVarsBounded (c + 1 + j) = true := by
      rw [show c + 1 + j = c + j + 1 by omega]; exact hb.2
    rw [Expr.instantiateList, Expr.abstractRange, iht c hf.1 hb.1, ihb (c + 1) hf.2 hb2]
  | forallE ty body iht ihb =>
    intro c hf hb
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hf
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    have hb2 : body.looseBVarsBounded (c + 1 + j) = true := by
      rw [show c + 1 + j = c + j + 1 by omega]; exact hb.2
    rw [Expr.instantiateList, Expr.abstractRange, iht c hf.1 hb.1, ihb (c + 1) hf.2 hb2]
  | letE ty v body iht ihv ihb =>
    intro c hf hb
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hf
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    have hb3 : body.looseBVarsBounded (c + 1 + j) = true := by
      rw [show c + 1 + j = c + j + 1 by omega]; exact hb.2
    rw [Expr.instantiateList, Expr.abstractRange, iht c hf.1.1 hb.1.1, ihv c hf.1.2 hb.1.2,
      ihb (c + 1) hf.2 hb3]
  | proj s i e ih =>
    intro c hf hb
    simp only [Expr.hasFvar] at hf
    simp only [Expr.looseBVarsBounded] at hb
    rw [Expr.instantiateList, Expr.abstractRange, ih c hf hb]

/-! ## The raw stack -/

/-- The raw stack against the pure stack (innermost first; the head entry's binder level is the length of
the rest): each entry decodes to a raw domain `A`, the pure entry is `A` opened at the fvars of the binders
outside it, and the fvar of that binder carries the pure entry as its type. -/
def RawStk (st : Store) (d : Nat) (FV : List Expr) : List H → List Expr → Prop
  | [], [] => True
  | a :: rest, TYO :: REST =>
      (∃ A, st.decodeE a = some A ∧ TYO = A.instantiateList (FV.take rest.length).reverse) ∧
      FV[rest.length]? = some (.fvar (d + rest.length) TYO) ∧ RawStk st d FV rest REST
  | _, _ => False

/-- The fvars of a telescope at depth `d`: binder `m` is `fvar (d + m) _`, its type scoped there. -/
def FVsAt (d : Nat) (FV : List Expr) : Prop := ∀ m (hm : m < FV.length), ∃ ty, FV[m] = Expr.fvar (d + m) ty ∧ Expr.WScoped (d + m) ty

theorem RawStk.ext {st st' : Store} (hx : st.Ext st') {d : Nat} {FV : List Expr} :
    ∀ {stk : List H} {STK : List Expr}, RawStk st d FV stk STK → RawStk st' d FV stk STK
  | [], [], _ => trivial
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, ⟨⟨A, hA, hT⟩, hF, hr⟩ => ⟨⟨A, decodeE_ext hx hA, hT⟩, hF, RawStk.ext hx hr⟩

theorem RawStk.length {st : Store} {d : Nat} {FV : List Expr} :
    ∀ {stk : List H} {STK : List Expr}, RawStk st d FV stk STK → stk.length = STK.length
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, ⟨_, _, hr⟩ => by simp [RawStk.length hr]

/-- A raw stack stays one when the fvar list grows at its end (every entry's level is below the old length). -/
theorem RawStk.append {st : Store} {d : Nat} {FV X : List Expr} :
    ∀ {stk : List H} {STK : List Expr}, stk.length ≤ FV.length →
      RawStk st d FV stk STK → RawStk st d (FV ++ X) stk STK
  | [], [], _, _ => trivial
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | _ :: rest, _ :: _, hl, ⟨⟨A, hA, hT⟩, hF, hr⟩ => by
    simp only [List.length_cons] at hl
    refine ⟨⟨A, hA, ?_⟩, ?_, RawStk.append (by omega) hr⟩
    · rw [List.take_append_of_le_length (by omega)]; exact hT
    · rw [List.getElem?_append_left (by omega)]; exact hF

/-! ## The short path closes the binder as con-leche does -/

/-- The text's test (`strictCutS`) on the raw domain `a` gives con-leche's closed domain: the opened domain
abstracted back over the range is `a`'s term. -/
theorem strictCut_abstract {st : Store} (hwf : st.WF) {d j : Nat} {FV : List Expr} {a : H} {A : Expr}
    (hFV : FVsAt d FV) (hj : j ≤ FV.length) (hA : st.decodeE a = some A)
    (hcut : strictCutS st a j = true) :
    (A.instantiateList (FV.take j).reverse).abstractRange d j = A := by
  simp only [strictCutS, fvCut, lbrCut, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcut
  obtain ⟨hfv, hlt, hle⟩ := hcut
  have hA1 : A.hasFvar = false := by rw [← hasFV_spec hwf hA]; exact hfv
  have hA2 : A.looseBVarsBounded (0 + j) = true := by
    rw [Nat.zero_add, Expr.looseBVarsBounded_iff, ← (lbr_spec hwf hA).2 hlt]; exact hle
  have hlen : ((FV.take j).reverse).length = j := by simp [List.length_take]; omega
  refine abstractRange_instantiateList_fvars hlen ?_ A 0 hA1 hA2
  intro m hm
  rw [hlen] at hm
  obtain ⟨ty, hty, -⟩ := hFV (j - 1 - m) (by omega)
  refine ⟨ty, ?_⟩
  rw [List.getElem_reverse, List.getElem_take]
  simp only [List.length_take]
  have he : min j FV.length - 1 - m = j - 1 - m := by omega
  simp only [he]
  exact hty

/-- The fvar at a binder level of the decoded array. -/
theorem fvs_at {st : Store} {fvs : Array H} {FV : List Expr} {j : Nat} {X : Expr}
    (hfv : fvs.toList.map st.decodeE = FV.map some) (hF : FV[j]? = some X) :
    ∃ fv, fvs[j]? = some fv ∧ st.decodeE fv = some X := by
  have h := congrArg (fun l => l[j]?) hfv
  simp only [List.getElem?_map, hF, Option.map_some, Array.getElem?_toList] at h
  cases hf : fvs[j]? with
  | none => rw [hf] at h; cases h
  | some fv => rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h; exact ⟨fv, rfl, h⟩

/-- Each variable of the telescope is scoped at the depth behind it. -/
theorem FVsAt.scoped {d D : Nat} {FV : List Expr} (h : FVsAt d FV) (hD : d + FV.length ≤ D) : ∀ x ∈ FV, Expr.WScoped D x := by
  intro x hx
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨ty, h1, h2⟩ := h m hm
  rw [h1]
  simp only [Expr.WScoped]
  exact ⟨by omega, h2⟩

/-- The type of the variable at a binder level. -/
theorem FVsAt.at {d j : Nat} {FV : List Expr} {T : Expr} (h : FVsAt d FV) (hF : FV[j]? = some (.fvar (d + j) T)) : Expr.WScoped (d + j) T := by
  obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.mp hF
  obtain ⟨ty, h1, h2⟩ := h j hj
  rw [he] at h1
  injection h1 with _ h3
  rw [h3]; exact h2

/-- The raw stack under an opening behind the telescope. -/
theorem RawStk.keep {P env : Env} {fe : EnvV} {s₀ s₁ : RState} {d D : Nat} {v : H} {DOM : Expr} {FV : List Expr} (h : OpenOK P env fe s₀ s₁ D v DOM)
    (hwf : s₀.store.WF) (hFV : FVsAt d FV) (hD : d + FV.length ≤ D) :
    ∀ {stk : List H} {STK : List Expr}, RawStk s₀.store d FV stk STK → RawStk s₁.store d FV stk STK
  | [], [], _ => trivial
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: rest, _ :: _, ⟨⟨A, hA, hT⟩, hF, hr⟩ => by
    have hj := (List.getElem?_eq_some_iff.mp hF).1
    have hw := hFV.at hF
    rw [hT] at hw
    exact ⟨⟨A, h.keep hwf hA ((wscoped_of_instantiateList _ _ _ hw).mono (by omega)), hT⟩, hF, RawStk.keep h hwf hFV hD hr⟩

/-- `lamDomSH` returns con-leche's closed domain `TYO.abstractRange d j`. -/
theorem lamDomSH_runs {d : Nat} {fvs : Array H} {FV : List Expr} {a : H}
    {A TYO : Expr} {j : Nat} {s₀ : RState}
    (hs : KOKL P env fe s₀) (hN : Nest s₀.store fvs.toList d) (hfv : fvs.toList.map s₀.store.decodeE = FV.map some) (hFV : FVsAt d FV)
    (hA : s₀.store.decodeE a = some A) (hT : TYO = A.instantiateList (FV.take j).reverse)
    (hF : FV[j]? = some (.fvar (d + j) TYO)) :
    Runs P env fe s₀ (lamDomSH d fvs a j) (fun st res => st.decodeE res = some (TYO.abstractRange d j)) := by
  have hget : ∀ s : RState, (get : RM RState) s = .ok (s, s) := fun _ => rfl
  have hj : j < FV.length := by
    rcases Nat.lt_or_ge j FV.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hF; cases hF
  unfold lamDomSH
  refine Runs.bind_read (fun a s₁ h => by
    rw [hget] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm) ?_
  intro x hx
  rw [hget] at hx
  simp only [Except.ok.injEq, Prod.mk.injEq, and_true] at hx
  subst hx
  split
  · rename_i hcut
    refine Runs.pure' hs ?_
    rw [hT, strictCut_abstract hs.wf hFV (Nat.le_of_lt hj) hA hcut]
    exact hA
  · obtain ⟨fv, hfvj, hdfv⟩ := fvs_at hfv hF
    obtain ⟨_, ty, -, hvty, -, hdty⟩ := decodeE_fvar_inv hdfv
    rw [hfvj]
    have hl : (fvs.toList.take j).length = j := by
      have := congrArg List.length hfv
      simp only [List.length_map] at this
      rw [List.length_take]; omega
    have h1 := Runs.closeH hs (hN.take j) hdty
    rw [hl] at h1
    exact Runs.viewE_at hvty h1

/-! ## The out-fold -/

theorem inferLamsOutSH_runs (hI : IfaceOK P env fe) {d : Nat} {fvs : Array H} {FV : List Expr} :
    ∀ (stk : List H) {cur : H} {s₀ : RState} {STK : List Expr} {CUR : Expr},
      KOKL P env fe s₀ → Nest s₀.store fvs.toList d → fvs.toList.map s₀.store.decodeE = FV.map some → FVsAt d FV →
      RawStk s₀.store d FV stk STK → s₀.store.decodeE cur = some CUR → Expr.WScoped d CUR →
      Runs P env fe s₀ (inferLamsOutSH d fvs stk (stk.length - 1) cur)
        (fun st res => ∃ v, st.decodeE res = some v ∧ Expr.WScoped d v ∧ inferLamsOut d STK (stk.length - 1) CUR = .ok v)
  | [], cur, s₀, STK, CUR, hs, _, _, _, hstk, hc, hwc => by
    cases STK with
    | nil => exact Runs.pure' hs ⟨CUR, hc, hwc, rfl⟩
    | cons _ _ => exact hstk.elim
  | a :: rest, cur, s₀, STK, CUR, hs, hN, hfv, hFV, hstk, hc, hwc => by
    cases STK with
    | nil => exact hstk.elim
    | cons TYO REST =>
      obtain ⟨⟨A, hA, hT⟩, hF, hr⟩ := hstk
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [inferLamsOutSH]
      refine Runs.bind (lamDomSH_runs hs hN hfv hFV hA hT hF) ?_
      rintro ta s₁ - hs₁ hx₁ hta
      refine Runs.bind (mkE_forallE_runs hI hs₁ hta (decodeE_ext hx₁ hc)) ?_
      rintro node s₂ - hs₂ hx₂ hnode
      refine (inferLamsOutSH_runs hI rest (STK := REST)
        (CUR := .forallE (TYO.abstractRange d rest.length) CUR) hs₂ (hN.ext (hx₁.trans hx₂))
        (map_decodeE_ext (hx₁.trans hx₂) hfv) hFV (RawStk.ext (hx₁.trans hx₂) hr) hnode
        (by simp only [Expr.WScoped]; exact ⟨wscoped_abstractRange 0 (hFV.at hF), hwc⟩)).mono ?_
      rintro st res - ⟨v, hv, hwv, hp⟩
      exact ⟨v, hv, hwv, by rw [inferLamsOut]; exact hp⟩

/-! ## The leaf and the loop -/

/-- `inferLamsLeafSH` is con-leche's pure `inferLamsLeaf`. -/
theorem inferLamsLeafSH_runs (hI : IfaceOK P env fe) (hk : RecSpec P env fe k r) {d : Nat} {t : H}
    {n : Nat} {fvs : Array H} {stk : List H} {s₀ : RState} {T : Expr} {FV : List Expr}
    {STK : List Expr} (hs : KOKL P env fe s₀) (hN : Nest s₀.store fvs.toList d) (ht : s₀.store.decodeE t = some T)
    (hfv : fvs.toList.map s₀.store.decodeE = FV.map some) (hFV : FVsAt d FV)
    (hFVn : FV.length = n) (hstk : RawStk s₀.store d FV stk STK) (hn : stk.length = n)
    (hw : Expr.WScoped (d + n) (T.instantiateList FV.reverse)) :
    Runs P env fe s₀ (inferLamsLeafSH k d t n fvs stk)
      (fun st res => ∃ v, st.decodeE res = some v ∧ Expr.WScoped d v ∧ inferLamsLeaf r d T n FV.reverse STK = .ok v) := by
  unfold inferLamsLeafSH
  refine Runs.bind (hI.instListRevH hs ht hfv) ?_
  rintro ob s₁ - hs₁ hx₁ hob
  refine Runs.bind (hk.infer s₁ (d + n) ob _ hs₁ hob hw) ?_
  rintro bt s₂ - hs₂ hx₂ ⟨BT, hbt, hwbt, hpbt⟩
  have hl : fvs.toList.length = n := by
    have := congrArg List.length hfv
    simp only [List.length_map] at this
    omega
  have hcl := Runs.closeH hs₂ (hN.ext (hx₁.trans hx₂)) hbt
  rw [hl] at hcl
  refine Runs.bind hcl ?_
  rintro cur s₃ - hs₃ hx₃ hcur
  have hx := hx₁.trans (hx₂.trans hx₃)
  subst hn
  refine (inferLamsOutSH_runs hI stk hs₃ (hN.ext hx) (map_decodeE_ext hx hfv) hFV (RawStk.ext hx hstk) hcur (wscoped_abstractRange 0 hwbt)).mono ?_
  rintro st res - ⟨v, hv, hwv, hp⟩
  refine ⟨v, hv, hwv, ?_⟩
  rw [inferLamsLeaf, hpbt, okB_bind]
  exact hp

theorem inferLamsSH_loop (henv : EnvWF env) (hI : IfaceOK P env fe) (hk : RecSpec P env fe k r) {d : Nat} :
    ∀ (fuel : Nat) {t : H} {n : Nat} {fvs : Array H} {stk : List H} {s₀ : RState} {T : Expr}
      {FV : List Expr} {STK : List Expr},
      KOKL P env fe s₀ → Nest s₀.store fvs.toList d → s₀.store.decodeE t = some T →
      fvs.toList.map s₀.store.decodeE = FV.map some → FVsAt d FV → FV.length = n →
      RawStk s₀.store d FV stk STK → stk.length = n →
      Expr.WScoped (d + n) (T.instantiateList FV.reverse) →
      Runs P env fe s₀ (inferLamsSH k d fuel t n fvs stk)
        (fun st res => ∃ v, st.decodeE res = some v ∧ Expr.WScoped d v ∧
          inferLams r d fuel T n FV.reverse STK = .ok v) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t n fvs stk s₀ T FV STK hs hN ht hfv hFV hFVn hstk hn hw
    rw [inferLamsSH]
    exact inferLamsLeafSH_runs hI hk hs hN ht hfv hFV hFVn hstk hn hw
  | succ fuel ih =>
    intro t n fvs stk s₀ T FV STK hs hN ht hfv hFV hFVn hstk hn hw
    rw [inferLamsSH]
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
        have hl : fvs.toList.length = n := by
          have := congrArg List.length hfv
          simp only [List.length_map] at this
          omega
        refine Runs.withOpen henv hs₃ (decodeE_ext hx₁₃ htyo) hwty (Q' := fun st res => ∃ v, st.decodeE res = some v ∧ Expr.WScoped d v ∧
          inferLams r d (fuel + 1) (.lam TY BODY) n FV.reverse STK = .ok v) (fun fv s₄ hO => ?inside) (fun st res _ hq hkeep => ?outside)
        case outside =>
          obtain ⟨v, h1, h2, h3⟩ := hq
          exact ⟨v, hkeep res v h1 (h2.mono (Nat.le_add_right d n)), h2, h3⟩
        have hs₄ := hO.ok
        have hD : d + FV.length ≤ d + n := by omega
        have hwT := wscoped_of_instantiateList _ _ _ hw
        simp only [Expr.WScoped] at hwT
        have hrev : (FV ++ [Expr.fvar (d + n) (TY.instantiateList FV.reverse)]).reverse
            = Expr.fvar (d + n) (TY.instantiateList FV.reverse) :: FV.reverse := by simp
        refine (ih (t := body) (n := n + 1) (fvs := fvs.push fv) (stk := ty :: stk) (T := BODY)
          (FV := FV ++ [Expr.fvar (d + n) (TY.instantiateList FV.reverse)])
          (STK := TY.instantiateList FV.reverse :: STK)
          hs₄ (by rw [Array.toList_push]; exact (hN.ext hx).snoc (by rw [hl]) hO) (hO.keep hs₃.wf (decodeE_ext hx hBODY) hwT.2)
          ?_ ?_ (by simp [hFVn]) ?_ (by simp [hn]) ?_).mono ?_
        · rw [Array.toList_push, List.map_append, List.map_append, hO.keepMap hs₃.wf (map_decodeE_ext hx hfv) (hFV.scoped hD)]
          simp [hO.var]
        · intro m hm
          simp only [List.length_append, List.length_singleton] at hm
          rcases Nat.lt_or_ge m FV.length with h | h
          · obtain ⟨ty', hty', hwt'⟩ := hFV m h
            exact ⟨ty', by rw [List.getElem_append_left h]; exact hty', hwt'⟩
          · have hm' : m = FV.length := by omega
            subst hm'
            exact ⟨TY.instantiateList FV.reverse, by simp [hFVn], by rw [hFVn]; exact hwty⟩
        · refine ⟨⟨TY, hO.keep hs₃.wf (decodeE_ext hx hTY) hwT.1, ?_⟩, ?_, RawStk.append (by omega) (RawStk.keep hO hs₃.wf hFV hD (RawStk.ext hx hstk))⟩
          · rw [hn, ← hFVn]; simp
          · rw [hn, ← hFVn]; simp
        · rw [hrev]; exact hwbody
        · rintro st res - ⟨v, hv, hwv, hp⟩
          refine ⟨v, hv, hwv, ?_⟩
          rw [hrev] at hp
          rw [inferLams_succ_lam, hptty, okB_bind, hpW, okB_bind]
          exact hp
      | _ => exact Runs.failE'
    | _ =>
      refine (inferLamsLeafSH_runs hI hk hs hN ht hfv hFV hFVn hstk hn hw).mono ?_
      rintro st res - ⟨v, hv, hwv, hp⟩
      refine ⟨v, hv, hwv, ?_⟩
      rw [inferLams_succ_ne_lam _ (decodeE_not_lam ht hvt' (by intro _ _ h; cases h))]
      exact hp

/-! ## The telescope against `inferBody`'s λ tail -/

theorem inferLamsSH_tail {eager : Bool} (henv : EnvWF env) (hI : IfaceOK P env fe)
    (hk : RecSpec P env fe k (pureFns CheckMode.verified eager env)) {d fuel : Nat}
    {b ty fv : H} {bE tyE : Expr} {s₀ : RState} (hs : KOKL P env fe s₀)
    (hb : s₀.store.decodeE b = some bE) (hty : s₀.store.decodeE ty = some tyE)
    (hN : Nest s₀.store [fv] d) (hfv : s₀.store.decodeE fv = some (.fvar d tyE))
    (hwty : Expr.WScoped d tyE) (hwb : Expr.WScoped d bE) :
    Runs P env fe s₀ (inferLamsSH k d fuel b 1 #[fv] [ty])
      (fun st res => ∃ v', st.decodeE res = some v' ∧ Expr.WScoped d v' ∧
        (do
          let bt ← (pureFns CheckMode.verified eager env).infer (d + 1) (bE.instantiate1 (.fvar d tyE))
          pure (Expr.forallE tyE (bt.abstract1 d))) = .ok v') := by
  have hwopen1 : Expr.WScoped (d + 1) (bE.instantiate1 (.fvar d tyE)) :=
    Expr.WScoped.instantiate1 hwty 0 hwb
  have hwopen : Expr.WScoped (d + 1) (bE.instantiateList [Expr.fvar d tyE].reverse) := by
    rw [List.reverse_singleton, instList_single]
    exact hwopen1
  have hFV : FVsAt d [Expr.fvar d tyE] := by
    intro m hm
    simp only [List.length_singleton, Nat.lt_one_iff] at hm
    subst hm
    exact ⟨tyE, by simp, hwty⟩
  have hstk : RawStk s₀.store d [Expr.fvar d tyE] [ty] [tyE] :=
    ⟨⟨tyE, hty, by simp [Expr.instantiateList_nil]⟩, by simp, trivial⟩
  refine (inferLamsSH_loop henv hI hk fuel (n := 1) (fvs := #[fv]) (stk := [ty]) (FV := [Expr.fvar d tyE])
    (STK := [tyE]) hs hN hb (by simp [hfv]) hFV rfl hstk rfl hwopen).mono ?_
  rintro st res - ⟨v, hv, -, hp⟩
  rw [List.reverse_singleton] at hp
  have hchain := inferLams_sound fuel bE 1 [Expr.fvar d tyE] [tyE] v rfl hp
  rw [instList_single] at hchain
  have hX : (do
      let bt ← (pureFns CheckMode.verified eager env).infer (d + 1) (bE.instantiate1 (.fvar d tyE))
      pure (Expr.forallE tyE (bt.abstract1 d))) = .ok v := hchain
  refine ⟨v, hv, ?_, hX⟩
  obtain ⟨bt, hbt, hF⟩ := bind_okB hX
  have hwbt : Expr.WScoped (d + 1) bt := inferTypeCore_WScoped henv hbt hwopen1
  injection hF with hres
  subst hres
  simp only [Expr.WScoped]
  exact ⟨hwty, ConLeche.WScoped.abstract1 0 hwbt⟩

/-! ## The domain match of the application clause -/

/-- The match in the monad: it leaves the state as it is, and a `true` answer is sound when every entry is
closed. -/
theorem domMatchH_runs {P env : Env} {fe : EnvV} {s₀ : RState} (hs : KOKL P env fe s₀)
    {e t : Handle} {E : Expr} {vs : Array Handle} {Vs : List Expr}
    (he : s₀.store.decodeE e = some E) (hvs : vs.toList.map s₀.store.decodeE = Vs.map some)
    (hcl : ∀ V ∈ Vs, V.looseBVarsBounded 0 = true) :
    ∀ b s', domMatchH e vs t s₀ = .ok (b, s') →
      s' = s₀ ∧ (b = true → s₀.store.decodeE t = some (E.instantiateList Vs.reverse)) := by
  intro b s' hr
  simp only [domMatchH, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, Except.pure, Except.bind, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  exact ⟨rfl, fun hb => domMatchSl_sound hs.wf he hvs hcl hb⟩

/-! ## (2) On a match con-leche's argument check answers `true` -/

/-- **con-leche's argument check over the pure knot answers `true` on equal terms**: both towers
(`isDefEqCore` at the knot's flag and at `true`) unfold to `defeqBody`, whose first test is `a == b`. -/
theorem defeqArg_self (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (a x : Expr) :
    defeqArg (pureFns mode eager env) d a x x = .ok true := by
  unfold defeqArg
  split
  · show isDefEqCore mode true env d x x = .ok true
    rw [isDefEqCore_unfold]; unfold defeqBody; simp; rfl
  · show isDefEqCore mode eager env d x x = .ok true
    rw [isDefEqCore_unfold]; unfold defeqBody; simp; rfl

theorem inferSpineDH_sim (_henv : EnvWF env) (hI : IfaceOK P env fe) (hk : RecSpec P env fe k r)
    (hrefl : ∀ d a x, defeqArg r d a x x = .ok true)
    (hr : ∀ {d : Nat} {e t : Expr}, r.infer d e = .ok t → e.looseBVarsBounded 0 = true) {d : Nat} :
    ∀ (args : List H) (argsE : List Expr) (ty : H) (tyE : Expr) (acc : Array H) (accE : List Expr)
      (s₀ : RState), KOKL P env fe s₀ →
      s₀.store.decodeE ty = some tyE → acc.toList.map s₀.store.decodeE = accE.map some →
      args.map s₀.store.decodeE = argsE.map some →
      Expr.WScoped d (tyE.instantiateList accE.reverse) → (∀ a ∈ accE, Expr.WScoped d a) →
      (∀ a ∈ accE, a.looseBVarsBounded 0 = true) → (∀ a ∈ argsE, Expr.WScoped d a) →
      Runs P env fe s₀ (inferSpineDH k fe d ty acc args)
        (fun st res => ∃ v, st.decodeE res = some v ∧ Expr.WScoped d v ∧
          inferSpine r d tyE accE.reverse argsE = .ok v) := by
  intro args
  induction args with
  | nil =>
    intro argsE ty tyE acc accE s₀ hs hty hacc hargs hwty _ _ _
    cases argsE with
    | cons _ _ => simp at hargs
    | nil =>
      rw [inferSpineDH.eq_1]
      refine (hI.instListRevH hs hty hacc).mono ?_
      intro st res _ hres
      exact ⟨_, hres, hwty, by rw [inferSpine_nil]; rfl⟩
  | cons a rest ih =>
    intro argsE ty tyE acc accE s₀ hs hty hacc hargs hwty hwacc hclacc hwargs
    cases argsE with
    | nil => simp at hargs
    | cons aE restE =>
      simp only [List.map_cons, List.cons.injEq] at hargs
      obtain ⟨haE, hrest⟩ := hargs
      have hwa : Expr.WScoped d aE := hwargs aE (by simp)
      have hwrest : ∀ x ∈ restE, Expr.WScoped d x := fun x hx => hwargs x (by simp [hx])
      rw [inferSpineDH.eq_2]
      refine Runs.bind_read (fun _ _ h => (viewE_ok.mp h).2) ?_
      intro v hv0
      have hv := (viewE_ok.mp hv0).1
      clear hv0
      split
      ·
        rename_i dom body
        have hd := decodeE_of_view hs.wf hv
        simp only at hd
        rw [hty] at hd
        obtain ⟨domE, bodyE, hdom, hbody, rfl⟩ := opt2_eq_some.mp hd.symm
        rw [instList_forallE, wscoped_forallE_iff] at hwty
        refine Runs.bind (hk.infer s₀ d a aE hs haE hwa) ?_
        rintro ta s₁ _ hs₁ hx₁ ⟨TA, hTA, hwTA, hinf⟩
        have hdom₁ := decodeE_ext hx₁ hdom
        have hacc₁ := map_decodeE_ext hx₁ hacc
        refine Runs.bind_read (fun b s' h => (domMatchH_runs hs₁ hdom₁ hacc₁ hclacc b s' h).1) ?_
        intro b hb0
        have hmatch := (domMatchH_runs hs₁ hdom₁ hacc₁ hclacc b s₁ hb0).2
        have hnext : ∀ (s₃ : RState), KOKL P env fe s₃ → s₀.store.Ext s₃.store →
            defeqArg r d aE TA (domE.instantiateList accE.reverse) = .ok true →
            Runs P env fe s₃ (inferSpineDH k fe d body (acc.push a) rest)
              (fun st res => ∃ v, st.decodeE res = some v ∧ Expr.WScoped d v ∧
                inferSpine r d (.forallE domE bodyE) accE.reverse (aE :: restE) = .ok v) := by
          intro s₃ hs₃ hx03 hdef
          refine (ih restE body bodyE (acc.push a) (accE ++ [aE]) s₃ hs₃ (decodeE_ext hx03 hbody) ?_
            (map_decodeE_ext hx03 hrest) ?_ ?_ ?_ hwrest).mono ?_
          · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
            rw [map_decodeE_ext hx03 hacc, decodeE_ext hx03 haE]
          · rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
              Expr.instantiateList_cons]
            exact Expr.WScoped.instantiate1_gen hwa 0 hwty.2
          · intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hwacc x hx
            · rw [List.mem_singleton.mp hx]; exact hwa
          · intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hclacc x hx
            · rw [List.mem_singleton.mp hx]; exact hr hinf
          · rintro st res _ ⟨w, hw, hww, hpure⟩
            refine ⟨w, hw, hww, ?_⟩
            rw [inferSpine_pi_step' hinf hdef]
            rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at hpure
            exact hpure
        cases b
        ·
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine Runs.bind (hI.instListRevH hs₁ hdom₁ hacc₁) ?_
          intro dom' s₂ _ hs₂ hx₂ hdom'
          refine Runs.bind (defeqArgH_runs hI hk hs₂ (decodeE_ext (hx₁.trans hx₂) haE)
            (decodeE_ext hx₂ hTA) hdom' hwTA hwty.1) ?_
          intro b s₃ _ hs₃ hx₃ hdef
          refine Runs.if_stop (fun _ _ => failE_bind_not_ok) ?_
          intro hb
          subst hb
          exact hnext s₃ hs₃ ((hx₁.trans hx₂).trans hx₃) hdef
        ·
          simp only [↓reduceIte]
          have hTAeq : TA = domE.instantiateList accE.reverse := by
            have h := hmatch rfl
            rw [hTA] at h
            exact Option.some.inj h
          exact hnext s₁ hs₁ hx₁ (by rw [hTAeq]; exact hrefl _ _ _)
      ·
        rename_i hne
        have hneE : ∀ p q, tyE ≠ .forallE p q := by
          rintro p q rfl
          obtain ⟨_, _, hv', _⟩ := decodeE_forallE_inv hty
          rw [hv] at hv'
          cases hv'
          exact hne _ _ rfl
        refine Runs.bind (hI.instListRevH hs hty hacc) ?_
        intro ty' s₁ _ hs₁ hx₁ hty'
        refine Runs.bind (hk.whnf s₁ d ty' _ hs₁ hty' hwty) ?_
        rintro w s₂ _ hs₂ hx₂ ⟨W, hW, hwW, hwh⟩
        refine Runs.bind_read (fun _ _ h => (viewE_ok.mp h).2) ?_
        intro vw hvw0
        have hvw := (viewE_ok.mp hvw0).1
        clear hvw0
        split
        · rename_i dom body
          have hd := decodeE_of_view hs₂.wf hvw
          simp only at hd
          rw [hW] at hd
          obtain ⟨domE, bodyE, hdom, hbody, rfl⟩ := opt2_eq_some.mp hd.symm
          rw [wscoped_forallE_iff] at hwW
          have hx02 := hx₁.trans hx₂
          refine Runs.bind (hk.infer s₂ d a aE hs₂ (decodeE_ext hx02 haE) hwa) ?_
          rintro ta s₃ _ hs₃ hx₃ ⟨TA, hTA, hwTA, hinf⟩
          refine Runs.bind (defeqArgH_runs hI hk hs₃ (decodeE_ext (hx02.trans hx₃) haE) hTA
            (decodeE_ext hx₃ hdom) hwTA hwW.1) ?_
          intro b s₄ _ hs₄ hx₄ hdef
          refine Runs.if_stop (fun _ _ => failE_bind_not_ok) ?_
          intro hb
          subst hb
          have hx04 := (hx02.trans hx₃).trans hx₄
          refine (ih restE body bodyE #[a] [aE] s₄ hs₄ (decodeE_ext (hx₃.trans hx₄) hbody) ?_
            (map_decodeE_ext hx04 hrest) ?_ ?_ ?_ hwrest).mono ?_
          · simp [decodeE_ext hx04 haE]
          · rw [List.reverse_singleton, instList_single]
            exact Expr.WScoped.instantiate1_gen hwa 0 hwW.2
          · intro x hx
            rw [List.mem_singleton.mp hx]; exact hwa
          · intro x hx
            rw [List.mem_singleton.mp hx]; exact hr hinf
          · rintro st res _ ⟨w', hw', hww', hpure⟩
            refine ⟨w', hw', hww', ?_⟩
            rw [inferSpine_whnf_step' hneE hwh hinf hdef]
            rw [List.reverse_singleton] at hpure
            exact hpure
        · exact Runs.failE'

/-! ## The body -/

/-- A run of `viewE h >>= f` at a handle whose view is `v` is a run of `f v`. -/
theorem Runs.of_viewE_at {β : Type} {s₀ : RState} {h : H} {v : NodeE} {f : NodeE → RM β}
    {R : Store → β → Prop} (hv : s₀.store.viewE? h = some v) (hr : Runs P env fe s₀ (viewE h >>= f) R) :
    Runs P env fe s₀ (f v) R := by
  intro x s' hx
  exact hr x s' (RM.bind_ok.mpr ⟨v, s₀, viewE_ok.mpr ⟨hv, rfl⟩, hx⟩)

/-! ## The length of a nest: a read of the state -/

theorem nestNextH_read {pi : Bool} {t : H} {s s' : RState} {o : Option H} (h : nestNextH pi t s = .ok (o, s')) : s' = s := by
  unfold nestNextH at h
  obtain ⟨v, s₁, h1, h2⟩ := RM.bind_ok.mp h
  obtain ⟨-, rfl⟩ := viewE_ok.mp h1
  cases v <;> exact (RM.pure_ok.mp h2).2

theorem nestEndH_read {pk : H → RM (Option H)} (hp : ∀ a s o s', pk a s = .ok (o, s') → s' = s) {t : H} {n : Nat} {s s' : RState} {b : Bool}
    (h : nestEndH pk t n s = .ok (b, s')) : s' = s := by
  unfold nestEndH at h
  split at h
  · exact (RM.pure_ok.mp h).2
  obtain ⟨g, s₁, h1, h2⟩ := RM.bind_ok.mp h
  obtain ⟨-, rfl⟩ : s = g ∧ s = s₁ := Prod.mk.inj (Except.ok.inj h1)
  split at h2
  · exact (RM.pure_ok.mp h2).2
  obtain ⟨o, s₂, h3, h4⟩ := RM.bind_ok.mp h2
  obtain rfl := hp _ _ _ _ h3
  exact (RM.pure_ok.mp h4).2

/-- **The count only reads.** -/
theorem nestLenH_read {pk : H → RM (Option H)} (hp : ∀ a s o s', pk a s = .ok (o, s') → s' = s) {pi : Bool} : ∀ (fuel : Nat) {t : H} {n r : Nat} {s s' : RState},
    nestLenH pk pi fuel t n s = .ok (r, s') → s' = s
  | 0, _, _, _, _, _, h => by unfold nestLenH at h; exact (RM.pure_ok.mp h).2
  | fuel + 1, t, n, r, s, s', h => by
    unfold nestLenH at h
    obtain ⟨o, s₁, h1, h2⟩ := RM.bind_ok.mp h
    obtain rfl := nestNextH_read h1
    cases o with
    | none => exact (RM.pure_ok.mp h2).2
    | some b =>
      obtain ⟨e, s₂, h3, h4⟩ := RM.bind_ok.mp h2
      obtain rfl := nestEndH_read hp h3
      cases e with
      | true => exact (RM.pure_ok.mp h4).2
      | false => exact nestLenH_read hp fuel h4

/-- The probe of a memo only reads. -/
theorem probeU_read {fe : EnvV} {eager : Bool} {sl : Slot} (a : H) (s : RState) (o : Option H) (s' : RState) (h : probeU fe eager sl a s = .ok (o, s')) : s' = s := by
  rw [probeU_run] at h; cases h; rfl

theorem inferBodySH_sim {eager : Bool} (henv : EnvWF env) (hI : IfaceOK P env fe)
    (hJ : ProjIfaceOK P env fe) (hk : KnotSpec P env fe eager k) {pk : H → RM (Option H)} (hp : ∀ a s o s', pk a s = .ok (o, s') → s' = s) :
    BodyRuns P env fe (inferBodySH pk k fe)
      (fun d e => inferBody (pureFns .verified eager env) env d e) := by
  intro s₀ d i e hs hd hw
  have hr := hk.toRec
  by_cases hlam : ∃ Ty B, e = .lam Ty B
  · obtain ⟨Ty, B, rfl⟩ := hlam
    obtain ⟨ty, b, hv, -, -, hTy, hB⟩ := decodeE_lam_inv hd
    rw [Expr.WScoped] at hw; obtain ⟨hwTy, hwB⟩ := hw
    unfold inferBodySH
    refine Runs.viewE_at hv ?_
    refine Runs.bind (hr.infer s₀ d ty Ty hs hTy hwTy) (fun tty s₁ _ hs₁ hx₁ hT => ?_)
    obtain ⟨TTY, hTTY, hwT, hopT⟩ := hT
    refine Runs.bind (hr.whnf s₁ d tty TTY hs₁ hTTY hwT) (fun wt s₂ _ hs₂ hx₂ hW => ?_)
    obtain ⟨W, hW, -, hopW⟩ := hW
    refine Runs.viewE_bind (fun w hvw => ?_)
    have hdw := decodeE_of_view hs₂.wf hvw
    have hx₀₂ := hx₁.trans hx₂
    cases w
    case sort u =>
      simp only at hdw; rw [hdw] at hW
      obtain ⟨U, -, rfl⟩ := Option.map_eq_some_iff.mp hW
      have hopen : Runs P env fe s₂ (withOpen d ty fun fv => do
          let n ← nestLenH pk false Cached.peelFuel b 1
          inferLamsSH k d n b 1 #[fv] [ty])
          (SimE (fun d e => inferBody (pureFns .verified eager env) env d e) d (.lam Ty B)) := by
        refine Runs.withOpen henv hs₂ (decodeE_ext hx₀₂ hTy) hwTy (Q' := SimE (fun d e => inferBody (pureFns .verified eager env) env d e) d (.lam Ty B))
          (fun fv s₃ hO => ?_) (fun st res _ hres hkeep => ?_)
        · refine Runs.bind_read (fun _ _ h => nestLenH_read hp _ h) fun n _ => ?_
          refine (inferLamsSH_tail henv hI hr hO.ok (hO.keep hs₂.wf (decodeE_ext hx₀₂ hB) hwB) (hO.keep hs₂.wf (decodeE_ext hx₀₂ hTy) hwTy)
            hO.nest hO.var hwTy hwB).mono (fun st res _ hres => ?_)
          obtain ⟨v, hv, hwv, hop⟩ := hres
          exact ⟨v, hv, hwv, inferBody_lam hopT hopW hop⟩
        · obtain ⟨v, hv, hwv, hop⟩ := hres
          exact ⟨v, hkeep res v hv hwv, hwv, hop⟩
      exact hopen
    all_goals exact Runs.failE'
  by_cases hpi : ∃ Ty B, e = .forallE Ty B
  · obtain ⟨Ty, B, rfl⟩ := hpi
    obtain ⟨ty, b, hv, -, -, hTy, hB⟩ := decodeE_forallE_inv hd
    rw [Expr.WScoped] at hw; obtain ⟨hwTy, hwB⟩ := hw
    unfold inferBodySH
    refine Runs.viewE_at hv ?_
    refine Runs.bind (hr.infer s₀ d ty Ty hs hTy hwTy) (fun tty s₁ _ hs₁ hx₁ hT => ?_)
    obtain ⟨TTY, hTTY, hwT, hopT⟩ := hT
    refine Runs.bind (hr.whnf s₁ d tty TTY hs₁ hTTY hwT) (fun wt s₂ _ hs₂ hx₂ hW => ?_)
    obtain ⟨W, hW, -, hopW⟩ := hW
    refine Runs.viewE_bind (fun w hvw => ?_)
    have hdw := decodeE_of_view hs₂.wf hvw
    have hx₀₂ := hx₁.trans hx₂
    cases w
    case sort u =>
      simp only at hdw; rw [hdw] at hW
      obtain ⟨U, hU, rfl⟩ := Option.map_eq_some_iff.mp hW
      refine Runs.withOpen henv hs₂ (decodeE_ext hx₀₂ hTy) hwTy (fun fv s₃ hO => Runs.bind_read (fun _ _ h => nestLenH_read hp _ h) fun n _ =>
        inferPisH_tail henv hI hr hO.ok (hO.keep hs₂.wf (decodeE_ext hx₀₂ hB) hwB) (hO.keep hs₂.wf (decodeE_ext hx₀₂ hTy) hwTy) hO.var (hO.keepL hU) hwTy hwB) ?_
      rintro st res - ⟨v, hv, hwv, hop⟩ hback
      exact ⟨v, hback _ _ hv hwv, hwv, inferBody_forallE hopT hopW hop⟩
    all_goals exact Runs.failE'
  by_cases happ : ∃ F A, e = .app F A
  · obtain ⟨F, A, rfl⟩ := happ
    have hd0 := hd
    have hw0 := hw
    obtain ⟨f, a, hv, -, -, -, -⟩ := decodeE_app_inv hd
    unfold inferBodySH
    refine Runs.viewE_at hv ?_
    refine Runs.bind (hI.getAppFnH hs hd0) (fun h s₁ _ hs₁ hx₁ hh => ?_)
    refine Runs.bind (hI.getAppArgsH hs₁ (decodeE_ext hx₁ hd0)) (fun args s₂ _ hs₂ hx₂ hargs => ?_)
    refine Runs.bind (hr.infer s₂ d h _ hs₂ (decodeE_ext hx₂ hh) (Expr.WScoped.getAppFn hw0))
      (fun tf s₃ _ hs₃ hx₃ htf => ?_)
    obtain ⟨TF, hTF, hwTF, hopTF⟩ := htf
    refine (inferSpineDH_sim henv hI hr (fun d a x => defeqArg_self .verified eager env d a x)
      (ConLecheX86.Hand.Models.InferClosed.pureFns_infer_closed env eager)
      args _ tf TF #[] [] s₃ hs₃ hTF (by simp)
      (map_decodeE_ext hx₃ hargs) (by simpa [Expr.instantiateList_nil] using hwTF) (by simp) (by simp)
      (Expr.WScoped.getAppArgs hw0)).mono (fun st res _ hres => ?_)
    obtain ⟨v, hv, hwv, hop⟩ := hres
    exact ⟨v, hv, hwv, inferSpine_sound_body d F A v (by rw [hopTF]; exact hop)⟩
  · have H := inferBodyH_sim henv hI hJ hk s₀ d i e hs hd hw
    unfold inferBodyH at H
    unfold inferBodySH
    refine Runs.viewE_bind (fun v hv => ?_)
    have H' := Runs.of_viewE_at hv H
    cases v with
    | lam ty b =>
      obtain ⟨TY, BODY, he, -, -⟩ := decodeE_view_lam hs.wf hd hv
      exact absurd ⟨TY, BODY, he⟩ hlam
    | app f a =>
      have hd' := decodeE_of_view hs.wf hv
      simp only at hd'
      rw [hd] at hd'
      obtain ⟨F, A, -, -, he⟩ := opt2_eq_some.mp hd'.symm
      exact absurd ⟨F, A, he.symm⟩ happ
    | forallE ty b =>
      obtain ⟨TY, BODY, he, -, -⟩ := decodeE_view_forallE hs.wf hd hv
      exact absurd ⟨TY, BODY, he⟩ hpi
    | _ => exact H'

end ConLecheX86.Link
