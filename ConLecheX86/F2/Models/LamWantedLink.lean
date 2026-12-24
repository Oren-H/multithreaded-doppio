module

public import ConLecheX86.F2.Models.LamWanted
public import ConLecheX86.F2.Models.LamWantedPure

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

variable {P env : Env} {fe : EnvV} {k : KnotH} {eager : Bool}

/-! ## The reads -/

theorem noLooseH_ok {s₀ s' : RState} {a b : H} {r : Bool} (h : noLooseH a b s₀ = .ok (r, s')) :
    s' = s₀ ∧ (r = true → s₀.store.lbr a = 0 ∧ s₀.store.lbr b = 0) := by
  simp only [noLooseH, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind,
    Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, fun hb => by simpa using hb⟩

/-- A handle whose header says 'no loose variable' decodes to a term without one. -/
theorem bounded_of_lbr {st : Store} (hwf : st.WF) {h : H} {e : Expr} (hd : st.decodeE h = some e) (h0 : st.lbr h = 0) :
    e.looseBVarsBounded 0 = true := by
  have := (lbr_spec hwf hd).2 (by rw [h0]; unfold satLbr; omega)
  exact Expr.looseBVarsBounded_iff.mpr (by omega)

/-- **The walk over the wanted type's arrows**: it leaves the state as it is, and when it answers, the wanted type is the nest of arrows over
the answer whose domains are the binders' types. -/
theorem lamWalkH_ok : ∀ (L : List H) (LE : List Expr) (p : H) (s₀ s' : RState) (o : Option H) (WE : Expr), s₀.store.WF →
    lamWalkH p L s₀ = .ok (o, s') → s₀.store.decodeE p = some WE → L.map s₀.store.decodeE = LE.map some →
    s' = s₀ ∧ ∀ q, o = some q → ∃ PE, s₀.store.decodeE q = some PE ∧ WE = nestN LE.reverse PE
  | [], LE, p, s₀, s', o, WE, _, h, hp, hL => by
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp h
    have : LE = [] := by cases LE <;> simp_all
    subst this
    exact ⟨rfl, fun q hq => ⟨WE, by injection hq with hq; rw [← hq]; exact hp, rfl⟩⟩
  | ty :: rest, LE, p, s₀, s', o, WE, hwf, h, hp, hL => by
    cases LE with
    | nil => simp at hL
    | cons A LE =>
      simp only [List.map_cons, List.cons.injEq] at hL
      obtain ⟨hA, hL⟩ := hL
      rw [lamWalkH] at h
      obtain ⟨v, s₁, hv0, hr⟩ := RM.bind_ok.mp h
      clear h
      obtain ⟨hv, rfl⟩ := viewE_ok.mp hv0
      cases v with
      | forallE t b =>
        simp only at hr
        split at hr
        · rename_i hty
          subst hty
          have hd := decodeE_of_view hwf hv
          simp only at hd
          rw [hp] at hd
          obtain ⟨D, B, hD, hB, rfl⟩ := opt2_eq_some.mp hd.symm
          rw [hA] at hD
          injection hD with hD
          subst hD
          obtain ⟨h1, h2⟩ := lamWalkH_ok rest LE b _ _ _ B hwf hr hB hL
          refine ⟨h1, fun q hq => ?_⟩
          obtain ⟨PE, hq', hn⟩ := h2 q hq
          exact ⟨PE, hq', by rw [List.reverse_cons, nestN_append, ← hn]⟩
        · obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
          exact ⟨rfl, fun q hq => by cases hq⟩
      | _ =>
        obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
        exact ⟨rfl, fun q hq => by cases hq⟩

/-- The call of the match: it leaves the state as it is, and a `true` answer says that `t` is the instance. -/
theorem domMatchCallH_ok {s₀ s' : RState} (hwf : s₀.store.WF) {e t : H} {E : Expr} {vs : Array H} {Vs : List Expr} {b : Bool}
    (he : s₀.store.decodeE e = some E) (hvs : vs.toList.map s₀.store.decodeE = Vs.map some)
    (h : domMatchCallH e vs t s₀ = .ok (b, s')) :
    s' = s₀ ∧ (b = true → s₀.store.decodeE t = some (E.instantiateList Vs.reverse)) := by
  simp only [domMatchCallH, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind,
    Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨rfl, fun hm => ?_⟩
  unfold domMatchCall at hm
  split at hm
  · rename_i hk
    have h := beq_iff_eq.mp hm
    subst h
    have hV : Vs = [] := List.eq_nil_of_length_eq_zero (by
      have := RML.length_of_map hvs
      simp at this; omega)
    subst hV
    simpa [Expr.instantiateList_nil] using he
  · have ha := RML.argsDec_of_map hvs
    have h := domMatchGo_sound hwf ha (Nat.le_refl _) (Nat.le_refl _) e 0 t E (by unfold satLbr; omega) he hm
    have hs : vsOf Vs.toArray vs.size vs.size = Vs.reverse := by
      simp only [vsOf, Nat.sub_self]
      rw [ha.1, Array.extract_size]
    rw [hs] at h
    exact h

/-! ## The leaf -/

/-- The raw stack's raw terms. -/
theorem RawStk.raws {st : Store} {d : Nat} {FV : List Expr} : ∀ {stk : List H} {STK : List Expr}, RawStk st d FV stk STK →
    ∃ AS, stk.map st.decodeE = AS.map some ∧ PStk d FV AS STK
  | [], [], _ => ⟨[], rfl, trivial⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | a :: rest, TYO :: REST, h => by
    obtain ⟨⟨A, hA, hT⟩, hF, hr⟩ := h
    obtain ⟨AS, hAS, hP⟩ := RawStk.raws hr
    have hl : AS.length = rest.length := by
      have := congrArg List.length hAS
      simpa using this.symm
    exact ⟨A :: AS, by simp [hA, hAS], by rw [PStk, hl]; exact ⟨hT, hF, hP⟩⟩

/-- An instance of a scoped term at scoped values is scoped. -/
theorem wscoped_instantiateList {d : Nat} {e : Expr} (he : Expr.WScoped d e) : ∀ (vs : List Expr) (c : Nat),
    (∀ v ∈ vs, Expr.WScoped d v) → Expr.WScoped d (e.instantiateList vs c)
  | [], c, _ => by rw [Expr.instantiateList_nil]; exact he
  | v :: vs, c, h => by
    rw [Expr.instantiateList_cons]
    exact Expr.WScoped.instantiate1_gen (h v (by simp)) c (wscoped_instantiateList he vs (c + 1) (fun x hx => h x (by simp [hx])))

/-- What the arm answers at a telescope whose closed type is `v`: a handle of `v`, or the wanted type accepted by the comparison. -/
def LamAns (eager : Bool) (env : Env) (d : Nat) (W : H) (v : Expr) (st : Store) (res : H × Bool) : Prop :=
  (res.2 = false ∧ st.decodeE res.1 = some v) ∨
  (res.2 = true ∧ res.1 = W ∧ ∃ WE, st.decodeE W = some WE ∧ Expr.WScoped d WE ∧ isDefEqCore .verified eager env d v WE = .ok true)

/-- The answer behind a closed opening. -/
theorem LamAns.keep {eager : Bool} {env : Env} {d D : Nat} {W : H} {v : Expr} {st st' : Store} {res : H × Bool} (h : LamAns eager env d W v st res)
    (hv : Expr.WScoped d v) (hD : d ≤ D) (hk : ∀ g E, st.decodeE g = some E → Expr.WScoped D E → st'.decodeE g = some E) :
    LamAns eager env d W v st' res := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, WE, h3, h4, h5⟩
  · exact Or.inl ⟨h1, hk _ _ h2 (hv.mono hD)⟩
  · exact Or.inr ⟨h1, h2, WE, hk _ _ h3 (h4.mono hD), h4, h5⟩

/-- The wanted type at the start: none, or a scoped term. -/
def WantOK (d : Nat) (W : H) (st : Store) : Prop := W = 0 ∨ ∃ WE, st.decodeE W = some WE ∧ Expr.WScoped d WE

theorem WantOK.ext {d : Nat} {W : H} {st st' : Store} (hx : st.Ext st') (h : WantOK d W st) : WantOK d W st' :=
  h.imp id (fun ⟨WE, h1, h2⟩ => ⟨WE, decodeE_ext hx h1, h2⟩)

theorem WantOK.keep {P env : Env} {fe : EnvV} {d D : Nat} {W v : H} {s₀ s₁ : RState} {DOM : Expr} (hO : OpenOK P env fe s₀ s₁ D v DOM) (hwf : s₀.store.WF)
    (hD : d ≤ D) (h : WantOK d W s₀.store) : WantOK d W s₁.store :=
  h.imp id (fun ⟨WE, h1, h2⟩ => ⟨WE, hO.keep hwf h1 (h2.mono hD), h2⟩)

/-- The closing of the body's type, as `inferLamsLeafSH`. -/
theorem lamCloseWH_runs (hI : IfaceOK P env fe) {d : Nat} {n : Nat} {fvs : Array H} {stk : List H} {s₀ : RState} {FV : List Expr}
    {STK : List Expr} {bt W : H} {BT : Expr} (hs : KOKL P env fe s₀) (hN : Nest s₀.store fvs.toList d) (hfv : fvs.toList.map s₀.store.decodeE = FV.map some)
    (hFV : FVsAt d FV) (hFVn : FV.length = n) (hstk : RawStk s₀.store d FV stk STK) (hn : stk.length = n) (hbt : s₀.store.decodeE bt = some BT)
    (hwbt : Expr.WScoped (d + n) BT) :
    Runs P env fe s₀ (lamCloseWH d n fvs stk bt)
      (fun st res => ∃ v, inferLamsOut d STK (n - 1) (BT.abstractRange d n) = .ok v ∧ Expr.WScoped d v ∧ LamAns eager env d W v st res) := by
  unfold lamCloseWH
  have hl : fvs.toList.length = n := by
    have := congrArg List.length hfv
    simp only [List.length_map] at this
    omega
  have hcl := Runs.closeH hs hN hbt
  rw [hl] at hcl
  refine Runs.bind hcl ?_
  rintro cur s₁ - hs₁ hx₁ hcur
  subst hn
  refine Runs.bind (inferLamsOutSH_runs hI stk hs₁ (hN.ext hx₁) (map_decodeE_ext hx₁ hfv) hFV (RawStk.ext hx₁ hstk) hcur (wscoped_abstractRange 0 hwbt)) ?_
  rintro v s₂ - hs₂ hx₂ ⟨V, hV, hwV, hp⟩
  exact Runs.pure' hs₂ ⟨V, hp, hwV, Or.inl ⟨rfl, hV⟩⟩

/-- The arm behind the body's type. -/
theorem lamLeafTailWH_runs (hI : IfaceOK P env fe) (hk : RecSpec P env fe k (pureFns .verified eager env)) {d : Nat} {W : H} {n : Nat}
    {fvs : Array H} {stk : List H} {s₀ : RState} {FV : List Expr} {STK : List Expr} {bt : H} {BT v : Expr}
    (hs : KOKL P env fe s₀) (hN : Nest s₀.store fvs.toList d) (hfv : fvs.toList.map s₀.store.decodeE = FV.map some) (hFV : FVsAt d FV) (hT : TeleOK d FV)
    (hFVn : FV.length = n) (hstk : RawStk s₀.store d FV stk STK) (hn : stk.length = n) (hbt : s₀.store.decodeE bt = some BT)
    (hwbt : Expr.WScoped (d + n) BT) (hlf : LeafAt d FV BT) (hW : WantOK d W s₀.store)
    (hout : inferLamsOut d STK (n - 1) (BT.abstractRange d n) = .ok v) (hwrap : inferLamsWrap d STK (n - 1) BT = .ok v) :
    Runs P env fe s₀ (lamLeafTailWH k d W n fvs stk bt) (fun st res => LamAns eager env d W v st res) := by
  have close : ∀ s₁ : RState, KOKL P env fe s₁ → s₀.store.Ext s₁.store →
      Runs P env fe s₁ (lamCloseWH d n fvs stk bt) (fun st res => LamAns eager env d W v st res) := by
    intro s₁ hs₁ hx
    refine (lamCloseWH_runs (eager := eager) (W := W) hI hs₁ (hN.ext hx) (map_decodeE_ext hx hfv) hFV hFVn (RawStk.ext hx hstk) hn (decodeE_ext hx hbt) hwbt).mono ?_
    rintro st res - ⟨v', hv', -, ha⟩
    rw [hout] at hv'
    injection hv' with hv'
    subst hv'
    exact ha
  unfold lamLeafTailWH
  refine Runs.ite (fun _ => close s₀ hs (Store.Ext.refl _)) (fun hW0 => ?_)
  obtain ⟨WE, hWE, hwWE⟩ := hW.resolve_left hW0
  refine Runs.bind_read (fun a s' h => (noLooseH_ok h).1) (fun b hb => ?_)
  refine Runs.ite (fun hbt' => ?_) (fun _ => close s₀ hs (Store.Ext.refl _))
  obtain ⟨hl1, hl2⟩ := (noLooseH_ok hb).2 hbt'
  have hWb := bounded_of_lbr hs.wf hWE hl1
  have hBb := bounded_of_lbr hs.wf hbt hl2
  obtain ⟨AS, hAS, hP⟩ := hstk.raws
  have hlen : AS.length = n := by
    have := congrArg List.length hAS
    simp at this; omega
  have hrev : stk.reverse.map s₀.store.decodeE = AS.reverse.map some := by rw [List.map_reverse, hAS, List.map_reverse]
  refine Runs.bind_read (fun a s' h => (lamWalkH_ok _ _ _ _ _ _ _ hs.wf h hWE hrev).1) (fun o ho => ?_)
  cases o with
  | none => exact close s₀ hs (Store.Ext.refl _)
  | some p =>
    obtain ⟨PE, hPE, hnest⟩ := (lamWalkH_ok _ _ _ _ _ _ _ hs.wf ho hWE hrev).2 p rfl
    rw [List.reverse_reverse] at hnest
    subst hnest
    obtain ⟨hPb, hAb⟩ := nestN_bounded AS PE hWb
    obtain ⟨hPw, hAw⟩ := nestN_scoped AS PE hwWE
    have htk : FV.take AS.length = FV := by rw [hlen, ← hFVn]; exact List.take_length
    have exact_ : BT = PE.instantiateList FV.reverse → v = nestN AS PE := by
      intro hBT
      obtain ⟨h1, h2⟩ := hT.rev (Nat.le_refl FV.length)
      rw [List.take_length] at h1 h2
      have hcl : BT.abstractRange d n = PE := by
        rw [hBT, ← hFVn]
        exact abstractRange_instantiateList_scoped h1 h2 PE 0 hPw (by rw [Nat.zero_add, hFVn, ← hlen]; exact hPb)
      have := out_exact hT AS STK PE hP hAb hAw
      rw [hlen] at this
      rw [hcl, this] at hout
      injection hout with hout
      exact hout.symm
    unfold lamWantH
    refine Runs.bind_read (fun a s' h => (domMatchCallH_ok hs.wf hPE hfv h).1) (fun b hb => ?_)
    refine Runs.ite (fun hb' => ?_) (fun _ => ?_)
    · have h := (domMatchCallH_ok hs.wf hPE hfv hb).2 hb'
      rw [hbt] at h
      injection h with h
      exact Runs.pure' hs (Or.inl ⟨rfl, by rw [exact_ h]; exact hWE⟩)
    · refine Runs.bind (hI.instListRevH hs hPE hfv) ?_
      rintro p' s₁ - hs₁ hx₁ hp'
      refine Runs.ite (fun he => ?_) (fun _ => ?_)
      · subst he
        have h := decodeE_ext hx₁ hbt
        rw [hp'] at h
        injection h with h
        exact Runs.pure' hs₁ (Or.inl ⟨rfl, by rw [exact_ h.symm]; exact decodeE_ext hx₁ hWE⟩)
      · have hFw : ∀ x ∈ FV.reverse, Expr.WScoped (d + n) x := by
          intro x hx
          obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mp hx)
          obtain ⟨ty, rfl, hwt, -, -⟩ := hT m x hm
          have hlt := (List.getElem?_eq_some_iff.mp hm).1
          simp only [Expr.WScoped]
          exact ⟨by omega, hwt⟩
        have hwp : Expr.WScoped (d + n) (PE.instantiateList FV.reverse) :=
          wscoped_instantiateList (Expr.WScoped.mono (by omega) hPw) _ 0 hFw
        refine Runs.bind (hk.defeq s₁ (d + n) bt p' BT _ hs₁ (decodeE_ext hx₁ hbt) hp' hwbt hwp) ?_
        rintro b s₂ - hs₂ hx₂ hdef
        refine Runs.ite (fun hb => ?_) (fun _ => close s₂ hs₂ (hx₁.trans hx₂))
        subst hb
        refine Runs.pure' hs₂ (Or.inr ⟨rfl, rfl, _, decodeE_ext (hx₁.trans hx₂) hWE, hwWE, ?_⟩)
        refine wrap_accepts hT AS STK BT PE v hP hBb hlf ?_ (by rw [hlen]; exact hwrap)
        rw [htk, hlen]
        exact hdef

/-! ## The telescope -/

/-- The pure fold always answers. -/
theorem inferLamsOut_ok (d : Nat) : ∀ (STK : List Expr) (j : Nat) (cur : Expr), ∃ v, inferLamsOut d STK j cur = .ok v
  | [], _, cur => ⟨cur, rfl⟩
  | T :: STK, j, cur => by rw [inferLamsOut]; exact inferLamsOut_ok d STK _ _

/-- The leaf. -/
theorem inferLamsLeafWH_runs (henv : EnvWF env) (hI : IfaceOK P env fe) (hk : RecSpec P env fe k (pureFns .verified eager env))
    {d : Nat} {W t : H} {n : Nat} {fvs : Array H} {stk : List H} {s₀ : RState} {T : Expr} {FV STK : List Expr}
    (hs : KOKL P env fe s₀) (hN : Nest s₀.store fvs.toList d) (ht : s₀.store.decodeE t = some T) (hfv : fvs.toList.map s₀.store.decodeE = FV.map some)
    (hFV : FVsAt d FV) (hT : TeleOK d FV) (hFVn : FV.length = n) (hstk : RawStk s₀.store d FV stk STK) (hn : stk.length = n)
    (hw : Expr.WScoped (d + n) (T.instantiateList FV.reverse)) (hlf : LeafAt d FV (T.instantiateList FV.reverse))
    (hW : WantOK d W s₀.store) :
    Runs P env fe s₀ (inferLamsLeafWH k d W t n fvs stk)
      (fun st res => ∃ v, inferLamsLeaf (pureFns .verified eager env) d T n FV.reverse STK = .ok v ∧ LamAns eager env d W v st res) := by
  unfold inferLamsLeafWH
  refine Runs.bind (hI.instListRevH hs ht hfv) ?_
  rintro ob s₁ - hs₁ hx₁ hob
  refine Runs.bind (hk.infer s₁ (d + n) ob _ hs₁ hob hw) ?_
  rintro bt s₂ - hs₂ hx₂ ⟨BT, hbt, hwbt, hpbt⟩
  have hx := hx₁.trans hx₂
  obtain ⟨v, hv⟩ := inferLamsOut_ok d STK (n - 1) (BT.abstractRange d n)
  have hleaf : inferLamsLeaf (pureFns .verified eager env) d T n FV.reverse STK = .ok v := by
    rw [inferLamsLeaf, hpbt, okB_bind]; exact hv
  have hlen : STK.length = n := by
    obtain ⟨AS, hAS, hP⟩ := hstk.raws
    have := congrArg List.length hAS
    simp at this
    rw [← hP.length, ← this, hn]
  have hwr := inferLams_sound (mode := .verified) (eager := eager) (env := env) 0 T n FV.reverse STK v hlen (by rw [inferLams]; exact hleaf)
  have hpbt' : inferTypeCore .verified eager env (d + n) (T.instantiateList FV.reverse) = .ok BT := hpbt
  rw [hpbt'] at hwr
  have hlfb : LeafAt d FV BT := fun l hl => hlf l (inferTypeCore_fvarLeaves henv hpbt' hw l hl)
  refine (lamLeafTailWH_runs hI hk hs₂ (hN.ext hx) (map_decodeE_ext hx hfv) hFV hT hFVn (RawStk.ext hx hstk) hn hbt hwbt hlfb (hW.ext hx) hv hwr).mono ?_
  exact fun st res _ ha => ⟨v, hleaf, ha⟩

/-- The chained arrows over the telescope's domains are scoped at its depth. -/
theorem RawStk.wrap_scoped {st : Store} {d : Nat} {FV : List Expr} (hFV : FVsAt d FV) : ∀ {stk : List H} {STK : List Expr}, RawStk st d FV stk STK →
    ∀ {bt v : Expr}, Expr.WScoped (d + stk.length) bt → inferLamsWrap d STK (stk.length - 1) bt = .ok v → Expr.WScoped d v
  | [], [], _, bt, v, hw, h => by
    rw [inferLamsWrap] at h
    injection h with h
    subst h
    exact hw
  | [], _ :: _, h, _, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _, _ => h.elim
  | a :: rest, TYO :: REST, ⟨_, hF, hr⟩, bt, v, hw, h => by
    rw [inferLamsWrap, List.length_cons, Nat.add_sub_cancel] at h
    refine RawStk.wrap_scoped hFV hr ?_ h
    simp only [Expr.WScoped]
    exact ⟨hFV.at hF, ConLeche.WScoped.abstract1 0 hw⟩

/-- The telescope's type is scoped at its depth. -/
theorem inferLams_scoped (henv : EnvWF env) {st : Store} {d n fuel : Nat} {stk : List H} {T v : Expr} {FV STK : List Expr} (hFV : FVsAt d FV)
    (hstk : RawStk st d FV stk STK) (hn : stk.length = n) (hw : Expr.WScoped (d + n) (T.instantiateList FV.reverse))
    (h : inferLams (pureFns .verified eager env) d fuel T n FV.reverse STK = .ok v) : Expr.WScoped d v := by
  have h1 := inferLams_sound (mode := .verified) (eager := eager) (env := env) fuel T n FV.reverse STK v (hstk.length.symm.trans hn) h
  obtain ⟨bt, hbt, hF⟩ := bind_okB h1
  subst hn
  exact hstk.wrap_scoped hFV (inferTypeCore_WScoped henv hbt hw) hF

/-- The binder loop. -/
theorem inferLamsWH_loop (henv : EnvWF env) (hI : IfaceOK P env fe) (hk : RecSpec P env fe k (pureFns .verified eager env))
    {d : Nat} {W : H} :
    ∀ (fuel : Nat) {t : H} {n : Nat} {fvs : Array H} {stk : List H} {s₀ : RState} {T : Expr} {FV : List Expr} {STK : List Expr},
      KOKL P env fe s₀ → Nest s₀.store fvs.toList d → s₀.store.decodeE t = some T →
      fvs.toList.map s₀.store.decodeE = FV.map some → FVsAt d FV → TeleOK d FV → FV.length = n →
      RawStk s₀.store d FV stk STK → stk.length = n →
      Expr.WScoped (d + n) (T.instantiateList FV.reverse) → LeafAt d FV (T.instantiateList FV.reverse) → WantOK d W s₀.store →
      Runs P env fe s₀ (inferLamsWH k d W fuel t n fvs stk)
        (fun st res => ∃ v, inferLams (pureFns .verified eager env) d fuel T n FV.reverse STK = .ok v ∧ LamAns eager env d W v st res) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t n fvs stk s₀ T FV STK hs hN ht hfv hFV hT hFVn hstk hn hw hlf hW
    rw [inferLamsWH]
    exact inferLamsLeafWH_runs henv hI hk hs hN ht hfv hFV hT hFVn hstk hn hw hlf hW
  | succ fuel ih =>
    intro t n fvs stk s₀ T FV STK hs hN ht hfv hFV hT hFVn hstk hn hw hlf hW
    rw [inferLamsWH]
    refine Runs.bind_read (fun a s' h => (viewE_ok.mp h).2) ?_
    intro vt hvt
    have hvt' := (viewE_ok.mp hvt).1
    cases vt with
    | lam ty body =>
      obtain ⟨TY, BODY, rfl, hTY, hBODY⟩ := decodeE_view_lam hs.wf ht hvt'
      obtain ⟨hwty, hwbody⟩ := wscoped_open_lam hw
      have hl0 : (Expr.lam TY BODY).instantiateList FV.reverse
          = Expr.lam (TY.instantiateList FV.reverse) (BODY.instantiateList FV.reverse 1) := by rw [Expr.instantiateList]
      rw [hl0] at hw hlf
      simp only [Expr.WScoped] at hw
      have hlty : LeafAt d FV (TY.instantiateList FV.reverse) := fun l hl => hlf l (by simp [Expr.fvarLeaves, hl])
      have hlbody : LeafAt d FV (BODY.instantiateList FV.reverse 1) := fun l hl => hlf l (by simp [Expr.fvarLeaves, hl])
      refine Runs.bind (hI.instListRevH hs hTY hfv) ?_
      rintro tyo s₁ - hs₁ hx₁ htyo
      refine Runs.bind (hk.infer s₁ (d + n) tyo _ hs₁ htyo hwty) ?_
      rintro tty s₂ - hs₂ hx₂ ⟨TTY, htty, hwtty, hptty⟩
      have hbty := ConLecheX86.Hand.Models.InferClosed.pureFns_infer_closed env eager hptty
      refine Runs.bind (hk.whnf s₂ (d + n) tty TTY hs₂ htty hwtty) ?_
      rintro wtty s₃ - hs₃ hx₃ ⟨U0, hU0, -, hpW⟩
      refine Runs.bind_read (fun a s' h => (viewE_ok.mp h).2) ?_
      intro vw hvw
      have hvw' := (viewE_ok.mp hvw).1
      cases vw with
      | sort u =>
        obtain ⟨U, rfl, -⟩ := decodeE_view_sort hs₃.wf hU0 hvw'
        have hx₁₃ := hx₂.trans hx₃
        have hx := hx₁.trans hx₁₃
        have hl : fvs.toList.length = n := by
          have := congrArg List.length hfv
          simp only [List.length_map] at this
          omega
        have hsz : STK.length = n := by
          obtain ⟨AS, hAS, hP⟩ := hstk.raws
          have := congrArg List.length hAS
          simp at this
          rw [← hP.length, ← this, hn]
        refine Runs.withOpen henv hs₃ (decodeE_ext hx₁₃ htyo) hwty (Q' := fun st res => ∃ v, inferLams (pureFns .verified eager env) d (fuel + 1)
          (.lam TY BODY) n FV.reverse STK = .ok v ∧ LamAns eager env d W v st res) (fun fv s₄ hO => ?inside) (fun st res _ hq hkeep => ?outside)
        case outside =>
          obtain ⟨v, h1, h2⟩ := hq
          have hwv : Expr.WScoped d v := inferLams_scoped henv hFV hstk hn (by rw [hl0]; simp only [Expr.WScoped]; exact hw) h1
          exact ⟨v, h1, h2.keep hwv (Nat.le_add_right d n) hkeep⟩
        have hs₄ := hO.ok
        have hD : d + FV.length ≤ d + n := by omega
        have hwT : Expr.WScoped (d + n) TY ∧ Expr.WScoped (d + n) BODY :=
          ⟨wscoped_of_instantiateList _ _ _ hw.1, wscoped_of_instantiateList _ _ _ hw.2⟩
        have hrev : (FV ++ [Expr.fvar (d + n) (TY.instantiateList FV.reverse)]).reverse
            = Expr.fvar (d + n) (TY.instantiateList FV.reverse) :: FV.reverse := by simp
        have hT' : TeleOK d (FV ++ [Expr.fvar (d + n) (TY.instantiateList FV.reverse)]) := by
          have := hT.push (T := TY.instantiateList FV.reverse) (by rw [hFVn]; exact hwty) hbty hlty
          rwa [hFVn] at this
        have hlf' : LeafAt d (FV ++ [Expr.fvar (d + n) (TY.instantiateList FV.reverse)])
            (BODY.instantiateList (Expr.fvar (d + n) (TY.instantiateList FV.reverse) :: FV.reverse)) := by
          have := LeafAt.open hlbody hlty (by rw [hFVn]; exact hw.2) (by rw [hFVn]; exact hwty)
          rw [hFVn] at this
          rwa [Expr.instantiateList_cons]
        refine (ih (t := body) (n := n + 1) (fvs := fvs.push fv) (stk := ty :: stk) (T := BODY)
          (FV := FV ++ [Expr.fvar (d + n) (TY.instantiateList FV.reverse)])
          (STK := TY.instantiateList FV.reverse :: STK)
          hs₄ (by rw [Array.toList_push]; exact (hN.ext hx).snoc (by rw [hl]) hO) (hO.keep hs₃.wf (decodeE_ext hx hBODY) hwT.2)
          ?_ ?_ hT' (by simp [hFVn]) ?_ (by simp [hn]) ?_ (by rw [hrev]; exact hlf') ((hW.ext hx).keep hO hs₃.wf (Nat.le_add_right d n))).mono ?_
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
        · rintro st res - ⟨v, hp, ha⟩
          refine ⟨v, ?_, ha⟩
          rw [hrev] at hp
          rw [inferLams_succ_lam, hptty, okB_bind, hpW, okB_bind]
          exact hp
      | _ => exact Runs.failE'
    | _ =>
      refine (inferLamsLeafWH_runs henv hI hk hs hN ht hfv hFV hT hFVn hstk hn hw hlf hW).mono ?_
      rintro st res - ⟨v, hp, ha⟩
      refine ⟨v, ?_, ha⟩
      rw [inferLams_succ_ne_lam _ (decodeE_not_lam ht hvt' (by intro _ _ h; cases h))]
      exact hp

/-! ## The lambda -/

/-- **`infer_body` at a lambda with a wanted type, against con-leche**: con-leche infers a type `T` of the lambda, and the answer is a handle of
`T` (flag `false`), or the wanted type, accepted by con-leche's comparison with `T` (flag `true`). -/
theorem inferLamWH_runs (henv : EnvWF env) (hI : IfaceOK P env fe) (hk : KnotSpec P env fe eager k)
    {pk : H → RM (Option H)} (hpk : ∀ a s o s', pk a s = .ok (o, s') → s' = s) {d : Nat} {W i : H} {e : Expr}
    {s₀ : RState} (hs : KOKL P env fe s₀) (hd : s₀.store.decodeE i = some e) (hw : Expr.WScoped d e) (hW : WantOK d W s₀.store) :
    Runs P env fe s₀ (inferLamWH pk k d W i)
      (fun st res => ∃ T, Expr.WScoped d T ∧ inferTypeCore .verified eager env d e = .ok T ∧ LamAns eager env d W T st res) := by
  have hr := hk.toRec
  unfold inferLamWH
  refine Runs.viewE_bind (fun v hv => ?_)
  cases v with
  | lam ty b =>
    obtain ⟨Ty, B, rfl, hTy, hB⟩ := decodeE_view_lam hs.wf hd hv
    have hw0 := hw
    rw [Expr.WScoped] at hw; obtain ⟨hwTy, hwB⟩ := hw
    refine Runs.bind (hr.infer s₀ d ty Ty hs hTy hwTy) (fun tty s₁ _ hs₁ hx₁ hT => ?_)
    obtain ⟨TTY, hTTY, hwT, hopT⟩ := hT
    have hbTy := ConLecheX86.Hand.Models.InferClosed.pureFns_infer_closed env eager hopT
    refine Runs.bind (hr.whnf s₁ d tty TTY hs₁ hTTY hwT) (fun wt s₂ _ hs₂ hx₂ hU => ?_)
    obtain ⟨U0, hU0, -, hopW⟩ := hU
    refine Runs.viewE_bind (fun w hvw => ?_)
    have hdw := decodeE_of_view hs₂.wf hvw
    have hx₀₂ := hx₁.trans hx₂
    cases w
    case sort u =>
      simp only at hdw; rw [hdw] at hU0
      obtain ⟨U, -, rfl⟩ := Option.map_eq_some_iff.mp hU0
      have hopen : Runs P env fe s₂ (withOpen d ty fun fv => do
          let n ← nestLenH pk false Cached.peelFuel b 1
          inferLamsWH k d W n b 1 #[fv] [ty])
          (fun st res => ∃ T, Expr.WScoped d T ∧ inferTypeCore .verified eager env d (.lam Ty B) = .ok T ∧ LamAns eager env d W T st res) := ?_
      exact hopen
      refine Runs.withOpen henv hs₂ (decodeE_ext hx₀₂ hTy) hwTy (Q' := fun st res => ∃ T, Expr.WScoped d T ∧
        inferTypeCore .verified eager env d (.lam Ty B) = .ok T ∧ LamAns eager env d W T st res) (fun fv s₃ hO => ?inside)
        (fun st res _ hres hkeep => ?outside)
      case outside =>
        obtain ⟨T, h1, h2, h3⟩ := hres
        exact ⟨T, h1, h2, h3.keep h1 (Nat.le_refl d) hkeep⟩
      have hs₃ := hO.ok
      have hfv := hO.var
      have hwopen1 : Expr.WScoped (d + 1) (B.instantiate1 (.fvar d Ty)) := Expr.WScoped.instantiate1 hwTy 0 hwB
      have hT0 : TeleOK d [] := fun m x h => by simp at h
      have hl0 : ∀ x, LeafAt d [] x := fun x l _ m ty h => by simp at h
      have hT1 : TeleOK d [Expr.fvar d Ty] := by simpa using hT0.push (T := Ty) (by simpa using hwTy) hbTy (hl0 _)
      have hl1 : LeafAt d [Expr.fvar d Ty] (B.instantiate1 (.fvar d Ty)) := by
        simpa using LeafAt.open (hl0 B) (hl0 Ty) (by simpa using hwB) (by simpa using hwTy)
      have hFV : FVsAt d [Expr.fvar d Ty] := by
        intro m hm
        simp only [List.length_singleton, Nat.lt_one_iff] at hm
        subst hm
        exact ⟨Ty, by simp, hwTy⟩
      have hTy3 := hO.keep hs₂.wf (decodeE_ext hx₀₂ hTy) hwTy
      have hstk : RawStk s₃.store d [Expr.fvar d Ty] [ty] [Ty] := ⟨⟨Ty, hTy3, by simp [Expr.instantiateList_nil]⟩, by simp, trivial⟩
      refine Runs.bind_read (fun _ _ h => nestLenH_read hpk _ h) fun nl _ => ?_
      refine (inferLamsWH_loop henv hI hr _ (n := 1) (fvs := #[fv]) (stk := [ty]) (FV := [Expr.fvar d Ty]) (STK := [Ty]) hs₃ hO.nest
        (hO.keep hs₂.wf (decodeE_ext hx₀₂ hB) hwB) (by simp [hfv]) hFV hT1 rfl hstk rfl (by rw [List.reverse_singleton, instList_single]; exact hwopen1)
        (by rw [List.reverse_singleton, instList_single]; exact hl1) ((hW.ext hx₀₂).keep hO hs₂.wf (Nat.le_refl d))).mono (fun st res _ hres => ?_)
      obtain ⟨T, hp, ha⟩ := hres
      rw [List.reverse_singleton] at hp
      have hchain := inferLams_sound _ B 1 [Expr.fvar d Ty] [Ty] T rfl hp
      rw [instList_single] at hchain
      have hop : inferTypeCore .verified eager env d (.lam Ty B) = .ok T := by
        rw [inferTypeCore_unfold]; exact inferBody_lam hopT hopW hchain
      exact ⟨T, inferTypeCore_WScoped henv hop hw0, hop, ha⟩
    all_goals exact Runs.failE'
  | _ => exact Runs.failE'

/-- **The slot's triple**: `inferLamWH` as the bodies' inference with a wanted type (`Bodies.inferW`), in both towers. -/
theorem inferLamWH_specW {P env : Env} {fe : EnvV} {eager : Bool} {k : KnotH} (henv : EnvWF env)
    (hk : KnotSpec P env fe eager k) :
    BodySpecW P env fe (fun d e p => inferLamWH (probeU fe eager .infer) k d p e) (inferTypeCore .verified eager env)
      (isDefEqCore .verified eager env) := by
  intro s₀ d i p e ep hs hi hp hw hwp
  rw [triple_iff_run]
  intro v s' hr
  obtain ⟨hk', hx, T, hT, hop, hA⟩ :=
    (inferLamWH_runs henv ifaceOK_holds hk probeU_read hs hi hw (Or.inr ⟨ep, hp, hwp⟩)) v s' hr
  refine ⟨hk', hx, T, hT, hop, ?_, ?_⟩
  · intro hf
    rcases hA with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · rw [hf] at h; exact Bool.noConfusion h
  · intro ht
    rcases hA with ⟨h, -⟩ | ⟨-, h1, WE, h2, -, h3⟩
    · rw [ht] at h; exact Bool.noConfusion h
    · rw [decodeE_ext hx hp] at h2
      cases h2
      exact ⟨h1, h3⟩

end ConLecheX86.Link
