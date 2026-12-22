module

public import ConLecheX86.M4a.ModelLink
public import ConLecheX86.M4a.InstallLink

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms

variable {C : CoreI} {KOK : Env → Env → EnvV → C.CS → Prop} {K : ColdI C}

theorem decD_defn {st : Store} {cv : CValH} {x : Handle} {hint : ReducibilityHint} {d : Declaration}
    (h : st.decD (.defnDecl cv x hint) = some d) :
    ∃ v e, st.decCV cv = some v ∧ st.decodeE x = some e ∧ d = .defnDecl v e hint := by
  simp only [Store.decD, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨v, hv, e, he, rfl⟩ := h
  exact ⟨v, e, hv, he, rfl⟩

theorem decD_thm {st : Store} {cv : CValH} {x : Handle} {d : Declaration}
    (h : st.decD (.thmDecl cv x) = some d) :
    ∃ v e, st.decCV cv = some v ∧ st.decodeE x = some e ∧ d = .thmDecl v e := by
  simp only [Store.decD, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨v, hv, e, he, rfl⟩ := h
  exact ⟨v, e, hv, he, rfl⟩

theorem decD_opaque {st : Store} {cv : CValH} {x : Handle} {d : Declaration}
    (h : st.decD (.opaqueDecl cv x) = some d) :
    ∃ v e, st.decCV cv = some v ∧ st.decodeE x = some e ∧ d = .opaqueDecl v e := by
  simp only [Store.decD, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨v, hv, e, he, rfl⟩ := h
  exact ⟨v, e, hv, he, rfl⟩

theorem decD_axiom {st : Store} {cv : CValH} {d : Declaration}
    (h : st.decD (.axiomDecl cv) = some d) : ∃ v, st.decCV cv = some v ∧ d = .axiomDecl v := by
  simp only [Store.decD, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨v, hv, rfl⟩ := h
  exact ⟨v, hv, rfl⟩

theorem decD_quot {st : Store} {k : QuotKind} {cv : CValH} {d : Declaration}
    (h : st.decD (.quotDecl k cv) = some d) : ∃ v, st.decCV cv = some v ∧ d = .quotDecl k v := by
  simp only [Store.decD, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨v, hv, rfl⟩ := h
  exact ⟨v, hv, rfl⟩

/-! ## A lifted core run -/

theorem liftC_ok {α : Type} {m : WM C.CS α} {σ σ' : DS C} {a : α} (h : liftC C m σ = .ok (a, σ')) :
    ∃ c', m σ.core = .ok (a, c') ∧ σ' = { σ with core := c' } := by
  unfold liftC at h
  split at h
  next a' c' hm =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨c', hm, rfl⟩
  · exact nomatch h

/-- A core call with the next pin state (`pinC`): both written back. -/
theorem pinC_ok {m : WM C.CS Pins.PinSt} {σ σ' : DS C} (h : pinC C m σ = .ok ((), σ')) :
    ∃ p c', m σ.core = .ok (p, c') ∧ σ' = { σ with core := c', pst := p } := by
  unfold pinC at h
  split at h
  next p c' hm =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨p, c', hm, rfl⟩
  · exact nomatch h

/-! ## The pure constant check's accept -/

theorem pureCCV_fresh {env : Env} {v : ConstantVal} {aO aR aS : Bool}
    (h : pureCCV env v aO aR aS = .ok ()) : env.find? v.name = none := by
  unfold pureCCV checkConstantVal at h
  cases hf : env.find? v.name with
  | none => rfl
  | some c => simp [hf, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

theorem pureCCV_noFvar {env : Env} {v : ConstantVal} {aO aR aS : Bool}
    (h : pureCCV env v aO aR aS = .ok ()) : v.type.hasFvar = false := by
  unfold pureCCV checkConstantVal at h
  cases hfv : v.type.hasFvar with
  | false => rfl
  | true =>
    simp only [hfv, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, ↓reduceIte] at h
    repeat' split at h
    all_goals exact nomatch h

/-! ## The parts at the boundary view -/

/-- **LINK of `checkConstantValM`** (the boundary view; the R bits at `P` from `CoreSpec.res`). -/
theorem checkConstantValM_link (hC : CoreSpec C KOK) (hK : ColdSpec C KOK K) {P : Env} {σ σ' : DS C}
    {cv : CValH} {v : ConstantVal} {aO aR aS : Bool} (henv : EnvWF P) (hk : KOK P P (view σ) σ.core)
    (hd : (C.store σ.core).decCV cv = some v) (h : checkConstantValM C K cv aO aR aS σ = .ok ((), σ')) :
    σ' = { σ with core := σ'.core } ∧ KOK P P (view σ) σ'.core ∧
      (C.store σ.core).Ext (C.store σ'.core) ∧ pureCCV P v aO aR aS = .ok () ∧ resolves P v.type = true := by
  unfold checkConstantValM at h
  obtain ⟨c', hm, rfl⟩ := liftC_ok h
  obtain ⟨hk', hx, hp, hr⟩ := checkConstantValAt_link hC hK henv hk (fun _ => hC.res hk) hd hm
  exact ⟨rfl, hk', hx, hp, hr⟩

/-- The pure value checks shared by `checkDefnVal`, `checkOpaqueVal` and the second half of
`checkThmVal`. -/
structure ValueFacts (env : Env) (v : ConstantVal) (e : Expr) : Prop where
  closed : e.looseBVarsBounded 0 = true
  noFvar : e.hasFvar = false
  lps : e.allLevelParamsDefined v.levelParams = true
  /-- the constants resolve, `Char.ofNat` asked at a string literal -/
  res : resolves env e = true
  ty : ∃ vt, (pureOps .verified).inferType env 0 e = .ok vt ∧
    (pureOps .verified).isDefEq env 0 vt v.type = .ok true

/-- **LINK of `valueM`.** The declared type is well scoped at 0 (from the constant check's accept). -/
theorem valueM_link (hC : CoreSpec C KOK) (hK : ColdSpec C KOK K) {P : Env} {σ σ' : DS C}
    {cv : CValH} {v : ConstantVal} {x : Handle} {e : Expr} (henv : EnvWF P)
    (hk : KOK P P (view σ) σ.core) (hd : (C.store σ.core).decCV cv = some v)
    (hx : (C.store σ.core).decodeE x = some e) (hT : v.type.hasFvar = false)
    (h : valueM C K cv x σ = .ok ((), σ')) :
    σ' = { σ with core := σ'.core } ∧ KOK P P (view σ) σ'.core ∧
      (C.store σ.core).Ext (C.store σ'.core) ∧ ValueFacts P v e := by
  have hwf := hC.wf hk
  have hV := hC.view hk
  have hwk := hV.wk
  obtain ⟨_, hPs, hTy⟩ := decCV_parts hd
  unfold valueM at h
  simp only at h
  split at h
  · exact nomatch h
  · exact nomatch h
  next hcl =>
  split at h
  · exact nomatch h
  next hfv =>
  split at h
  · exact nomatch h
  · exact nomatch h
  next hlp =>
  split at h
  · exact nomatch h
  next c1 hr =>
  have hc1 : c1 = σ.core ∧ K.constsResolveH (C.store σ.core) (EnvV.ofT σ.env σ.wk)
      (natLitStored P) (strLitKept P, byteLitStored P) x = some true := by
    unfold resolveAt at hr
    simp only [natLitH_eq hwf hwk hV, litFlagsH_eq hwf hwk hV] at hr
    split at hr
    · next hh => exact ⟨((Prod.mk.inj (Except.ok.inj hr)).2).symm, hh⟩
    · exact nomatch hr
    · exact nomatch hr
  obtain ⟨rfl, hcr⟩ := hc1
  split at h
  · exact nomatch h
  next vt c2 hinf =>
  split at h
  · exact nomatch h
  · exact nomatch h
  next c3 hdq =>
  obtain rfl := (Prod.mk.inj (Except.ok.inj h)).2
  have fCl : e.looseBVarsBounded 0 = true := (hK.closedH hwf hx hcl).symm
  have fFv : e.hasFvar = false := by
    rw [← hK.hasFvarH hwf hx]; simpa using hfv
  have fLp : e.allLevelParamsDefined v.levelParams = true :=
    (hK.allLPDefinedH hwf hx hPs hlp).symm
  have fRes : resolves P e = true :=
    (hK.constsResolveH hwf hV (fun _ => hC.res hk) hx hcr).symm
  have hsc : Expr.WScoped 0 e := Expr.WScoped.of_not_hasFvar fFv
  have hTsc : Expr.WScoped 0 v.type := Expr.WScoped.of_not_hasFvar hT
  obtain ⟨hk2, hx2, tyE, htyE, htysc, hinfP⟩ := hC.infer henv hk hx hsc hinf
  obtain ⟨hk3, hx3, hdqP⟩ :=
    hC.defeq henv hk2 htyE (decodeE_ext hx2 hTy) htysc hTsc hdq
  exact ⟨rfl, hk3, hx2.trans hx3, ⟨fCl, fFv, fLp, fRes, tyE, hinfP, hdqP⟩⟩

/-- The pure proposition test of `checkThmVal`. -/
def PropFacts (env : Env) (v : ConstantVal) : Prop :=
  ∃ s u, (pureOps .verified).inferType env 0 v.type = .ok s ∧
    (pureOps .verified).ensureSort env 0 s = .ok u ∧ Level.isEquiv u .zero = true

/-- **LINK of `propM`** (the zero level interned with M1's `mkLZero`: a `Grows` step, `CoreSpec.grow`). -/
theorem propM_link (hC : CoreSpec C KOK) {P : Env} {σ σ' : DS C} {cv : CValH} {v : ConstantVal}
    (henv : EnvWF P) (hk : KOK P P (view σ) σ.core) (hd : (C.store σ.core).decCV cv = some v)
    (hT : v.type.hasFvar = false) (h : propM C cv σ = .ok ((), σ')) :
    σ' = { σ with core := σ'.core } ∧ KOK P P (view σ) σ'.core ∧
      (C.store σ.core).Ext (C.store σ'.core) ∧ PropFacts P v := by
  obtain ⟨_, _, hTy⟩ := decCV_parts hd
  unfold propM at h
  simp only at h
  split at h
  · exact nomatch h
  next ty c1 hinf =>
  split at h
  · exact nomatch h
  next u c2 hens =>
  split at h
  · exact nomatch h
  next z st3 hz =>
  split at h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  next c4 hiso =>
  obtain rfl := (Prod.mk.inj (Except.ok.inj h)).2
  have hTsc : Expr.WScoped 0 v.type := Expr.WScoped.of_not_hasFvar hT
  obtain ⟨hk1, hx1, tyE, htyE, htysc, hinfP⟩ := hC.infer henv hk hTy hTsc hinf
  obtain ⟨hk2, hx2, uL, huL, hensP⟩ := hC.ensureSort henv hk1 htyE htysc hens
  have hwf2 := hC.wf hk2
  obtain ⟨hwf3, hx3, hz0⟩ := mkLZero_spec hwf2 hz
  have hgr : Kept.Grows (C.store c2) st3 := Kept.intern_grows (v := .l .zero) hwf2 trivial hz
  have hk3 := hC.grow hk2 hgr hwf3
  have hu3 : (C.store (C.withStore c2 st3)).decodeL u = some uL := by
    rw [hC.store_with]; exact decodeL_ext hx3 huL
  have hz3 : (C.store (C.withStore c2 st3)).decodeL z = some .zero := by
    rw [hC.store_with]; exact hz0
  obtain ⟨hk4, hx4, hisoP⟩ := hC.isEquivL hk3 hu3 hz3 hiso
  rw [hC.store_with] at hx4
  exact ⟨rfl, hk4, hx1.trans (hx2.trans (hx3.trans hx4)), ⟨tyE, uL, hinfP, hensP, (Option.some.inj hisoP).symm⟩⟩

/-! ## The pure value checks from the facts -/

theorem checkDefnVal_ok {env : Env} {v : ConstantVal} {e : Expr} {hint : ReducibilityHint}
    (hf : ValueFacts env v e) :
    checkDefnVal (pureOps .verified) env v e hint = .ok ⟨.defnInfo v e hint :: env.consts, env.tables⟩ := by
  obtain ⟨hcl, hfv, hlp, hresT, vt, hinf, hdq⟩ := hf
  have hres := constsResolve_of_resolves hresT
  simp only [checkDefnVal, hcl, hfv, hlp, hres, hinf]
  simp [hdq, bind, Except.bind, pure, Except.pure]

theorem checkOpaqueVal_ok {env : Env} {v : ConstantVal} {e : Expr} (hf : ValueFacts env v e) :
    checkOpaqueVal (pureOps .verified) env v e = .ok ⟨.axiomInfo v :: env.consts, env.tables⟩ := by
  obtain ⟨hcl, hfv, hlp, hresT, vt, hinf, hdq⟩ := hf
  have hres := constsResolve_of_resolves hresT
  simp only [checkOpaqueVal, hcl, hfv, hlp, hres, hinf]
  simp [hdq, bind, Except.bind, pure, Except.pure]

theorem checkThmVal_ok {env : Env} {v : ConstantVal} {e : Expr} (hp : PropFacts env v)
    (hf : ValueFacts env v e) :
    checkThmVal (pureOps .verified) env v e = .ok ⟨.thmInfo v :: env.consts, env.tables⟩ := by
  obtain ⟨s, u, hinfT, hens, hiso⟩ := hp
  obtain ⟨hcl, hfv, hlp, hresT, vt, hinf, hdq⟩ := hf
  have hres := constsResolve_of_resolves hresT
  simp only [checkThmVal, hinfT]
  simp [hens, hiso, hcl, hfv, hlp, hres, hinf, hdq, bind, Except.bind, pure, Except.pure]

end ConLecheX86.Link
