module

public import ConLecheX86.M4a.ArmsParts
public import ConLecheX86.Hand.M4a.ArmsLinkR

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms

variable {C : CoreI} {KOK : Env → Env → EnvV → C.CS → Prop} {K : ColdI C}

/-- **LINK of `checkConstantValMR`** (the boundary view; the R bits at `P` from `CoreSpec.res`). -/
theorem checkConstantValM_linkR (hC : CoreSpec C KOK) (hK : ColdSpec C KOK K) (hM : MarkOK C KOK) {P : Env} {σ σ' : DS C}
    {cv : CValH} {v : ConstantVal} {aO aR aS : Bool} (henv : EnvWF P) (hk : KOK P P (view σ) σ.core)
    (hd : (C.store σ.core).decCV cv = some v) (h : checkConstantValMR C K cv aO aR aS σ = .ok ((), σ')) :
    σ' = { σ with core := σ'.core } ∧ KOK P P (view σ) σ'.core ∧
      (C.store σ.core).Ext (C.store σ'.core) ∧ pureCCV P v aO aR aS = .ok () ∧ resolves P v.type = true := by
  unfold checkConstantValMR at h
  obtain ⟨c', hm, rfl⟩ := liftC_ok h
  obtain ⟨hk', hx, hp, hr⟩ := checkConstantValAt_linkR hC hK hM henv hk (fun _ => hC.res hk) hd hm
  exact ⟨rfl, hk', hx, hp, hr⟩

/-- **LINK of `valueMR`.** The declared type is well scoped at 0 (from the constant check's accept). -/
theorem valueM_linkR (hC : CoreSpec C KOK) (hK : ColdSpec C KOK K) (hM : MarkOK C KOK) {P : Env} {σ σ' : DS C}
    {cv : CValH} {v : ConstantVal} {x : Handle} {e : Expr} (henv : EnvWF P)
    (hk : KOK P P (view σ) σ.core) (hd : (C.store σ.core).decCV cv = some v)
    (hx : (C.store σ.core).decodeE x = some e) (hT : v.type.hasFvar = false)
    (h : valueMR C K cv x σ = .ok ((), σ')) :
    σ' = { σ with core := σ'.core } ∧ KOK P P (view σ) σ'.core ∧
      (C.store σ.core).Ext (C.store σ'.core) ∧ ValueFacts P v e := by
  have hwf := hC.wf hk
  have hV := hC.view hk
  have hwk := hV.wk
  obtain ⟨_, hPs, hTy⟩ := decCV_parts hd
  unfold valueMR at h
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
  obtain ⟨st1, hrun, rfl⟩ := resolveAtR_store hr
  rw [natLitH_eq hwf hwk hV, litFlagsH_eq hwf hwk hV] at hrun
  obtain ⟨hcr, -, -, -, -, -, hx1⟩ := resMarkH_spec hwf hV (fun _ => hC.res hk) rfl rfl hx hrun
  have hk1 := hM.run hk hx hrun
  have hx1' : (C.store σ.core).Ext (C.store (C.withStore σ.core st1)) := by rw [hC.store_with]; exact hx1
  have hx1d := decodeE_ext hx1' hx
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
  have fRes : resolves P e = true := hcr.symm
  have hsc : Expr.WScoped 0 e := Expr.WScoped.of_not_hasFvar fFv
  have hTsc : Expr.WScoped 0 v.type := Expr.WScoped.of_not_hasFvar hT
  obtain ⟨hk2, hx2, tyE, htysc, hinfP, hflagF, hflagT⟩ :=
    hC.inferVal henv hk1 hx1d (decodeE_ext hx1' hTy) hsc hTsc hinf
  have hTy2 := decodeE_ext (hx1'.trans hx2) hTy
  rcases Bool.eq_false_or_eq_true ‹Bool› with hb | hb
  · obtain ⟨rfl, hdqP⟩ := hflagT hb
    obtain ⟨hk3, hx3, -⟩ := hC.defeq henv hk2 hTy2 hTy2 hTsc hTsc hdq
    exact ⟨rfl, hk3, hx1'.trans (hx2.trans hx3), ⟨fCl, fFv, fLp, fRes, tyE, hinfP, hdqP⟩⟩
  · obtain ⟨hk3, hx3, hdqP⟩ := hC.defeq henv hk2 (hflagF hb) hTy2 htysc hTsc hdq
    exact ⟨rfl, hk3, hx1'.trans (hx2.trans hx3), ⟨fCl, fFv, fLp, fRes, tyE, hinfP, hdqP⟩⟩

end ConLecheX86.Link
