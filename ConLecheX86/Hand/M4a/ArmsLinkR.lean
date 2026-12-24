module

public import ConLecheX86.M4a.ArmsLink
public import ConLecheX86.M4a.WalksLink
public import ConLecheX86.Hand.Model.ResolveMark
public import ConLecheX86.Hand.M4a.MarkOK

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms

variable {C : CoreI} {KOK : Env → Env → EnvV → C.CS → Prop}

/-- **An accepted constant check at a view is the pure check's accept** at the environment the view
denotes; the core's invariant is kept and the store only grows. -/
theorem checkConstantValAt_linkR (hC : CoreSpec C KOK) {K : ColdI C} (hK : ColdSpec C KOK K) (hM : MarkOK C KOK)
    {P env : Env} {V : EnvV} {c c' : C.CS} {cv : CValH} {v : ConstantVal} {aO aR aS : Bool}
    (henv : EnvWF env) (hk : KOK P env V c) (hres : V.ovl = [] → (C.store c).ResOK env)
    (hd : (C.store c).decCV cv = some v)
    (h : checkConstantValAtR C K V cv aO aR aS c = .ok ((), c')) :
    KOK P env V c' ∧ (C.store c).Ext (C.store c') ∧ pureCCV env v aO aR aS = .ok () ∧
      resolves env v.type = true := by
  have hwf := hC.wf hk
  have hV := hC.view hk
  have hwk := hV.wk
  obtain ⟨hN, hPs, hT⟩ := decCV_parts hd
  unfold checkConstantValAtR at h
  simp only at h
  split at h
  · exact nomatch h
  next hfind =>
  split at h
  · exact nomatch h
  next hop =>
  split at h
  · exact nomatch h
  next hred =>
  split at h
  · exact nomatch h
  next hsorry =>
  split at h
  · exact nomatch h
  · exact nomatch h
  next hlit =>
  split at h
  · exact nomatch h
  next hnd =>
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
  obtain ⟨hcr, -, -, -, -, -, hx1⟩ := resMarkH_spec hwf hV hres rfl rfl hT hrun
  have hk1 := hM.run hk hT hrun
  have hx1' : (C.store c).Ext (C.store (C.withStore c st1)) := by rw [hC.store_with]; exact hx1
  have hT1 := decodeE_ext hx1' hT
  split at h
  · exact nomatch h
  next ty c2 hinf =>
  split at h
  · exact nomatch h
  next u c3 hens =>
  obtain rfl : c3 = c' := (Prod.mk.inj (Except.ok.inj h)).2
  have fFind := findV_none_iff hV hN (by simpa using hfind)
  have fOp : (natOpName v.name && !aO) = false := by
    rw [← natOpNameH_iff hwf hwk hN]; simpa using hop
  have fRed : (reduceOpNames.contains v.name && !aR) = false := by
    rw [← reduceOpNamesH_iff hwf hwk hN]; simpa using hred
  have fSorry : (sorryAxNameAt v.name && !aS) = false := by
    rw [← sorryAxNameAtH_iff hwf hwk hN]; simpa using hsorry
  have fLit : litShapeOk (.axiomInfo v) = true := (hK.litShapeOkH hwf hwk hd hlit).symm
  have fNd : Name.nodup v.levelParams = true := by
    rw [← hK.nodupH hwf hPs]; simpa using hnd
  have fCl : v.type.looseBVarsBounded 0 = true := (hK.closedH hwf hT hcl).symm
  have fFv : v.type.hasFvar = false := by
    rw [← hK.hasFvarH hwf hT]; simpa using hfv
  have fLp : v.type.allLevelParamsDefined v.levelParams = true :=
    (hK.allLPDefinedH hwf hT hPs hlp).symm
  have fRes : v.type.constsResolve env = true := constsResolve_of_resolves hcr.symm
  have hsc : Expr.WScoped 0 v.type := Expr.WScoped.of_not_hasFvar fFv
  obtain ⟨hk2, hx2, tyE, htyE, htysc, hinfP⟩ := hC.infer henv hk1 hT1 hsc hinf
  obtain ⟨hk3, hx3, uL, _, hensP⟩ := hC.ensureSort henv hk2 htyE htysc hens
  refine ⟨hk3, hx1'.trans (hx2.trans hx3), ?_, hcr.symm⟩
  simp only [pureCCV, checkConstantVal, fFind, fOp, fRed, fSorry, fLit, fNd, fCl, fFv, fLp, fRes,
    hinfP, hensP]
  simp [hensP, bind, Except.bind, pure, Except.pure]

end ConLecheX86.Link
