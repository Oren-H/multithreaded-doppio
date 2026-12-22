module

public import ConLecheX86.M4a.ArmLinks
public import ConLecheX86.Hand.M4a.ArmsPartsR

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms

variable {C : CoreI} {KOK : Env → Env → EnvV → C.CS → Prop}

variable (C) (K : ColdI C) (indArm : List CInfoH → Nat → AM C Unit)

theorem defnM_linkR (hC : CoreSpec C KOK) (hK : ColdSpec C KOK K) (hM : MarkOK C KOK) {cv : CValH} {v : Handle}
    {hint : ReducibilityHint} : ArmOK C KOK (defnMR C K cv v hint) (.defnDecl cv v hint) := by
  intro σ σ' P d hB hpn hd h hbd hf
  obtain ⟨vv, e, hcv, he, rfl⟩ := decD_defn hd
  unfold defnMR at h
  split at h
  · exact nomatch h
  next σ1 h1 =>
  obtain ⟨hσ1, hk1, hx1, hccv, hrty⟩ := checkConstantValM_linkR hC hK hM hB.envWF hB.kok hcv h1
  obtain ⟨c1, rfl⟩ : ∃ c1, σ1 = { σ with core := c1 } := ⟨_, hσ1⟩
  have hT := pureCCV_noFvar hccv
  split at h
  · exact nomatch h
  next σ2 h2 =>
  obtain ⟨hσ2, hk2, hx2, hval⟩ :=
    valueM_linkR (σ := { σ with core := c1 }) hC hK hM hB.envWF hk1 (decCV_ext hx1 hcv)
      (decodeE_ext hx1 he) hT h2
  obtain ⟨c2, rfl⟩ : ∃ c2, σ2 = { σ with core := c2 } := ⟨_, hσ2⟩
  have hx12 := hx1.trans hx2
  exact defnTail_link C K hC hK hB hpn hcv he hk2 hx12 hccv hrty hval h hf

theorem thmM_linkR (hC : CoreSpec C KOK) (hK : ColdSpec C KOK K) (hM : MarkOK C KOK) {cv : CValH} {v : Handle} :
    ArmOK C KOK (thmMR C K cv v) (.thmDecl cv v) := by
  intro σ σ' P d hB hpn hd h hbd hf
  obtain ⟨vv, e, hcv, he, rfl⟩ := decD_thm hd
  unfold thmMR at h
  split at h
  · exact nomatch h
  next σ1 h1 =>
  obtain ⟨hσ1, hk1, hx1, hccv, hrty⟩ := checkConstantValM_linkR hC hK hM hB.envWF hB.kok hcv h1
  obtain ⟨c1, rfl⟩ : ∃ c1, σ1 = { σ with core := c1 } := ⟨_, hσ1⟩
  have hT := pureCCV_noFvar hccv
  split at h
  · exact nomatch h
  next σ2 h2 =>
  obtain ⟨hσ2, hk2, hx2, hprop⟩ :=
    propM_link (σ := { σ with core := c1 }) hC hB.envWF hk1 (decCV_ext hx1 hcv) hT h2
  obtain ⟨c2, rfl⟩ : ∃ c2, σ2 = { σ with core := c2 } := ⟨_, hσ2⟩
  split at h
  · exact nomatch h
  next σ3 h3 =>
  obtain ⟨hσ3, hk3, hx3, hval⟩ :=
    valueM_linkR (σ := { σ with core := c2 }) hC hK hM hB.envWF hk2 (decCV_ext (hx1.trans hx2) hcv)
      (decodeE_ext (hx1.trans hx2) he) hT h3
  obtain ⟨c3, rfl⟩ : ∃ c3, σ3 = { σ with core := c3 } := ⟨_, hσ3⟩
  have hx13 := hx1.trans (hx2.trans hx3)
  have hci : (C.store c3).decCI (.thmInfo cv) = some (.thmInfo vv) := by
    simp [Store.decCI, decCV_ext hx13 hcv]
  have hpure : checkDeclKind (pureOps .verified) σ.pins P (.thmDecl vv e) =
      .ok (push1 P (.thmInfo vv)) := by
    simp only [pureCCV] at hccv
    simp only [checkDeclKind, hccv, checkThmVal_ok hprop hval]
    rfl
  exact installH_finish C hC hB hk3 hx13 hci (pureCCV_fresh hccv) hpure
    (fun _ => constResT_plain (push1_mono (pureCCV_fresh hccv)) hrty (fun _ _ _ he => nomatch he)
      (fun _ _ _ _ _ he => nomatch he)) h hf

theorem opaqueM_linkR (hC : CoreSpec C KOK) (hK : ColdSpec C KOK K) (hM : MarkOK C KOK) {cv : CValH} {v : Handle} :
    ArmOK C KOK (opaqueMR C K cv v) (.opaqueDecl cv v) := by
  intro σ σ' P d hB hpn hd h hbd hf
  obtain ⟨vv, e, hcv, he, rfl⟩ := decD_opaque hd
  unfold opaqueMR at h
  split at h
  · exact nomatch h
  next σ1 h1 =>
  obtain ⟨hσ1, hk1, hx1, hccv, hrty⟩ := checkConstantValM_linkR hC hK hM hB.envWF hB.kok hcv h1
  obtain ⟨c1, rfl⟩ : ∃ c1, σ1 = { σ with core := c1 } := ⟨_, hσ1⟩
  have hT := pureCCV_noFvar hccv
  split at h
  · exact nomatch h
  next σ2 h2 =>
  obtain ⟨hσ2, hk2, hx2, hval⟩ :=
    valueM_linkR (σ := { σ with core := c1 }) hC hK hM hB.envWF hk1 (decCV_ext hx1 hcv)
      (decodeE_ext hx1 he) hT h2
  obtain ⟨c2, rfl⟩ : ∃ c2, σ2 = { σ with core := c2 } := ⟨_, hσ2⟩
  have hx12 := hx1.trans hx2
  have hci2 : (C.store c2).decCI (.axiomInfo cv) = some (.axiomInfo vv) := by
    simp [Store.decCI, decCV_ext hx12 hcv]
  have hN2 := (decCV_parts (decCV_ext hx12 hcv)).1
  have hwf2 := hC.wf hk2
  have hwk2 : WkOK (C.store c2) σ.wk := (hC.view hk2).wk
  have hpureOf : (reduceOpNames.contains vv.name = true →
      checkReducePin (pureOps .verified) P ⟨.axiomInfo vv :: P.consts, P.tables⟩ vv.name e = .ok ()) →
      checkDeclKind (pureOps .verified) σ.pins P (.opaqueDecl vv e) = .ok (push1 P (.axiomInfo vv)) := by
    intro hred
    simp only [pureCCV] at hccv
    simp only [checkDeclKind, hccv, checkOpaqueVal_ok hval]
    cases hc : reduceOpNames.contains vv.name
    · rfl
    · simp [hred hc, Bind.bind, Except.bind, Pure.pure, Except.pure]
  dsimp only at h
  cases hrr : reduceOpNamesH σ.wk cv.name
  · simp only [hrr, Bool.false_eq_true, ↓reduceIte] at h
    refine installH_finish C hC hB hk2 hx12 hci2 (pureCCV_fresh hccv) (hpureOf fun hc => ?_)
      (fun _ => constResT_plain (push1_mono (pureCCV_fresh hccv)) hrty (fun _ _ _ he => nomatch he)
      (fun _ _ _ _ _ he => nomatch he)) h hf
    rw [reduceOpNamesH_iff hwf2 hwk2 hN2] at hrr
    rw [hrr] at hc; cases hc
  · simp only [hrr, ↓reduceIte] at h
    split at h
    · exact nomatch h
    next σ3 h3 =>
    obtain ⟨c3, hrun, rfl⟩ := liftC_ok h3
    obtain ⟨hk3, hx3, hpin⟩ := hK.reducePinH hB.envWF hk2 hci2 (decodeE_ext hx12 he)
      (by rw [← reduceOpNamesH_iff hwf2 hwk2 hN2]; exact hrr) hval.noFvar hrun
    exact installH_finish C hC hB hk3 (hx12.trans hx3) (decCI_ext hx3 hci2) (pureCCV_fresh hccv)
      (hpureOf fun _ => hpin)
      (fun _ => constResT_plain (push1_mono (pureCCV_fresh hccv)) hrty (fun _ _ _ he => nomatch he)
      (fun _ _ _ _ _ he => nomatch he)) h hf

theorem axiomM_linkR (hC : CoreSpec C KOK) (hK : ColdSpec C KOK K) (hM : MarkOK C KOK) {cv : CValH} :
    ArmOK C KOK (axiomMR C K cv) (.axiomDecl cv) := by
  intro σ σ' P d hB hpn hd h hbd hf
  obtain ⟨vv, hcv, rfl⟩ := decD_axiom hd
  have hwf := hC.wf hB.kok
  have hwk : WkOK (C.store σ.core) σ.wk := (hC.view hB.kok).wk
  have hN := (decCV_parts hcv).1
  unfold axiomMR at h
  split at h
  next hq =>
    have hname : vv.name = quotSoundName := (nameIs_eq hwf hwk hN _).mp hq
    exact quotM_gen C K hC hK hB hcv (by simp [checkDeclKind, hname]) h hf
  next hq =>
  have hname : ¬ vv.name = quotSoundName := fun e => hq ((nameIs_eq hwf hwk hN _).mpr e)
  split at h
  · exact nomatch h
  next σ1 h1 =>
  obtain ⟨hσ1, hk1, hx1, hccv, hrty⟩ := checkConstantValM_linkR hC hK hM hB.envWF hB.kok hcv h1
  obtain ⟨c1, rfl⟩ : ∃ c1, σ1 = { σ with core := c1 } := ⟨_, hσ1⟩
  dsimp only at h
  have hcv1 := decCV_ext hx1 hcv
  have hwf1 := hC.wf hk1
  have hV1 : EnvOKV (C.store c1) (view σ) P := hC.view hk1
  have hwk1 : WkOK (C.store c1) σ.wk := hV1.wk
  have hN1 := (decCV_parts hcv1).1
  have hci1 : (C.store c1).decCI (.axiomInfo cv) = some (.axiomInfo vv) := by
    simp [Store.decCI, hcv1]
  have hfresh := pureCCV_fresh hccv
  simp only [pureCCV] at hccv
  have hfin := fun (hpure : checkDeclKind (pureOps .verified) σ.pins P (.axiomDecl vv) =
      .ok (push1 P (.axiomInfo vv))) (h : installH C (.axiomInfo cv) { σ with core := c1 } = .ok ((), σ')) =>
    installH_finish C hC hB hk1 hx1 hci1 hfresh hpure
      (fun _ => constResT_plain (push1_mono hfresh) hrty (fun _ _ _ he => nomatch he)
      (fun _ _ _ _ _ he => nomatch he)) h hf
  split at h
  · exact nomatch h
  next hs =>
    have fs : stdAxiomOk P vv = true := (hK.stdAxiomOkH hwf1 hV1 hcv1 hs).symm
    exact hfin (by simp [checkDeclKind, hname, hccv, fs, Bind.bind, Except.bind, Pure.pure,
      Except.pure]) h
  next hs =>
  have fs : stdAxiomOk P vv = false := (hK.stdAxiomOkH hwf1 hV1 hcv1 hs).symm
  split at h
  next htc =>
    have htn : vv.name = trustCompilerName := (nameIs_eq hwf1 hwk1 hN1 _).mp htc
    split at h
    · exact nomatch h
    next ht =>
      have ft : trustCompilerOk P vv = true := (hK.trustCompilerOkH hwf1 hV1 hcv1 ht).symm
      exact hfin (by simp [checkDeclKind, hname, hccv, fs, eq_true htn, ft, Bind.bind, Except.bind,
        Pure.pure, Except.pure]) h
    · exact nomatch h
  next htc =>
  have htn : ¬ vv.name = trustCompilerName := fun e => htc ((nameIs_eq hwf1 hwk1 hN1 _).mpr e)
  split at h
  next hor =>
    have hon : vv.name = ofReduceNatName ∨ vv.name = ofReduceBoolName := by
      rcases Bool.or_eq_true_iff.mp hor with h' | h'
      · exact .inl ((nameIs_eq hwf1 hwk1 hN1 _).mp h')
      · exact .inr ((nameIs_eq hwf1 hwk1 hN1 _).mp h')
    split at h
    · exact nomatch h
    next ho =>
      have fo : ofReduceAxOk P vv = true := (hK.ofReduceAxOkH hwf1 hV1 hcv1 ho).symm
      exact hfin (by simp [checkDeclKind, hname, hccv, fs, htn, eq_true hon, fo, Bind.bind, Except.bind,
        Pure.pure, Except.pure]) h
    · exact nomatch h
  next hor =>
  have hon : ¬ (vv.name = ofReduceNatName ∨ vv.name = ofReduceBoolName) := by
    rintro (e | e)
    · exact hor (Bool.or_eq_true_iff.mpr (.inl ((nameIs_eq hwf1 hwk1 hN1 _).mpr e)))
    · exact hor (Bool.or_eq_true_iff.mpr (.inr ((nameIs_eq hwf1 hwk1 hN1 _).mpr e)))
  split at h
  · exact nomatch h
  next hpc =>
  have hpn : ¬ (vv.name = propextName ∨ vv.name = choiceName) := by
    rintro (e | e)
    · exact hpc (Bool.or_eq_true_iff.mpr (.inl ((nameIs_eq hwf1 hwk1 hN1 _).mpr e)))
    · exact hpc (Bool.or_eq_true_iff.mpr (.inr ((nameIs_eq hwf1 hwk1 hN1 _).mpr e)))
  split at h
  next hsa =>
    have hsn : vv.name = sorryAxName := (nameIs_eq hwf1 hwk1 hN1 _).mp hsa
    obtain rfl := (Prod.mk.inj (Except.ok.inj h)).2
    exact skip_finish C hB hk1 hx1 (by simp [checkDeclKind, hname, hccv, fs, htn, hon, hpn, eq_true hsn,
      Bind.bind, Except.bind, Pure.pure, Except.pure])
  · exact nomatch h

end ConLecheX86.Link
