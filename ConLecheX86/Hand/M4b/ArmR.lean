module

public import ConLecheX86.M4b.Arm
public import ConLecheX86.Hand.M4a.ArmsLinkR

@[expose] public section

namespace ConLecheX86.Link.Ind

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Model.Ind ConLecheX86.Link

/-- **M4b's hypothesis from M4a's specs**: the core's clauses (with the phase view, `CoreSpec.phase`),
M4a's constant check at a view (`checkConstantValAt_linkR`; its literal premise from `res`: an empty overlay
denotes the table's environment). -/
theorem IndHyp.ofSpecR {C : CoreI} {K : ColdI C} {KOK : Env → Env → EnvV → C.CS → Prop}
    (hC : CoreSpec C KOK) (hK : ColdSpec C KOK K) (hM : MarkOK C KOK) :
    IndHyp C KOK (checkConstantValAtR C K) where
  core := hC
  ccv := fun henv hk hd h =>
    checkConstantValAt_linkR hC hK hM henv hk
      (fun h0 => (EnvOKV.env_eq_of_ovl_nil (hC.view hk) (hC.base hk) h0) ▸ hC.res hk) hd h
  kept := fun hk h₁ h₂ hb hv hr => hC.phase hk h₁ h₂ hb hv hr

theorem indArmH_okR {C : CoreI} {K : ColdI C} {KOK : Env → Env → EnvV → C.CS → Prop}
    (hC : CoreSpec C KOK) (hK : ColdSpec C KOK K) (hM : MarkOK C KOK) :
    IndOK C (indArmHR C K) KOK := by
  intro block nP σ σ' P d hB _ hx harm hbd hf
  have H := IndHyp.ofSpecR hC hK hM
  simp only [Store.decD, bind, Option.bind] at hx
  cases hb : block.mapM (C.store σ.core).decCI with
  | none => rw [hb] at hx; exact nomatch hx
  | some b =>
  rw [hb] at hx
  simp only [pure, Option.some.injEq] at hx
  subst hx
  unfold indArmHR at harm
  cases hr : @checkIndDelta C.CS (indCtxR C K) (EnvV.ofT σ.env σ.wk) block nP σ.core with
  | error e => rw [hr] at harm; exact nomatch harm
  | ok r =>
  obtain ⟨⟨L, Q⟩, c4⟩ := r
  rw [hr] at harm
  simp only at harm
  split at harm
  · exact nomatch harm
  · rename_i σ₂ hfold
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at harm
    obtain ⟨hx4, hk4, Ld, Qd, hL, hQ, hpure, hfresh, hnd, hRL, hRQ⟩ :=
      checkIndDelta_link H σ.pins hB.kok hB.envWF hB.facts.storedT rfl hb hr
    exact installHs_finish C hC hB hk4 hx4 hL hQ hfresh hnd hpure hRL hRQ hfold harm.symm hf hbd

end ConLecheX86.Link.Ind
