-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
module
public import ConLecheX86.M4b.IndLink
public import ConLecheX86.M4a.ModelLink
public import ConLecheX86.M4a.InstallsLink
public import ConLecheX86.M4a.ArmsLink

@[expose] public section

namespace ConLecheX86.Model.Arms

open ConLeche ConLecheX86.Model.Ind

variable (C : CoreI) (K : ColdI C)

/-- The tier's context on the core's state: M4a's `CoreI` and M4a's constant check at a view. -/
@[reducible] def indCtx : IndCtx C.CS := IndCtx.ofCore C (checkConstantValAt C K)

/-- **The inductive arm** (M4b): the route on handles, then the delta installed. -/
def indArmH (b : List CInfoH) (nP : Nat) : AM C Unit := fun σ =>
  match @checkIndDelta C.CS (indCtx C K) (EnvV.ofT σ.env σ.wk) b nP σ.core with
  | .error e => .error e
  | .ok ((L, Q), c') =>
    let σ₁ : DS C := { σ with core := c' }
    match L.foldlM (m := Except Exit) (fun (s : DS C) c =>
        match installH C c s with
        | .ok ((), s') => Except.ok s'
        | .error e => Except.error e) σ₁ with
    | .error e => .error e
    | .ok σ₂ => .ok ((), { σ₂ with env := { σ₂.env with tables := σ₂.env.tables ++ Q.toArray } })

end ConLecheX86.Model.Arms

namespace ConLecheX86.Link.Ind

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Model.Ind ConLecheX86.Link

/-- A view with an empty overlay denotes its table's environment. -/
theorem EnvOKV.env_eq_of_ovl_nil {st : Store} {V : EnvV} {env P : Env} (hv : EnvOKV st V env)
    (hb : EnvOK st V.base P) (h0 : V.ovl = []) : env = P := by
  have h := hv.decode
  unfold EnvV.decode at h
  rw [hb.decode, h0] at h
  simp only [List.mapM_nil, List.nil_append, bind, Option.bind, pure,
    Option.some.injEq] at h
  cases P
  exact h.symm

/-- **M4b's hypothesis from M4a's specs**: the core's clauses (with the phase view, `CoreSpec.phase`),
M4a's constant check at a view (`checkConstantValAt_link`; its literal premise from `res`: an empty overlay
denotes the table's environment). -/
theorem IndHyp.ofSpec {C : CoreI} {K : ColdI C} {KOK : Env → Env → EnvV → C.CS → Prop}
    (hC : CoreSpec C KOK) (hK : ColdSpec C KOK K) :
    IndHyp C KOK (checkConstantValAt C K) where
  core := hC
  ccv := fun henv hk hd h =>
    checkConstantValAt_link hC hK henv hk
      (fun h0 => (EnvOKV.env_eq_of_ovl_nil (hC.view hk) (hC.base hk) h0) ▸ hC.res hk) hd h
  kept := fun hk h₁ h₂ hb hv hr => hC.phase hk h₁ h₂ hb hv hr

theorem indArmH_ok {C : CoreI} {K : ColdI C} {KOK : Env → Env → EnvV → C.CS → Prop}
    (hC : CoreSpec C KOK) (hK : ColdSpec C KOK K) :
    IndOK C (indArmH C K) KOK := by
  intro block nP σ σ' P d hB _ hx harm hbd hf
  have H := IndHyp.ofSpec hC hK
  simp only [Store.decD, bind, Option.bind] at hx
  cases hb : block.mapM (C.store σ.core).decCI with
  | none => rw [hb] at hx; exact nomatch hx
  | some b =>
  rw [hb] at hx
  simp only [pure, Option.some.injEq] at hx
  subst hx
  unfold indArmH at harm
  cases hr : @checkIndDelta C.CS (indCtx C K) (EnvV.ofT σ.env σ.wk) block nP σ.core with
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
