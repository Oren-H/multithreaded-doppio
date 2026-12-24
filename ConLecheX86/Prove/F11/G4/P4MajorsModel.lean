-- Follows con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE) in part.
import ConLecheX86.Prove.F11.G4T.MajorOfModel
import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86.Prove.F11.G4.P4Spec

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.P4

open ConLecheX86.Prove.F11

/-! ## What every ok run answers -/

/-! ## The reads keep the state -/

section Reads

variable (T : TierI)

end Reads

/-! ## Runs from one state -/

/-- Every ok run of `m` from `σ` answers a value with `P`. -/
def PostS {α : Type} (m : AM RState α) (σ : RState) (P : α → Prop) : Prop :=
  ∀ v σ', m σ = .ok (v, σ') → P v

theorem PostS.pure' {α : Type} {a : α} {σ : RState} {P : α → Prop} (h : P a) : PostS (pure a) σ P := by
  intro v σ' e
  have e' : ((a, σ) : α × RState) = (v, σ') := Except.ok.inj e
  cases e'; exact h

theorem PostS.bind' {α β : Type} {m : AM RState α} {f : α → AM RState β} {σ : RState} {P : β → Prop}
    (h : ∀ a σ1, m σ = .ok (a, σ1) → PostS (f a) σ1 P) : PostS (m >>= f) σ P := by
  intro v σ' e
  cases hm : m σ with
  | error err => rw [RM.bind_err hm] at e; cases e
  | ok p => obtain ⟨a, σ1⟩ := p; rw [RM.bind_ok hm] at e; exact h a σ1 hm v σ' e

theorem PostS.fail' {α : Type} {err : CheckError} {σ : RState} {P : α → Prop} :
    PostS (fail err : AM RState α) σ P := by
  intro v σ' e; cases e

/-! ## The outside major -/

section Outside

variable (T : TierI)

/-- What the caller needs of an outside major `M`, at the store `st` of the call's entry. -/
def OutsideOK (st : Store) (M : TargetMajor) : Prop :=
  (∃ hd, st.viewE? hd = some (.const M.ind M.lvls)) ∧ (∀ d ∈ M.ds, LiveE st d) ∧ M.ds.length = M.nPc

/-- **The family name is a NAME node and the levels a level-list node**, in
the store of the entry and in every extension of it. -/
theorem OutsideOK.name_lvls {st st' : Store} {M : TargetMajor} (hwf : st.WF) (h : OutsideOK st M)
    (hx : st.Ext st') : (∃ w, st'.node? M.ind = some (.n w)) ∧ (st'.viewLs? M.lvls).isSome := by
  obtain ⟨⟨hd, hv⟩, -, -⟩ := h
  have hs := Link.decodeE_isSome_of_view hwf hv
  rw [Link.decodeE_of_view hwf hv] at hs
  obtain ⟨hn, hls⟩ := (opt2_isSome_iff _ _ _).1 hs
  have hn' : ∃ w, st.node? M.ind = some (.n w) := by
    unfold Store.decodeN Store.viewN? at hn
    split at hn
    · rename_i w hw; split at hw <;> first | (cases hw; exact ⟨_, by assumption⟩) | cases hw
    · rename_i w hw; split at hw <;> first | (cases hw; exact ⟨_, by assumption⟩) | cases hw
    · rename_i w hw; split at hw <;> first | (cases hw; exact ⟨_, by assumption⟩) | cases hw
    · simp at hn
  have hls' : (st.viewLs? M.lvls).isSome := by
    unfold Store.decodeLs at hls
    split at hls
    · rename_i us hus; rw [hus]; rfl
    · simp at hls
  obtain ⟨w, hw⟩ := hn'
  refine ⟨⟨w, ?_⟩, ?_⟩
  · simp only [Store.node?, Option.map_eq_some_iff] at hw ⊢
    obtain ⟨ent, he, hent⟩ := hw
    exact ⟨ent, hx.nodes _ _ he, hent⟩
  · obtain ⟨us, hus⟩ := Option.isSome_iff_exists.mp hls'
    have : st.node? M.lvls = some (.ls us) := by
      unfold Store.viewLs? at hus; split at hus <;> first | (cases hus; assumption) | cases hus
    have h2 : st'.node? M.lvls = some (.ls us) := by
      simp only [Store.node?, Option.map_eq_some_iff] at this ⊢
      obtain ⟨ent, he, hent⟩ := this
      exact ⟨ent, hx.nodes _ _ he, hent⟩
    simp [Store.viewLs?, h2]

/-- The parameters stay live in every extension of the entry store. -/
theorem OutsideOK.ds_live {st st' : Store} {M : TargetMajor} (h : OutsideOK st M) (hx : st.Ext st') :
    ∀ d ∈ M.ds, LiveE st' d :=
  fun d hd => (h.2.1 d hd).ext hx

end Outside

/-! ## The rest of a run (`Cont`) and `classMajors` one step at a time -/

/-- Every ok run of `m` from `σ` ends with `G`. -/
def Cont {β : Type} (m : AM RState β) (σ : RState) (G : β → RState → Prop) : Prop :=
  ∀ v σ', m σ = .ok (v, σ') → G v σ'

theorem Cont.step {α β : Type} {m : AM RState α} {f : α → AM RState β} {σ σ1 : RState} {a : α}
    {G : β → RState → Prop} (h : Cont (m >>= f) σ G) (hm : m σ = .ok (a, σ1)) : Cont (f a) σ1 G := by
  intro v σ' e; exact h v σ' (by rw [RM.bind_ok hm]; exact e)

section Majors

variable (T : TierI) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (params : List Handle)

end Majors

end ConLecheX86.Prove.F11.G4.P4
