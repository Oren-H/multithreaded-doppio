import ConLecheX86.Prove.F11.G4.P4MajorsModel

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.P4

open ConLecheX86.Prove.F11

def MajRes (st : Store) (M : TargetMajor) : Prop :=
  (∀ h ∈ M.ds, LiveE st h) ∧ (∃ w, st.node? M.ind = some (.n w)) ∧
    (M.member = none → (st.lsLen? M.lvls).isSome) ∧ (∃ D, M.nIdx ≤ D ∧ 3 * D < 2 ^ 32) ∧
    (M.member = none → ∀ c ∈ M.ctors, 3 * c.2 < 2 ^ 32)

/-- What the model gives of a major at the store of its `targetMajorOf` call. -/
def MajFacts (st : Store) (M : TargetMajor) : Prop :=
  (∃ hd, st.viewE? hd = some (.const M.ind M.lvls)) ∧ (∀ d ∈ M.ds, LiveE st d)

/-- A constant node's name is a NAME node and its levels a level list, in the store and in every extension. -/
theorem const_name_lvls {st st' : Store} {hd I us : Handle} (hwf : st.WF)
    (hv : st.viewE? hd = some (.const I us)) (hx : st.Ext st') :
    (∃ w, st'.node? I = some (.n w)) ∧ (st'.viewLs? us).isSome := by
  have hs := Link.decodeE_isSome_of_view hwf hv
  rw [Link.decodeE_of_view hwf hv] at hs
  obtain ⟨hn, hls⟩ := (opt2_isSome_iff _ _ _).1 hs
  have hn' : ∃ w, st.node? I = some (.n w) := by
    unfold Store.decodeN Store.viewN? at hn
    split at hn
    · rename_i w hw; split at hw <;> first | (cases hw; exact ⟨_, by assumption⟩) | cases hw
    · rename_i w hw; split at hw <;> first | (cases hw; exact ⟨_, by assumption⟩) | cases hw
    · rename_i w hw; split at hw <;> first | (cases hw; exact ⟨_, by assumption⟩) | cases hw
    · simp at hn
  have hls' : (st.viewLs? us).isSome := by
    unfold Store.decodeLs at hls
    split at hls
    · rename_i us' hus; rw [hus]; rfl
    · simp at hls
  obtain ⟨w, hw⟩ := hn'
  refine ⟨⟨w, ?_⟩, ?_⟩
  · simp only [Store.node?, Option.map_eq_some_iff] at hw ⊢
    obtain ⟨ent, he, hent⟩ := hw
    exact ⟨ent, hx.nodes _ _ he, hent⟩
  · obtain ⟨us', hus⟩ := Option.isSome_iff_exists.mp hls'
    have : st.node? us = some (.ls us') := by
      unfold Store.viewLs? at hus; split at hus <;> first | (cases hus; assumption) | cases hus
    have h2 : st'.node? us = some (.ls us') := by
      simp only [Store.node?, Option.map_eq_some_iff] at this ⊢
      obtain ⟨ent, he, hent⟩ := this
      exact ⟨ent, hx.nodes _ _ he, hent⟩
    simp [Store.viewLs?, h2]

/-- **The facts of a major hold at every extension of its call's store.** The index count's room (`hr`) is not a
fact of the store and does not come from the model's run: the member arm reads the count out of `p.members` and
the outside arm makes it three interning steps after the call's store, so it
is an argument here and travels as a conjunct of the callee's answer. -/
theorem MajFacts.res {st st' : Store} {M : TargetMajor} (hwf : st.WF) (h : MajFacts st M) (hx : st.Ext st')
    (hr : ∃ D, M.nIdx ≤ D ∧ 3 * D < 2 ^ 32)
    (hc : M.member = none → ∀ c ∈ M.ctors, 3 * c.2 < 2 ^ 32) : MajRes st' M := by
  obtain ⟨⟨hd, hv⟩, hds⟩ := h
  obtain ⟨hn, hls⟩ := const_name_lvls hwf hv hx
  refine ⟨fun d hd' => (hds d hd').ext hx, hn, fun _ => ?_, hr, hc⟩
  simpa [Store.lsLen?] using hls

/-- `MajRes` along an extension (the store must be well formed). -/
theorem MajRes.ext {st st' : Store} {M : TargetMajor} (h : MajRes st M) (hx : st.Ext st') : MajRes st' M := by
  obtain ⟨hds, ⟨w, hw⟩, hls, hr, hc⟩ := h
  refine ⟨fun d hd' => (hds d hd').ext hx, ⟨w, ?_⟩, fun hm => ?_, hr, hc⟩
  · simp only [Store.node?, Option.map_eq_some_iff] at hw ⊢
    obtain ⟨ent, he, hent⟩ := hw
    exact ⟨ent, hx.nodes _ _ he, hent⟩
  · have hls' := hls hm
    simp only [Store.lsLen?, Option.isSome_map] at hls' ⊢
    obtain ⟨us', hus⟩ := Option.isSome_iff_exists.mp hls'
    have : st.node? M.lvls = some (.ls us') := by
      unfold Store.viewLs? at hus; split at hus <;> first | (cases hus; assumption) | cases hus
    have h2 : st'.node? M.lvls = some (.ls us') := by
      simp only [Store.node?, Option.map_eq_some_iff] at this ⊢
      obtain ⟨ent, he, hent⟩ := this
      exact ⟨ent, hx.nodes _ _ he, hent⟩
    simp [Store.viewLs?, h2]

variable (T : TierI)

end ConLecheX86.Prove.F11.G4.P4
