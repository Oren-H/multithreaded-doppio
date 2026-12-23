import ConLecheX86.Prove.F11.Nest.Contracts

open Kraken.X64

namespace ConLecheX86.Prove.F11.Nest

open ConLecheX86.Prove.Env

/-- **The prefix of the environment image kept** from `e` to the later `e'`. -/
def EnvPfxKeep (e e' : EnvImg) : Prop :=
  e'.eb = e.eb ∧ e.et ≤ e'.et ∧ (∀ i, i < e.et → e'.ews.getD i 0 = e.ews.getD i 0) ∧
    e'.rb = e.rb ∧ e.rt ≤ e'.rt ∧ (∀ i, i < e.rt → e'.rws.getD i 0 = e.rws.getD i 0)

theorem EnvPfxKeep.refl (e : EnvImg) : EnvPfxKeep e e :=
  ⟨rfl, Nat.le_refl _, fun _ _ => rfl, rfl, Nat.le_refl _, fun _ _ => rfl⟩

theorem EnvPfxKeep.of_eq {e e' : EnvImg} (h : e' = e) : EnvPfxKeep e e' := h ▸ EnvPfxKeep.refl e

theorem EnvPfxKeep.trans {e e' e'' : EnvImg} (h1 : EnvPfxKeep e e') (h2 : EnvPfxKeep e' e'') :
    EnvPfxKeep e e'' := by
  obtain ⟨a1, b1, c1, d1, f1, g1⟩ := h1
  obtain ⟨a2, b2, c2, d2, f2, g2⟩ := h2
  refine ⟨a2.trans a1, Nat.le_trans b1 b2, fun i hi => ?_, d2.trans d1, Nat.le_trans f1 f2, fun i hi => ?_⟩
  · rw [c2 i (Nat.lt_of_lt_of_le hi b1), c1 i hi]
  · rw [g2 i (Nat.lt_of_lt_of_le hi f1), g1 i hi]

/-- **A counted u32 list below `lim` is kept** when the words below `lim` are and the bound does not drop. -/
theorem ListAt_keep {ws ws' : List (BitVec 64)} {lim lim' p : Nat} {hs : List Nat} (hl : lim ≤ lim')
    (hw : ∀ i, i < lim → ws'.getD i 0 = ws.getD i 0) (h : Env.ListAt ws lim p hs) : Env.ListAt ws' lim' p hs := by
  obtain ⟨h1, h2, h3⟩ := h
  have hu : ∀ m, p + m / 2 < lim → Env.u32At ws' p m = Env.u32At ws p m := by
    intro m hm
    unfold Env.u32At
    rw [hw _ hm]
  unfold Env.listWords at h1
  refine ⟨by unfold Env.listWords; omega, ?_, fun i hi => ?_⟩
  · rw [hu 0 (by omega)]
    exact h2
  · rw [hu (i + 1) (by omega)]
    exact h3 i hi

/-- **The place of a level-parameter list is kept** along `EnvPfxKeep` (both disjuncts of `LpsEnv`). -/
theorem LpsEnv_keep {e e' : EnvImg} (hk : EnvPfxKeep e e') {L : BitVec 64} {l : List ConLecheX86.Model.Handle}
    (h : LpsEnv e L l) : LpsEnv e' L l := by
  obtain ⟨heb, het, hew, hrb, hrt, hrw⟩ := hk
  obtain ⟨p, ⟨hL, hla⟩ | ⟨hL, hla⟩⟩ := h
  · exact ⟨p, Or.inl ⟨by rw [heb]; exact hL, ListAt_keep het hew hla⟩⟩
  · exact ⟨p, Or.inr ⟨by rw [hrb]; exact hL, ListAt_keep hrt hrw hla⟩⟩

end ConLecheX86.Prove.F11.Nest
