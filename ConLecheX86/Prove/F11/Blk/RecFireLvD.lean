import ConLecheX86.M4b.Install
import ConLecheX86.Prove.F11.Blk.RecFireLv

namespace ConLecheX86.Prove.F11.Blk.RecFireLvD

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.Blk.RecFireLv (amBind_ok_inv)

variable {σ : Type} [IndCtx σ]

theorem getStore_keep {s s' : σ} {st : Store} (h : (getStore : AM σ Store) s = .ok (st, s')) :
    st = IndCtx.store s ∧ s' = s := by
  have e : (getStore : AM σ Store) s = .ok (IndCtx.store s, s) := rfl
  rw [e] at h
  cases h
  exact ⟨rfl, rfl⟩

theorem pure_keep {α : Type} {a b : α} {s s' : σ} (h : (pure a : AM σ α) s = .ok (b, s')) : b = a ∧ s' = s := by
  cases h
  exact ⟨rfl, rfl⟩

theorem tagOf_keep {h : Handle} {s s' : σ} {r : ETag} (hrun : tagOf h s = .ok (r, s')) : s' = s := by
  unfold tagOf at hrun
  obtain ⟨st, s1, h1, h2⟩ := amBind_ok_inv hrun
  obtain ⟨rfl, rfl⟩ := getStore_keep h1
  cases hv : (IndCtx.store s1).viewE? h with
  | none => rw [hv] at h2; first | (cases h2; done) | (cases h2; rfl)
  | some v => rw [hv] at h2; cases v <;> first | (cases h2; done) | (cases h2; rfl)

theorem viewBind_keep {h : Handle} {s s' : σ} {r : Option (Handle × Handle)} (hrun : viewBind h s = .ok (r, s')) : s' = s := by
  unfold viewBind at hrun
  obtain ⟨st, s1, h1, h2⟩ := amBind_ok_inv hrun
  obtain ⟨rfl, rfl⟩ := getStore_keep h1
  cases hv : (IndCtx.store s1).viewE? h with
  | none => rw [hv] at h2; first | (cases h2; done) | (cases h2; rfl)
  | some v => rw [hv] at h2; cases v <;> first | (cases h2; done) | (cases h2; rfl)

theorem viewApp_keep {h : Handle} {s s' : σ} {r : Option (Handle × Handle)} (hrun : viewApp h s = .ok (r, s')) : s' = s := by
  unfold viewApp at hrun
  obtain ⟨st, s1, h1, h2⟩ := amBind_ok_inv hrun
  obtain ⟨rfl, rfl⟩ := getStore_keep h1
  cases hv : (IndCtx.store s1).viewE? h with
  | none => rw [hv] at h2; first | (cases h2; done) | (cases h2; rfl)
  | some v => rw [hv] at h2; cases v <;> first | (cases h2; done) | (cases h2; rfl)

theorem viewConst_keep {h : Handle} {s s' : σ} {r : Option (Handle × Handle)} (hrun : viewConst h s = .ok (r, s')) : s' = s := by
  unfold viewConst at hrun
  obtain ⟨st, s1, h1, h2⟩ := amBind_ok_inv hrun
  obtain ⟨rfl, rfl⟩ := getStore_keep h1
  cases hv : (IndCtx.store s1).viewE? h with
  | none => rw [hv] at h2; first | (cases h2; done) | (cases h2; rfl)
  | some v => rw [hv] at h2; cases v <;> first | (cases h2; done) | (cases h2; rfl)

/-- `viewLs` answers exactly the store's level-list node, and keeps the state. -/
theorem viewLs_run {h : Handle} {s s' : σ} {r : List Handle} (hrun : viewLs h s = .ok (r, s')) :
    (IndCtx.store s).viewLs? h = some r ∧ s' = s := by
  unfold viewLs at hrun
  obtain ⟨st, s1, h1, h2⟩ := amBind_ok_inv hrun
  obtain ⟨rfl, rfl⟩ := getStore_keep h1
  cases hv : (IndCtx.store s1).viewLs? h with
  | none => rw [hv] at h2; cases h2
  | some v => rw [hv] at h2; cases h2; exact ⟨rfl, rfl⟩

theorem getAppFn_keep : ∀ (fuel : Nat) {h : Handle} {s s' : σ} {r : Handle},
    getAppFn fuel h s = .ok (r, s') → s' = s
  | 0, _, _, _, _, hrun => by
    simp only [getAppFn] at hrun <;> cases hrun
  | fuel + 1, _, _, _, _, hrun => by
    simp only [getAppFn] at hrun
    obtain ⟨t, s1, h0, h1⟩ := amBind_ok_inv hrun
    obtain rfl := tagOf_keep h0
    split at h1
    · obtain ⟨o, s2, h2, h3⟩ := amBind_ok_inv h1
      obtain rfl := viewApp_keep h2
      split at h3 <;> first | (cases h3; done) | exact getAppFn_keep fuel h3
    · exact (pure_keep h1).2

theorem stripPis_keep : ∀ (k : Nat) {h : Handle} {s s' : σ} {r : Option (List Handle × Handle)},
    stripPis k h s = .ok (r, s') → s' = s
  | 0, _, _, _, _, hrun => by
    simp only [stripPis] at hrun
    exact (pure_keep hrun).2
  | k + 1, _, _, _, _, hrun => by
    simp only [stripPis] at hrun
    obtain ⟨t, s1, h0, h1⟩ := amBind_ok_inv hrun
    obtain rfl := tagOf_keep h0
    split at h1
    · obtain ⟨o, s2, h2, h3⟩ := amBind_ok_inv h1
      obtain rfl := viewBind_keep h2
      split at h3
      · cases h3
      · obtain ⟨q, s3, h4, h5⟩ := amBind_ok_inv h3
        obtain rfl := stripPis_keep k h4
        split at h5 <;> exact (pure_keep h5).2
    · exact (pure_keep h1).2

end ConLecheX86.Prove.F11.Blk.RecFireLvD
