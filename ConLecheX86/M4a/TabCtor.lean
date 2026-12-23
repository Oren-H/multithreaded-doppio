module

public import ConLeche.Kernel.Install

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-- **Every stored table's constructor is stored as a constructor.** -/
def TabCtor (env : Env) : Prop := ∀ t ∈ env.tables, ∃ cv nP nF T, env.find? t.ctor = some (.ctorInfo cv nP nF T)

theorem TabCtor.empty : TabCtor Env.empty := fun _ ht => nomatch ht

/-- An environment with the same tables that keeps every lookup keeps the fact. -/
theorem TabCtor.mono {env env' : Env} (h : TabCtor env) (ht : env'.tables = env.tables)
    (hf : ∀ n ci, env.find? n = some ci → env'.find? n = some ci) : TabCtor env' := by
  intro t hm
  rw [ht] at hm
  obtain ⟨cv, nP, nF, T, hc⟩ := h t hm
  exact ⟨cv, nP, nF, T, hf _ _ hc⟩

/-- Constants and tables pushed: the lookups are kept, and each new table's constructor is looked up as one. -/
theorem TabCtor.push {env : Env} {L : List ConstantInfo} {Q : List ProjTable} (h : TabCtor env)
    (hf : ∀ n ci, env.find? n = some ci → (env.pushDelta L Q).find? n = some ci)
    (hQ : ∀ t ∈ Q, ∃ cv nP nF T, (env.pushDelta L Q).find? t.ctor = some (.ctorInfo cv nP nF T)) :
    TabCtor (env.pushDelta L Q) := by
  intro t hm
  simp only [Env.pushDelta, List.mem_append, List.mem_reverse] at hm
  rcases hm with hq | ho
  · exact hQ t hq
  · obtain ⟨cv, nP, nF, T, hc⟩ := h t ho
    exact ⟨cv, nP, nF, T, hf _ _ hc⟩

/-- The table found under a structure's name has its constructor stored as one. -/
theorem TabCtor.find {env : Env} (h : TabCtor env) {T : Name} {tbl : ProjTable} (ht : env.findTable? T = some tbl) :
    ∃ cv nP nF I, env.find? tbl.ctor = some (.ctorInfo cv nP nF I) := by
  unfold Env.findTable? at ht
  split at ht
  · exact h tbl (List.mem_of_find?_eq_some ht)
  · exact nomatch ht

end ConLecheX86.Model
