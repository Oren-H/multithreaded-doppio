import ConLecheX86.M4b.Shim
import ConLecheX86.M3a.RedBase
import ConLecheX86.M1.LinkBase

namespace ConLecheX86.Prove.F11.Nest.GetAppArgsOk

open ConLecheX86.Model ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ]

/-- `numArgsS` only counts up. -/
theorem numArgsS_ge (st : Store) : ∀ (h n k : Nat), Red.numArgsS st h n = some k → n ≤ k := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro n k hk
    rw [Red.numArgsS] at hk
    split at hk
    · split at hk
      · have := ih _ (by assumption) (n + 1) k hk; omega
      · exact absurd hk (by simp)
    · cases hk; exact Nat.le_refl _
    · exact absurd hk (by simp)

/-! ## Without a bound on the handle: the store's nodes are three words apart -/

/-- An expression node takes at least three words of the store. -/
theorem node_three {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    ∃ ent, st.nodes[h]? = some ent ∧ 3 ≤ ent.node.words := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  exact ⟨ent, he, by rw [hnode]; cases v <;> simp only [Node.words] <;> (try split) <;> omega⟩

/-- In a well-formed store a spine of `k - n` applications above `h` needs `3 (k - n)` words below `h`. -/
theorem numArgsS_three (st : Store) (hwf : st.WF) : ∀ (h n k : Nat), Red.numArgsS st h n = some k →
    3 * (k - n) ≤ h ∧ ∃ v, st.viewE? h = some v := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro n k hk
    have hge := numArgsS_ge st h n k hk
    rw [Red.numArgsS] at hk
    cases hv : st.viewE? h with
    | none => rw [hv] at hk; exact absurd hk (by simp)
    | some v =>
      rw [hv] at hk
      refine ⟨?_, v, rfl⟩
      cases v with
      | app f a =>
        dsimp only at hk
        by_cases hfh : f < h
        · rw [if_pos hfh] at hk
          have hge' := numArgsS_ge st f (n + 1) k hk
          obtain ⟨h1, vf, hvf⟩ := ih f hfh (n + 1) k hk
          obtain ⟨ef, hef, h3f⟩ := node_three hvf
          obtain ⟨eh, heh, -⟩ := node_three hv
          have hap := hwf.apart f ef h eh hef heh hfh
          have key : ∀ F W H : Nat, 3 * (k - (n + 1)) ≤ F → 3 ≤ W → F + W ≤ H → n + 1 ≤ k →
              3 * (k - n) ≤ H := by intro F W H; omega
          exact key f ef.node.words h h1 h3f hap hge'
        · rw [if_neg hfh] at hk; exact absurd hk (by simp)
      | _ => cases hk; omega

end ConLecheX86.Prove.F11.Nest.GetAppArgsOk
