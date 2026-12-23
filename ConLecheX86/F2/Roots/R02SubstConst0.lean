import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Link2
import ConLecheX86.Prove.F9.PinsC.NatOpCertifyModel

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.NatPins ConLecheX86.Link

namespace ConLecheX86.F2.Prove.F9.PinsC.NatOpCertify

private theorem addNode2_node_top (st : Store) (v : Node) : (addNode2 st v).node? (placeU st.top v) = some v := by
  rw [addNode2_node?]; simp

theorem substConst0H_node {n r e h : Handle} {st st' : Store} (hi : substConst0HF2 n r st e = some (h, st'))
    (hwf' : st'.WF) : h = r ∨ h = e ∨ ∃ ent, st'.nodes[h]? = some ent := by
  rw [substConst0HF2.eq_1] at hi
  split at hi
  · simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, -⟩ := hi
    split
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · split at hi
    · split at hi
      · split at hi
        · split at hi
          · split at hi
            · simp only [Option.some.injEq, Prod.mk.injEq] at hi
              exact Or.inr (Or.inl hi.1.symm)
            · right; right
              rcases intern2_cases hi with ⟨hidx, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
              · exact ConLecheX86.Prove.F9.PinsC.NatOpCertify.nodes_of_node? ((hwf'.index _ h).mp hidx)
              · exact ConLecheX86.Prove.F9.PinsC.NatOpCertify.nodes_of_node? (addNode2_node_top _ _)
          · cases hi
        · cases hi
      · cases hi
    · cases hi
  · split at hi
    · split at hi
      · split at hi
        · simp only [Option.some.injEq, Prod.mk.injEq] at hi
          exact Or.inr (Or.inl hi.1.symm)
        · right; right
          rcases intern2_cases hi with ⟨hidx, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
          · exact ConLecheX86.Prove.F9.PinsC.NatOpCertify.nodes_of_node? ((hwf'.index _ h).mp hidx)
          · exact ConLecheX86.Prove.F9.PinsC.NatOpCertify.nodes_of_node? (addNode2_node_top _ _)
      · cases hi
    · cases hi
  · simp only [Option.some.injEq, Prod.mk.injEq] at hi
    exact Or.inr (Or.inl hi.1.symm)

/-- `substConst0H_node` with the node's kind: an answer that is not `r` or `e` is an EXPRESSION node. -/
theorem substConst0H_node_e {n r e h : Handle} {st st' : Store} (hi : substConst0HF2 n r st e = some (h, st'))
    (hwf' : st'.WF) : h = r ∨ h = e ∨ ∃ w, st'.node? h = some (.e w) := by
  rw [substConst0HF2.eq_1] at hi
  split at hi
  · simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, -⟩ := hi
    split
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · split at hi
    · split at hi
      · split at hi
        · split at hi
          · split at hi
            · simp only [Option.some.injEq, Prod.mk.injEq] at hi
              exact Or.inr (Or.inl hi.1.symm)
            · right; right
              rcases intern2_cases hi with ⟨hidx, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
              · exact ⟨_, (hwf'.index _ h).mp hidx⟩
              · exact ⟨_, addNode2_node_top _ _⟩
          · cases hi
        · cases hi
      · cases hi
    · cases hi
  · split at hi
    · split at hi
      · split at hi
        · simp only [Option.some.injEq, Prod.mk.injEq] at hi
          exact Or.inr (Or.inl hi.1.symm)
        · right; right
          rcases intern2_cases hi with ⟨hidx, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
          · exact ⟨_, (hwf'.index _ h).mp hidx⟩
          · exact ⟨_, addNode2_node_top _ _⟩
      · cases hi
    · cases hi
  · simp only [Option.some.injEq, Prod.mk.injEq] at hi
    exact Or.inr (Or.inl hi.1.symm)

end ConLecheX86.F2.Prove.F9.PinsC.NatOpCertify
