import ConLecheX86.Prove.F1.Apply

open Kraken.X64

open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F1.Apply

/-- A handle that decodes as a level is live. -/
theorem live_of_decodeL {st : Store} {h : Handle} (hd : (st.decodeL h).isSome) :
    ∃ v, st.node? h = some (.l v) := by
  have hne : st.viewL? h ≠ none := by
    intro h0
    rw [Store.decodeL, h0] at hd
    simp at hd
  unfold Store.viewL? at hne
  split at hne
  · exact ⟨_, ‹_›⟩
  · exact absurd rfl hne

/-- A handle that decodes as a name is live. -/
theorem live_of_decodeN {st : Store} {h : Handle} (hd : (st.decodeN h).isSome) :
    ∃ v, st.node? h = some (.n v) := by
  have hne : st.viewN? h ≠ none := by
    intro h0
    rw [Store.decodeN, h0] at hd
    simp at hd
  unfold Store.viewN? at hne
  split at hne
  · exact ⟨_, ‹_›⟩
  · exact absurd rfl hne

/-! ## M5's steps on the level and name record kinds -/

end ConLecheX86.Prove.F1.Apply
