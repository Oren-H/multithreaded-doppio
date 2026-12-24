import ConLecheX86.Prove.F1.ApplyLN

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F1.Apply

variable [XHost]
variable {V : Tables} {R : Type}

/-! ## Lean-level facts for the two-maker appliers -/

omit [XHost] in
/-- A handle that decodes as a string is live. -/
theorem live_of_decodeS {st : Store} {h : Handle} (hd : (st.decodeS h).isSome) :
    ∃ v, st.node? h = some (.s v) := by
  have hne : st.viewS? h ≠ none := by
    intro h0
    rw [Store.decodeS, h0] at hd
    simp at hd
  unfold Store.viewS? at hne
  split at hne
  · exact ⟨_, ‹_›⟩
  · exact absurd rfl hne

end ConLecheX86.Prove.F1.Apply
