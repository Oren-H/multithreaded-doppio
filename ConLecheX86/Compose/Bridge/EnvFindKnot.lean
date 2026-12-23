import ConLecheX86.Prove.Env.Contracts
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F11.FamForm
import ConLecheX86.Prove.F11.G4.Calls
import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.Compose.Bridge.RefinePost

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvRep EnvAcc CRecAt TableAt FindArgs envFindC envFindTableC)

namespace ConLecheX86.Compose.Bridge.EnvFindKnot

theorem liveN {st : Store} {h : Handle} (hd : (st.decodeN h).isSome) : ∃ v, st.node? h = some (.n v) := by
  have hne : st.viewN? h ≠ none := by
    intro h0
    rw [Store.decodeN, h0] at hd
    simp at hd
  unfold Store.viewN? at hne
  split at hne
  · exact ⟨_, ‹_›⟩
  · exact absurd rfl hne

variable [XHost]

end ConLecheX86.Compose.Bridge.EnvFindKnot
