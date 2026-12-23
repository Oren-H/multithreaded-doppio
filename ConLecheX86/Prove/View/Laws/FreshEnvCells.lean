import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.Env.FindLemmas
import ConLecheX86.Prove.Kept.ResWalkDefs

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.Kept.Fresh (NameOK)

namespace ConLecheX86.Prove.View

variable [XHost]

/-! ## The word at `S + 536` and the rest of the two cell groups -/

/-! ## The two facts -/

omit [XHost] in
/-- A handle whose name decodes is a NAME node. -/
theorem node_n_of_decodeN {st : Store} {n : Handle} (hd : (st.decodeN n).isSome = true) :
    ∃ v : NodeN, st.node? n = some (.n v) := by
  cases hv : st.viewN? n with
  | none =>
    exfalso
    rw [Store.decodeN.eq_def, hv] at hd
    exact Bool.noConfusion hd
  | some v => exact ⟨v, ConLecheX86.Link.node?_of_viewN hv⟩

end ConLecheX86.Prove.View
