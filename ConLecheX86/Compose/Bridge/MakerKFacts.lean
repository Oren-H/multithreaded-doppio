import ConLecheX86.Prove.F7.Infer.Sig
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.Store.FixMakers
import ConLecheX86.Prove.Store.GenMakers

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.F7

namespace ConLecheX86.Compose.Bridge

/-- Under `WF`, a successful intern puts `v` at the answer (found: by the index; added: at the old top). -/
theorem node?_of_intern {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF)
    (hi : st.intern v = some (h, st')) : st'.node? h = some v := by
  rcases ConLecheX86.Link.intern_cases hi with ⟨hidx, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
  · exact (hwf.index v h).mp hidx
  · exact ConLecheX86.Link.addNode_node_top st v

/-- A live level handle decodes (under `WF`). -/
theorem decodeL_of_liveL {st : Store} {u : Handle} (hwf : st.WF)
    (hu : ConLecheX86.Prove.F7.Infer.LiveL st u) : (st.decodeL u).isSome := by
  unfold ConLecheX86.Prove.F7.Infer.LiveL at hu
  cases hv : st.viewL? u with
  | none => rw [hv] at hu; exact absurd hu (by simp)
  | some w => exact ConLecheX86.Link.decodeL_isSome_of_view hwf hv

end ConLecheX86.Compose.Bridge
