import ConLecheX86.Compose.Bridge.MakerKFacts
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Model2.Copy1

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Bridge

/-- Under `WF`, a successful `intern2` puts `v` at the answer (found: by the index; added: at the placement). -/
theorem node?_of_intern2 {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF)
    (hi : st.intern2 v = some (h, st')) : st'.node? h = some v := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨hidx, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
  · exact (hwf.index v h).mp hidx
  · exact ConLecheX86.Link.addNode2_node_place st v

theorem node?_of_intern {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF)
    (hi : st.internC2 v = some (h, st')) : st'.node? h = some v := by
  rcases Store.internC2_cases hi with ⟨hidx, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, rfl, rfl⟩
  · exact (hwf.index v h).mp hidx
  · rw [Store.hitSt_node?]; exact (hwf.index v h).mp hidx
  · exact ConLecheX86.Link.addNode2_node_place st v

theorem liveE_of_internE2 {st st' : Store} {v : NodeE} {h : Handle} (hwf : st.WF)
    (hi : st.internE2 v = some (h, st')) : ConLecheX86.Prove.F7.LiveE st' h := by
  unfold ConLecheX86.Prove.F7.LiveE
  rw [ConLecheX86.Link.viewE_of_node (node?_of_intern2 hwf hi)]
  rfl

theorem liveE_of_internE {st st' : Store} {v : NodeE} {h : Handle} (hwf : st.WF)
    (hi : st.internEC2 v = some (h, st')) : ConLecheX86.Prove.F7.LiveE st' h := by
  unfold ConLecheX86.Prove.F7.LiveE
  rw [ConLecheX86.Link.viewE_of_node (node?_of_intern hwf hi)]
  rfl

theorem liveL_of_internL {st st' : Store} {v : NodeL} {h : Handle} (hwf : st.WF)
    (hi : st.internL2 v = some (h, st')) : ConLecheX86.Prove.F7.Infer.LiveL st' h := by
  unfold ConLecheX86.Prove.F7.Infer.LiveL
  rw [ConLecheX86.Link.viewL_of_node (node?_of_intern2 hwf hi)]
  rfl

/-- The knot monad's `mkEF2 v` runs with the
store's answer, the state's store replaced. -/
theorem mkE_run {σ : RState} {v : NodeE} {h : Handle} {st' : Store}
    (hi : σ.store.internE2 v = some (h, st')) : mkEF2 v σ = .ok (h, { σ with store := st' }) := by
  simp [mkEF2, liftW, hi, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set, StateT.set,
    MonadStateOf.set, Pure.pure, StateT.pure, Except.pure, Except.bind]

end ConLecheX86.F2.Compose.Bridge

/-! Axiom guards: every theorem of this file on the three standard axioms. -/
