import ConLecheX86.F2.Store.GenHit2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.Prove.Store.BvarView

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model

namespace ConLecheX86.F2.Flush.Below.InternHit2

theorem intern_hitN2 : ∀ {st : Store}, st.WF → ∀ {h : Handle} {v : Node}, st.node? h = some v →
    st.intern2 v = some (h, st) := by
  intro st hwf h v hv
  exact ConLecheX86.Prove.Store.intern2_hit hwf hv

theorem intern_hit2 : ∀ {st : Store}, st.WF → ∀ {v : Node} {h : Handle}, st.node? h = some v →
    st.intern2 v = some (h, st) := by
  intro st hwf v h hv
  exact ConLecheX86.Prove.Store.intern2_hit hwf hv

theorem internE_ok2 : ∀ {st st' : Store} {v : NodeE} {r : Handle}, st.WF → st.KidsOK (Node.e v) →
    st.internE2 v = some (r, st') → st'.WF ∧ st.Ext st' ∧ st'.node? r = some (Node.e v) := by
  intro st st' v r hwf hk hi
  obtain ⟨a, b, c, -⟩ := ConLecheX86.Link.intern2_spec hwf hk hi
  exact ⟨a, b, c⟩

theorem BvarOK_of_intern2 : ∀ {st st' : Store} {b : ConLecheX86.Prove.Store.BvarImg}, st.WF →
    ConLecheX86.Prove.Store.BvarOK st b → ∀ {v : Node}, (∀ (i : Nat), v ≠ Node.e (NodeE.bvar i)) →
      ∀ {h : Handle}, st.intern2 v = some (h, st') → ConLecheX86.Prove.Store.BvarOK st' b := by
  intro st st' b hwf hb v hv h hi
  rcases ConLecheX86.Link.intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact hb
  · have hX := ConLecheX86.Link.addNode2_ext hwf v
    refine ⟨hb.len, fun i hi hs => hX.node? (hb.sound i hi hs), fun g i hg => ?_⟩
    rw [ConLecheX86.Link.addNode2_node?] at hg
    split at hg
    · exact absurd (Option.some.inj hg) (hv i)
    · exact hb.complete g i hg

end ConLecheX86.F2.Flush.Below.InternHit2
