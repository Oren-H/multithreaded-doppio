import ConLecheX86.F2.Flush.Below.ArmsBelow2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.Prove.F11.BelowKeep

namespace ConLecheX86.F2.Prove.F11.BelowKeep

/-- **A node added at its place** keeps every node, leaves every node below the new `top`, and its index points
at its nodes. -/
theorem addNode2_extTop (st : Store) (v : Node) : ExtTop st (ConLecheX86.Link.addNode2 st v) := by
  intro ht
  have hwp := Node.units_pos v
  have hpl := top_le_place st.top v
  refine ⟨⟨fun g ent he => ?_, fun w g hg => ?_⟩, ⟨fun g ent he => ?_, ?_, rfl⟩, fun g hg => ?_⟩
  · rw [ConLecheX86.Link.addNode2_nodes] at he
    show g < placeU st.top v + v.units
    split at he
    · rename_i hg; rw [← hg]; exact Nat.lt_add_of_pos_right hwp
    · exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (ht.1 g ent he) hpl) (Nat.le_add_right _ _)
  · rw [ConLecheX86.Link.addNode2_index] at hg
    unfold Store.node?
    rw [ConLecheX86.Link.addNode2_nodes]
    split at hg
    · rename_i hvw
      obtain rfl := Option.some.inj hg
      subst hvw
      simp
    · have hn := ht.2 w g hg
      unfold Store.node? at hn
      cases he : st.nodes[g]? with
      | none => rw [he] at hn; cases hn
      | some ent =>
        have hne : placeU st.top v ≠ g := Nat.ne_of_gt (Nat.lt_of_lt_of_le (ht.1 g ent he) hpl)
        rw [ite_eq_right hne]
        first | exact hn | (rw [he] at hn; exact hn)
  · have hne : placeU st.top v ≠ g := Nat.ne_of_gt (Nat.lt_of_lt_of_le (ht.1 g ent he) hpl)
    rw [ConLecheX86.Link.addNode2_nodes, ite_eq_right hne, he]
  · show st.top ≤ placeU st.top v + v.units
    exact Nat.le_trans hpl (Nat.le_add_right _ _)
  · have hne : placeU st.top v ≠ g := Nat.ne_of_gt (Nat.lt_of_lt_of_le hg hpl)
    rw [ConLecheX86.Link.addNode2_nodes, ite_eq_right hne]

/-- **A successful intern extends the store**: a found node leaves it, a new one is `addNode2`. -/
theorem intern2_extTop {st st' : Store} {v : Node} {h : Handle} (hi : st.intern2 v = some (h, st')) :
    ExtTop st st' := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact ExtTop.refl _
  · exact addNode2_extTop st _

/-- **The pad step extends the store**: nodes and index are kept, the top moves up to the placement. -/
theorem padTop2_extTop (st : Store) (v : Node) : ExtTop st (st.padTop2 v) := by
  intro ht
  have hpl := top_le_place st.top v
  refine ⟨⟨fun g ent he => ?_, fun w g hg => ht.2 w g hg⟩, Store.padTop2_ext st v, fun g _ => rfl⟩
  exact Nat.lt_of_lt_of_le (ht.1 g ent he) hpl

/-- **The hit state extends the store**: a level list leaves it as it is, another chunk kind pads it. -/
theorem hitSt_extTop (st : Store) (v : Node) : ExtTop st (st.hitSt v) := by
  rw [Store.hitSt_eq]; split
  · exact ExtTop.refl _
  · exact padTop2_extTop st v

/-- **A successful `internC2` extends the store**: a hit leaves it or gives the hit state, a miss is `addNode2` (`Store.internC2_cases`). -/
theorem internC2_extTop {st st' : Store} {v : Node} {h : Handle} (hi : st.internC2 v = some (h, st')) :
    ExtTop st st' := by
  rcases Store.internC2_cases hi with ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩⟩ | ⟨_, _, _, _, rfl⟩
  · exact ExtTop.refl _
  · exact hitSt_extTop st v
  · exact addNode2_extTop st _

end ConLecheX86.F2.Prove.F11.BelowKeep
