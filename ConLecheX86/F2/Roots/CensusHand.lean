import ConLecheX86.Prove.F11.BelowKeep.Base
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.Prove.F11.EnvKeepRead
import ConLecheX86.F2.Model2.Memo2
import ConLecheX86.Prove.Store.BvarView
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.Prove.F11.ExtKeep.Base

open Kraken.X64

section census_hand_0

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.EnvKeepRead

namespace ConLecheX86.F2Hand

local macro "hom" : tactic => `(tactic| ((try simp only [Handle] at *); omega))

/-- Image of `BelowKeep.addNode_extTop`: the node is placed at `placeU st.top v ≥ st.top`, the new top is
`placeU st.top v + v.units` with `units > 0`. `hv`: the index does not have it. -/
theorem addNode_extTop2 (st : Store) (v : Node) (hv : st.index[v]? = none) : ExtTop st (ConLecheX86.Link.addNode2 st v) := by
  intro ht
  have hup := Node.units_pos v
  have hpl := top_le_place st.top v
  refine ⟨⟨fun g ent he => ?_, fun w g hg => ?_, ⟨fun w g hg => ?_, fun g ent he => ?_⟩⟩, ⟨fun g ent he => ?_, ?_, rfl⟩, fun g hg => ?_⟩
  · rw [ConLecheX86.Link.addNode2_nodes] at he
    show g < placeU st.top v + v.units
    split at he
    · rename_i hg; rw [← hg]; hom
    · have := ht.1 g ent he; hom
  · rw [ConLecheX86.Link.addNode2_index] at hg
    rw [ConLecheX86.Link.addNode2_node?]
    split at hg
    · rename_i hvw
      obtain rfl := Option.some.inj hg
      subst hvw
      simp
    · have hn := ht.2.1 w g hg
      have hlt : g < st.top := by
        unfold Store.node? at hn
        cases he : st.nodes[g]? with
        | none => rw [he] at hn; cases hn
        | some ent => exact ht.1 g ent he
      have hne : placeU st.top v ≠ g := by hom
      rw [ite_eq_right hne]; exact hn
  · rw [ConLecheX86.Link.addNode2_node?] at hg
    rw [ConLecheX86.Link.addNode2_index]
    split at hg
    · rename_i hg'
      rw [ite_eq_left (Option.some.inj hg), hg']
    · have hi := ht.2.2.index w g hg
      have hne : v ≠ w := by rintro rfl; rw [hv] at hi; cases hi
      rw [ite_eq_right hne]; exact hi
  · rw [ConLecheX86.Link.addNode2_nodes] at he
    show g + ent.node.words ≤ placeU st.top v + v.units
    split at he
    · rename_i hg; cases he; rw [← hg]; exact Nat.add_le_add_left (Node.words_le_units v) _
    · exact Nat.le_trans (ht.2.2.span g ent he) (Nat.le_trans hpl (Nat.le_add_right _ _))
  · have hne : placeU st.top v ≠ g := by have := ht.1 g ent he; hom
    rw [ConLecheX86.Link.addNode2_nodes, ite_eq_right hne, he]
  · show st.top ≤ placeU st.top v + v.units
    hom
  · have hne : placeU st.top v ≠ g := by hom
    rw [ConLecheX86.Link.addNode2_nodes, ite_eq_right hne]

/-- Image of `EnvKeepRead.intern_flags` at sigma(Store.intern) = internC2: every arm (found, chunk hit = `hitSt`,
added) keeps `decl`, `natRes`, `strRes`. -/
theorem intern_flagsC2 {st st' : Store} {v : Node} {h : Handle} (hi : st.internC2 v = some (h, st')) :
    DeclFlags st st' := by
  rcases ConLecheX86.Model.Store.internC2_cases hi with ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl

end ConLecheX86.F2Hand

end census_hand_0

section census_hand_1

set_option autoImplicit false

open ConLeche ConLecheX86.Model

namespace ConLecheX86.F2Hand

theorem store_putURaw2h (L : ConLecheX86.Model.Lim2) (s : ConLecheX86.Model.RState) (e : Bool)
    (sl : ConLecheX86.Model.Slot) (k v : ConLecheX86.Model.Handle) :
    (ConLecheX86.Model.RState.putURaw2 L s e sl k v).store = s.store := by
  unfold ConLecheX86.Model.RState.putURaw2
  split
  · rfl
  · rfl
  · exact ConLecheX86.Prove.F11.EnvKeepRead.Knot.store_putURaw s _ _ k v

end ConLecheX86.F2Hand

end census_hand_1

section census_hand_2

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.Prove.F11.BelowKeep

namespace ConLecheX86.F2Hand

end ConLecheX86.F2Hand

end census_hand_2

section census_hand_3

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.F2Hand

end ConLecheX86.F2Hand

end census_hand_3

section census_hand_4

set_option autoImplicit false

namespace ConLecheX86.F2Hand

end ConLecheX86.F2Hand

end census_hand_4

section census_hand_5

set_option autoImplicit false

namespace ConLecheX86.F2Hand

/-- Image of `PinsC.mkApp_cases`: an application node is 12 bytes (`Node.small`), so `placeU` puts it at the old
top; `mkApp2` either finds it (store unchanged) or adds it at `st.top`. -/
theorem mkApp_cases2 : ∀ {st st' : ConLecheX86.Model.Store} {f a h : ConLecheX86.Model.Handle},
    st.mkApp2 f a = some (h, st') →
      st' = st ∨
        h = st.top ∧ st' = ConLecheX86.Link.addNode2 st
          (ConLecheX86.Model.Node.e (ConLecheX86.Model.NodeE.app f a)) := by
  intro st st' f a h hmk
  rcases ConLecheX86.Link.intern2_cases hmk with ⟨-, rfl⟩ | ⟨-, -, -, h1, h2⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨h1, h2⟩

end ConLecheX86.F2Hand

end census_hand_5

section census_hand_6

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.F2Hand

/-- Image of `View.node_pre` (private): below the old top the added node changes nothing (`placeU ≥ top`). -/
theorem node_pre2 {st : ConLecheX86.Model.Store} {v : ConLecheX86.Model.Node} {c : ConLecheX86.Model.Handle}
    (hlt : c < st.top) : (ConLecheX86.Link.addNode2 st v).node? c = st.node? c := by
  have hpl := top_le_place st.top v
  have hne : placeU st.top v ≠ c := by
    intro he; rw [he] at hpl; exact absurd hlt (Nat.not_lt.mpr hpl)
  rw [ConLecheX86.Link.addNode2_node?, ite_eq_right hne]

end ConLecheX86.F2Hand

end census_hand_6

section census_hand_7

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.F2Hand

end ConLecheX86.F2Hand

end census_hand_7

section census_hand_8

set_option autoImplicit false

namespace ConLecheX86.F2Hand

end ConLecheX86.F2Hand

end census_hand_8

section census_hand_9

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.F2Hand

end ConLecheX86.F2Hand

end census_hand_9

section census_hand_10

set_option autoImplicit false

namespace ConLecheX86.F2Hand

end ConLecheX86.F2Hand
end census_hand_10

section census_hand_11

set_option autoImplicit false

namespace ConLecheX86.F2Hand

section ExtKeepHand
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

local macro "homEK" : tactic => `(tactic| ((try simp only [Handle] at *); omega))

/-- Image of `ExtKeep.addNode_extTop`: `addNode_extTop2` (BelowKeep) with the index's other half and the nodes' ends. -/
theorem addNode_extTopEK2 : ∀ (st : ConLecheX86.Model.Store) (v : ConLecheX86.Model.Node), st.index[v]? = none →
    ConLecheX86.Prove.F11.ExtKeep.ExtTop st (ConLecheX86.Link.addNode2 st v) := by
  intro st v hv ht
  have hup := Node.units_pos v
  have hwu := Node.words_le_units v
  have hpl := top_le_place st.top v
  refine ⟨⟨fun g ent he => ?_, fun w g hg => ?_, ⟨fun w g hg => ?_, fun g ent he => ?_⟩⟩, ⟨⟨fun g ent he => ?_, ?_, rfl⟩, fun g hg => ?_⟩⟩
  · rw [ConLecheX86.Link.addNode2_nodes] at he
    show g < placeU st.top v + v.units
    split at he
    · rename_i hg; rw [← hg]; homEK
    · have := ht.1 g ent he; homEK
  · rw [ConLecheX86.Link.addNode2_index] at hg
    rw [ConLecheX86.Link.addNode2_node?]
    split at hg
    · rename_i hvw
      obtain rfl := Option.some.inj hg
      subst hvw
      simp
    · have hn := ht.2.1 w g hg
      have hlt : g < st.top := by
        unfold Store.node? at hn
        cases he : st.nodes[g]? with
        | none => rw [he] at hn; cases hn
        | some ent => exact ht.1 g ent he
      have hne : placeU st.top v ≠ g := by homEK
      rw [ite_eq_right hne]; exact hn
  · rw [ConLecheX86.Link.addNode2_node?] at hg
    rw [ConLecheX86.Link.addNode2_index]
    split at hg
    · rename_i hg'
      rw [ite_eq_left (Option.some.inj hg), hg']
    · have hi := ht.2.2.index w g hg
      have hne : v ≠ w := by rintro rfl; rw [hv] at hi; cases hi
      rw [ite_eq_right hne]; exact hi
  · rw [ConLecheX86.Link.addNode2_nodes] at he
    show g + ent.node.words ≤ placeU st.top v + v.units
    split at he
    · rename_i hg; cases he; rw [← hg]; homEK
    · have := ht.2.2.span g ent he; homEK
  · have hne : placeU st.top v ≠ g := by have := ht.1 g ent he; homEK
    rw [ConLecheX86.Link.addNode2_nodes, ite_eq_right hne, he]
  · show st.top ≤ placeU st.top v + v.units
    homEK
  · have hne : placeU st.top v ≠ g := by homEK
    rw [ConLecheX86.Link.addNode2_nodes, ite_eq_right hne]

end ExtKeepHand

end ConLecheX86.F2Hand
end census_hand_11
