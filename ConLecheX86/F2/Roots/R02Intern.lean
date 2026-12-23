import ConLecheX86.Prove.F11.ExtKeep.Base
import ConLecheX86.FlushCone.Cap16.PromoteGoTwoModel
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.F2

/-! ## ExtKeep -/

section ExtKeepR02
local macro "homR" : tactic => `(tactic| ((try simp only [Handle] at *); omega))

theorem Prove.F11.ExtKeep.addNode_extTop : ∀ (st : ConLecheX86.Model.Store) (v : ConLecheX86.Model.Node), st.index[v]? = none →
    ConLecheX86.Prove.F11.ExtKeep.ExtTop st (ConLecheX86.Link.addNode2 st v) := by
  intro st v hv ht
  have hup := Node.units_pos v
  have hwu := Node.words_le_units v
  have hpl := top_le_place st.top v
  refine ⟨⟨fun g ent he => ?_, fun w g hg => ?_, ⟨fun w g hg => ?_, fun g ent he => ?_⟩⟩, ⟨⟨fun g ent he => ?_, ?_, rfl⟩, fun g hg => ?_⟩⟩
  · rw [ConLecheX86.Link.addNode2_nodes] at he
    show g < placeU st.top v + v.units
    split at he
    · rename_i hg; rw [← hg]; homR
    · have := ht.1 g ent he; homR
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
      have hne : placeU st.top v ≠ g := by homR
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
    · rename_i hg; cases he; rw [← hg]; homR
    · have := ht.2.2.span g ent he; homR
  · have hne : placeU st.top v ≠ g := by have := ht.1 g ent he; homR
    rw [ConLecheX86.Link.addNode2_nodes, ite_eq_right hne, he]
  · show st.top ≤ placeU st.top v + v.units
    homR
  · have hne : placeU st.top v ≠ g := by homR
    rw [ConLecheX86.Link.addNode2_nodes, ite_eq_right hne]
end ExtKeepR02

/-- Image of `ExtKeep.intern_node` over `intern2` (way B). -/
theorem Prove.F11.ExtKeep.intern_node {st st' : ConLecheX86.Model.Store} {v : ConLecheX86.Model.Node}
    {h : ConLecheX86.Model.Handle} :
    ConLecheX86.Prove.F11.ExtKeep.StOK st → st.intern2 v = some (h, st') → st'.node? h = some v := by
  intro hok hi
  rcases ConLecheX86.Link.intern2_cases hi with ⟨hx, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
  · exact hok.2.1 v h hx
  · exact ConLecheX86.Link.addNode2_node_place st v

/-! ## The `WF` family: node found, store extended -/

private theorem node2 {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF)
    (hi : st.intern2 v = some (h, st')) : st'.node? h = some v := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨hx, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
  · exact (hwf.index v h).mp hx
  · exact ConLecheX86.Link.addNode2_node_place st v

private theorem ext2 {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF)
    (hi : st.intern2 v = some (h, st')) : st.Ext st' := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact Ext.refl _
  · exact ConLecheX86.Link.addNode2_ext hwf v

theorem Prove.F5c.lp_intern_node : ∀ {st st' : ConLecheX86.Model.Store} {v : ConLecheX86.Model.Node}
    {r : ConLecheX86.Model.Handle}, st.WF → st.intern2 v = some (r, st') → st'.node? r = some v :=
  fun hwf hi => node2 hwf hi

theorem Prove.F5c.lp_intern_ext : ∀ {st st' : ConLecheX86.Model.Store} {v : ConLecheX86.Model.Node}
    {r : ConLecheX86.Model.Handle}, st.WF → st.intern2 v = some (r, st') → st.Ext st' :=
  fun hwf hi => ext2 hwf hi

/-- Image of `F5c.lp_intern_found` over `intern2` (false over `internC2`, as
`intern_present`). -/
theorem Prove.F5c.lp_intern_found : ∀ {st st2 : ConLecheX86.Model.Store} {v : ConLecheX86.Model.Node}
    {r : ConLecheX86.Model.Handle}, st2.WF → st.Ext st2 → st.node? r = some v → st2.intern2 v = some (r, st2) := by
  intro st st2 v r h2 hx hn
  have hidx : st2.index[v]? = some r := (h2.index v r).mpr (hx.node? hn)
  unfold Store.intern2
  simp only [hidx]

theorem Prove.F5c.ILPGo.Facts.intern_ext : ∀ {st st' : ConLecheX86.Model.Store} {v : ConLecheX86.Model.Node}
    {r : ConLecheX86.Model.Handle}, st.WF → st.intern2 v = some (r, st') → st.Ext st' :=
  fun hwf hi => ext2 hwf hi

theorem Prove.Env.InstallQuot.intern_ext : ∀ {st st' : ConLecheX86.Model.Store} {v : ConLecheX86.Model.Node}
    {h : ConLecheX86.Model.Handle}, st.WF → st.intern2 v = some (h, st') → st.Ext st' :=
  fun hwf hi => ext2 hwf hi

/-! ## Fields an intern keeps (`decl`, the literal flags, the name nodes, the nodes below the top) -/

theorem Prove.Env.InstallQuot.intern_decl : ∀ {st st' : ConLecheX86.Model.Store} {v : ConLecheX86.Model.Node}
    {h : ConLecheX86.Model.Handle}, st.intern2 v = some (h, st') → st'.decl = st.decl := by
  intro st st' v h hi
  rcases ConLecheX86.Link.intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl

theorem Prove.Env.InstallQuot.intern_names : ∀ {st st' : ConLecheX86.Model.Store} {v : ConLecheX86.Model.Node}
    {h : ConLecheX86.Model.Handle}, st.intern2 v = some (h, st') →
    (∀ (w : ConLecheX86.Model.NodeN), v ≠ ConLecheX86.Model.Node.n w) →
    ∀ {g : ConLecheX86.Model.Handle} {w : ConLecheX86.Model.NodeN},
      st'.node? g = some (ConLecheX86.Model.Node.n w) → st.node? g = some (ConLecheX86.Model.Node.n w) := by
  intro st st' v h hi hv g w hg
  rcases ConLecheX86.Link.intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact hg
  · rw [ConLecheX86.Link.addNode2_node?] at hg
    split at hg
    · cases hg; exact absurd rfl (hv w)
    · exact hg

end ConLecheX86.F2
