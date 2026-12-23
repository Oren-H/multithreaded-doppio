import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.Prove.PinsC16.MkWhole
import ConLecheX86.F2.Prove.PinsC16.ReadSpec

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.PinsC16

/-- `PinsC16.intern_ext` at `intern2`. -/
theorem intern_ext {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF)
    (hi : st.intern2 v = some (h, st')) : Store.Ext st st' := by
  rcases intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact Store.Ext.refl _
  · exact addNode2_ext hwf v

theorem decodeN_old {st : Store} (hwf : st.WF) {v : Node} {g : Handle} (hg : g ≠ placeU st.top v)
    (hd : ((ConLecheX86.Link.addNode2 st v).decodeN g).isSome = true) : (st.decodeN g).isSome = true := by
  obtain ⟨w, hw⟩ := ConLecheX86.Prove.PinsC16.viewN_of_decodeN hd
  have hn := ConLecheX86.Prove.PinsC16.node_of_viewN hw
  rw [ConLecheX86.Link.addNode2_node?, ite_eq_right (fun e => absurd e.symm hg)] at hn
  unfold Store.node? at hn
  obtain ⟨ent, hent, he⟩ := Option.map_eq_some_iff.mp hn
  have hdec := hwf.decodes g ent hent
  rw [he] at hdec
  exact hdec

theorem decodeN_top_name {st : Store} {v : Node}
    (hd : ((ConLecheX86.Link.addNode2 st v).decodeN (placeU st.top v)).isSome = true) : ∃ p, v = .n p := by
  obtain ⟨w, hw⟩ := ConLecheX86.Prove.PinsC16.viewN_of_decodeN hd
  have hn := ConLecheX86.Prove.PinsC16.node_of_viewN hw
  rw [ConLecheX86.Link.addNode2_node?, ite_eq_left rfl] at hn
  exact ⟨w, Option.some.inj hn⟩

/-- Helper (claims no record name; the proof of `Env.name_word_lt_top2`): a name node's declaration word, units
`h + 4` and `h + 5`, lies below the top of a `WF2` store. -/
theorem name_unit_lt_top2 {st : Store} {h : Handle} {v : NodeN} (hwf : st.WF2)
    (hn : st.node? h = some (.n v)) : h + 5 < st.top := by
  unfold Store.node? at hn
  cases hent : st.nodes[h]? with
  | none => rw [hent] at hn; simp at hn
  | some ent =>
    rw [hent] at hn
    simp only [Option.map_some, Option.some.injEq] at hn
    have hsp := (hwf.span h ent hent).2
    have hw : 6 ≤ ent.node.units := by
      rw [hn]; cases v <;> simp [Node.units, Node.small, Node.words]
    calc h + 5 < h + 6 := Nat.lt_succ_self _
      _ ≤ h + ent.node.units := Nat.add_le_add_left hw h
      _ ≤ st.top := hsp

/-- `PinsC16.DeclWordOK.of_grow`, second form: the declaration words (unit `h + 4`, `DeclWordOK2`) stand when the
image of the same store grows (`Grow2`): a name's word lies below the top. -/
theorem DeclWordOK.of_grow {st : Store} {img img' : ConLecheX86.Prove.Store.StoreImg2}
    (hd : ConLecheX86.Prove.Store.DeclWordOK2 st img.us) (hok : ConLecheX86.Prove.Store.StoreImgOK2 st img)
    (hgr : ConLecheX86.Prove.Store.Grow2 img img') : ConLecheX86.Prove.Store.DeclWordOK2 st img'.us := by
  intro g hg
  obtain ⟨w, hw⟩ := ConLecheX86.Prove.PinsC16.viewN_of_decodeN hg
  have hlt := name_unit_lt_top2 hok.wf2 (ConLecheX86.Prove.PinsC16.node_of_viewN hw)
  have htop := hok.top
  rw [ConLecheX86.Prove.Store.u64At_congr (fun m hm => hgr.old m (by
    (try simp only [ConLecheX86.Model.Handle] at *); omega))]
  exact hd g hg

theorem StoreEnvOK.of_grow {st : Store} {w w' : ConLecheX86.Prove.Store.WholeImg2}
    {e : ConLecheX86.Prove.PinsC16.Env} {anonH lzH : Handle}
    (he : StoreEnvOK st w e) (hok : ConLecheX86.F2.Prove.Pins.StoreOK st w anonH lzH)
    (hg : ConLecheX86.Prove.Store.WGrow2 w w') : StoreEnvOK st w' e :=
  ⟨he.1, DeclWordOK.of_grow he.2.1 hok.1.img hg, he.2.2⟩

theorem StoreEnvOK.of_lr {st : Store} {w : ConLecheX86.Prove.Store.WholeImg2}
    {e e' : ConLecheX86.Prove.PinsC16.Env} (he : StoreEnvOK st w e)
    (hlr : e'.lr = e.lr) : StoreEnvOK st w e' := by
  unfold StoreEnvOK at he ⊢
  rw [hlr]
  exact he

end ConLecheX86.F2.Prove.PinsC16
