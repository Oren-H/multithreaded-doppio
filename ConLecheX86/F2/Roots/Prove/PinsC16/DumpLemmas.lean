import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.Prove.PinsC16.DumpLemmas

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.PinsC16.Dump

/-- `PinsC16.Dump.intern_ext` at `internC2` (the image at the present base). -/
theorem intern_extC2 {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF)
    (hi : st.internC2 v = some (h, st')) : Store.Ext st st' := by
  rcases internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
  · exact Store.Ext.refl _
  · exact hitSt_ext _ _
  · exact addNode2_ext hwf v

/-- `PinsC16.Dump.intern_decl` at `internC2` (the image at the present base). -/
theorem intern_declC2 {st st' : Store} {v : Node} {h : Handle} (hi : st.internC2 v = some (h, st')) :
    st'.decl = st.decl ∧ st'.natRes = st.natRes ∧ st'.strRes = st.strRes := by
  rcases internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem decodeN_old {st : Store} (hwf : st.WF) {v : Node} {g : Handle} (hg : g ≠ placeU st.top v)
    (hd : ((ConLecheX86.Link.addNode2 st v).decodeN g).isSome = true) : (st.decodeN g).isSome = true := by
  obtain ⟨w, hw⟩ := ConLecheX86.Prove.PinsC16.Dump.viewN_of_decodeN hd
  have hn := ConLecheX86.Prove.PinsC16.Dump.node_of_viewN hw
  rw [ConLecheX86.Link.addNode2_node?, ite_eq_right (fun e => absurd e.symm hg)] at hn
  unfold Store.node? at hn
  obtain ⟨ent, hent, he⟩ := Option.map_eq_some_iff.mp hn
  have hdec := hwf.decodes g ent hent
  rw [he] at hdec
  exact hdec

theorem decodeN_top_name {st : Store} {v : Node}
    (hd : ((ConLecheX86.Link.addNode2 st v).decodeN (placeU st.top v)).isSome = true) : ∃ p, v = .n p := by
  obtain ⟨w, hw⟩ := ConLecheX86.Prove.PinsC16.Dump.viewN_of_decodeN hd
  have hn := ConLecheX86.Prove.PinsC16.Dump.node_of_viewN hw
  rw [ConLecheX86.Link.addNode2_node?, ite_eq_left rfl] at hn
  exact ⟨w, Option.some.inj hn⟩

end ConLecheX86.F2.Prove.PinsC16.Dump
