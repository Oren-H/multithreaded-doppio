import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Prove.Store.BvarView

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.PinsC16

/-- The pad step keeps the names that decode (`padTop2` moves only the top; `decodeN` reads the nodes). -/
theorem decodeN_of_padTop2 {st : Store} {v : Node} {h : Handle} {n : ConLeche.Name}
    (hd : (st.padTop2 v).decodeN h = some n) : st.decodeN h = some n := by
  induction n generalizing h with
  | anonymous => exact ConLecheX86.Link.decodeN_intro (st := st) (v := .anonymous) (ConLecheX86.Link.decodeN_inv hd)
  | str p x ih =>
    obtain ⟨ph, xh, hv, h1, h2, hp, hs⟩ := ConLecheX86.Link.decodeN_inv hd
    exact ConLecheX86.Link.decodeN_intro (st := st) hv h1 h2 (ih hp) hs
  | num p k ih =>
    obtain ⟨ph, hv, h1, hp⟩ := ConLecheX86.Link.decodeN_inv hd
    exact ConLecheX86.Link.decodeN_intro (st := st) hv h1 (ih hp)

/-- A chunk hit's state keeps the names that decode (`hitSt` is the store or its pad step). -/
theorem decodeN_of_hitSt {st : Store} {v : Node} {h : Handle} {n : ConLeche.Name}
    (hd : (st.hitSt v).decodeN h = some n) : st.decodeN h = some n := by
  rw [Store.hitSt_eq] at hd
  split at hd
  · exact hd
  · exact decodeN_of_padTop2 hd

/-- An `internC2` of a node that is not a bvar node keeps the bvar table. -/
theorem bvarOK_of_internC2 {st st' : Store} {b : BvarImg} (hwf : st.WF) (hb : BvarOK st b) {v : Node}
    (hv : ∀ i, v ≠ .e (.bvar i)) {h : Handle} (hi : st.internC2 v = some (h, st')) : BvarOK st' b := by
  rcases internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
  · exact hb
  · exact ⟨hb.len, hb.sound, hb.complete⟩
  · have hX := ConLecheX86.Link.addNode2_ext hwf v
    refine ⟨hb.len, fun i hi hs => hX.node? (hb.sound i hi hs), fun g i hg => ?_⟩
    rw [ConLecheX86.Link.addNode2_node?] at hg
    split at hg
    · exact absurd (Option.some.inj hg) (hv i)
    · exact hb.complete g i hg

end ConLecheX86.F2.Prove.PinsC16
