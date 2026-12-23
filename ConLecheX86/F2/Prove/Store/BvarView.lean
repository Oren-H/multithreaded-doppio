import ConLecheX86.F2.Store.Link2
import ConLecheX86.Prove.Store.BvarView

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.Prove.Store

variable {st st' : Store} {b : BvarImg}

/-- **Every maker of another kind keeps the bvar table** (second form): an `intern2` of a node that is not a bvar
node. -/
theorem BvarOK.of_intern2 (hwf : st.WF) (hb : BvarOK st b) {v : Node} (hv : ∀ i, v ≠ .e (.bvar i))
    {h : Handle} (hi : st.intern2 v = some (h, st')) : BvarOK st' b := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact hb
  · have hX := ConLecheX86.Link.addNode2_ext hwf v
    refine ⟨hb.len, fun i hi hs => hX.node? (hb.sound i hi hs), fun g i hg => ?_⟩
    rw [ConLecheX86.Link.addNode2_node?] at hg
    split at hg
    · exact absurd (Option.some.inj hg) (hv i)
    · exact hb.complete g i hg

theorem BvarOK.of_mkApp2 (hwf : st.WF) (hb : BvarOK st b) {f a h : Handle}
    (hi : st.mkApp2 f a = some (h, st')) : BvarOK st' b :=
  hb.of_intern2 hwf (fun _ e => by cases e) hi

theorem BvarOK.of_mkLam2 (hwf : st.WF) (hb : BvarOK st b) {t c h : Handle}
    (hi : st.mkLam2 t c = some (h, st')) : BvarOK st' b :=
  hb.of_intern2 hwf (fun _ e => by cases e) hi

theorem BvarOK.of_mkForallE2 (hwf : st.WF) (hb : BvarOK st b) {t c h : Handle}
    (hi : st.mkForallE2 t c = some (h, st')) : BvarOK st' b :=
  hb.of_intern2 hwf (fun _ e => by cases e) hi

end ConLecheX86.Prove.Store
