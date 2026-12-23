import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.View.RBitsIntern
import ConLecheX86.Prove.Store.BvarView
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Bridge.MakerKnot

/-- A pad-first intern grows the store (found: unchanged or padded; missing: added at the placement). -/
theorem ext_of_internC2 {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF)
    (hint : st.internC2 v = some (h, st')) : st.Ext st' := by
  rcases internC2_cases hint with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
  · exact Store.Ext.refl _
  · exact hitSt_ext _ _
  · exact ConLecheX86.Link.addNode2_ext hwf v

/-- A pad-first intern's store step (second form): its image grew, the made node's cache words are 0, `decl` and
the literal flags unchanged, the R clause by `storeStepR_internC2'`. -/
theorem storeStep_of_internC2 {st st' : Store} {img img' : StoreImg2} {v : Node} {h : Handle}
    (hok : StoreImgOK2 st img) (hint : st.internC2 v = some (h, st'))
    (hf : ∀ w ∈ ConLecheX86.F2.Prove.F7.cacheWords2 v, Fresh02 img img' h w) (hgr : Grow2 img img')
    (hwf' : st'.WF) :
    ConLecheX86.F2.Prove.F7.StoreStep2 st st' img img' := by
  have hfl := ConLecheX86.F2.Prove.View.internC2_fields hint
  refine ⟨hgr, ?_, hfl.1, hfl.2.1, hfl.2.2,
    ConLecheX86.F2.Prove.View.storeStepR_internC2' hok.wf hwf' hint⟩
  intro g ent hg' hn w hw
  rcases internC2_cases hint with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, rfl, rfl⟩
  · rw [hg'] at hn; exact absurd hn (by simp)
  · rw [hitSt_nodes] at hg'
    rw [hg'] at hn; exact absurd hn (by simp)
  · rw [ConLecheX86.Link.addNode2_nodes] at hg'
    split at hg'
    · rename_i htop
      subst htop
      cases hg'
      exact hf w hw (by rw [hok.top]; exact top_le_place _ _)
    · rw [hg'] at hn; exact absurd hn (by simp)

theorem bvarOK_of_internC2 {st st' : Store} {b : BvarImg} (hwf : st.WF) (hb : BvarOK st b) {v : Node}
    (hv : ∀ i, v ≠ .e (.bvar i)) {h : Handle} (hi : st.internC2 v = some (h, st')) : BvarOK st' b := by
  rcases internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
  · exact hb
  · exact ⟨hb.len, fun i hi hs => by rw [hitSt_node?]; exact hb.sound i hi hs,
      fun g i hg => hb.complete g i (by rw [hitSt_node?] at hg; exact hg)⟩
  · have hX := ConLecheX86.Link.addNode2_ext hwf v
    refine ⟨hb.len, fun i hi hs => hX.node? (hb.sound i hi hs), fun g i hg => ?_⟩
    rw [ConLecheX86.Link.addNode2_node?] at hg
    split at hg
    · exact absurd (Option.some.inj hg) (hv i)
    · exact hb.complete g i hg

end ConLecheX86.F2.Compose.Bridge.MakerKnot
