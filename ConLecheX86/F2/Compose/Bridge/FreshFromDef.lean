import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Compose.Bridge.FreshFromDef

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Bridge
open_if_ns ConLecheX86.Compose.Bridge
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

open ConLecheX86.F2.Prove.F7 (cacheWords2)

/-- **Every node of `st` that `st0` does not have has its cache words 0 in `img`.** -/
def FreshFrom (st0 st : Store) (img : StoreImg2) : Prop :=
  ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → st0.nodes[h]? = none →
    ∀ w ∈ cacheWords2 ent.node, u64At img.us (h + 2 * w) = 0#64

theorem FreshFrom.refl (st : Store) (img : StoreImg2) : FreshFrom st st img := by
  intro h ent he hn
  rw [he] at hn
  cases hn

/-- A cache word's two units lie inside its node (a node with cache words is not 12 bytes: `2 * words` units). -/
theorem cacheWords2_lt (v : Node) {w : Nat} (hw : w ∈ cacheWords2 v) : 2 * w + 1 < v.units := by
  unfold cacheWords2 at hw
  cases hs : v.small
  · rw [hs] at hw
    have h1 := ConLecheX86.Compose.Bridge.cacheWords_lt v hw
    unfold Node.units; rw [hs]; simp only [Bool.false_eq_true, ite_false]; omega
  · rw [hs] at hw; simp at hw

/-- **One `internC2` keeps `FreshFrom`**, with the made node's cache words 0 (`Fresh02`) and the image grown. -/
theorem FreshFrom.intern {st0 st st' : Store} {img img' : StoreImg2} {v : Node} {h : Handle}
    (hf : FreshFrom st0 st img) (hok : StoreImgOK2 st img) (hint : st.internC2 v = some (h, st'))
    (hgr : Grow2 img img') (hfr : ∀ w ∈ cacheWords2 v, Fresh02 img img' h w) : FreshFrom st0 st' img' := by
  have old : ∀ (g : Handle) (ent : Entry), st.nodes[g]? = some ent → st0.nodes[g]? = none →
      ∀ w ∈ cacheWords2 ent.node, u64At img'.us (g + 2 * w) = 0#64 := by
    intro g ent hg hn w hw
    have hsp := (hok.wf2.span g ent hg).2
    have hlt := cacheWords2_lt ent.node hw
    have e0 := hgr.old (g + 2 * w) (by rw [hok.top]; simp only [Handle] at hsp ⊢; omega)
    have e1 := hgr.old (g + 2 * w + 1) (by rw [hok.top]; simp only [Handle] at hsp ⊢; omega)
    have hz := hf g ent hg hn w hw
    unfold u64At at hz ⊢
    rw [e0, e1]; exact hz
  intro g ent hg hn w hw
  rcases Store.internC2_cases hint with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, rfl, rfl⟩
  · exact old g ent hg hn w hw
  · exact old g ent hg hn w hw
  · rw [ConLecheX86.Link.addNode2_nodes] at hg
    split at hg
    · rename_i htop
      subst htop
      cases hg
      exact hfr w hw (by rw [hok.top]; exact top_le_place st.top v)
    · exact old g ent hg hn w hw

end ConLecheX86.F2.Compose.Bridge
