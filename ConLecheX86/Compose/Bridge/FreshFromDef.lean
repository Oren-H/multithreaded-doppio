import ConLecheX86.Prove.F7.Knot

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.Compose.Bridge

open ConLecheX86.Prove.F7 (cacheWords StoreStep)

/-- **Every node of `st` that `st0` does not have has its cache words 0 in `img`.** -/
def FreshFrom (st0 st : Store) (img : StoreImg) : Prop :=
  ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → st0.nodes[h]? = none →
    ∀ w ∈ cacheWords ent.node, img.ws.getD (h + w) 0#64 = 0#64

theorem FreshFrom.refl (st : Store) (img : StoreImg) : FreshFrom st st img := by
  intro h ent he hn
  rw [he] at hn
  cases hn

/-- A cache word lies inside its node. -/
theorem cacheWords_lt (v : Node) {w : Nat} (hw : w ∈ cacheWords v) : w < v.words := by
  rcases v with e | l | us | n | x | x
  · cases e <;> simp [cacheWords, Node.words] at hw ⊢ <;> (try split) <;> omega
  · simp [cacheWords, Node.words] at hw ⊢; omega
  · simp [cacheWords] at hw
  · cases n <;> simp [cacheWords, Node.words] at hw ⊢ <;> omega
  · simp [cacheWords] at hw
  · simp [cacheWords] at hw

/-- **One `intern` keeps `FreshFrom`**, with the made node's cache words 0 (`Fresh0`) and the image grown. -/
theorem FreshFrom.intern {st0 st st' : Store} {img img' : StoreImg} {v : Node} {h : Handle}
    (hf : FreshFrom st0 st img) (hok : StoreImgOK st img) (hint : st.intern v = some (h, st'))
    (hgr : Grow img img') (hfr : ∀ w ∈ cacheWords v, Fresh0 img img' h w) : FreshFrom st0 st' img' := by
  have old : ∀ (g : Handle) (ent : Entry), st.nodes[g]? = some ent → st0.nodes[g]? = none →
      ∀ w ∈ cacheWords ent.node, img'.ws.getD (g + w) 0#64 = 0#64 := by
    intro g ent hg hn w hw
    have hsp := (hok.wf.span g ent hg).2
    have hlt := cacheWords_lt ent.node hw
    exact (hgr.old (g + w) (by rw [hok.top]; simp only [Handle] at hsp ⊢; omega)).trans (hf g ent hg hn w hw)
  intro g ent hg hn w hw
  rcases ConLecheX86.Link.intern_cases hint with ⟨-, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
  · exact old g ent hg hn w hw
  · rw [ConLecheX86.Link.addNode_nodes] at hg
    split at hg
    · rename_i htop
      subst htop
      cases hg
      exact hfr w hw (Nat.le_of_eq hok.top)
    · exact old g ent hg hn w hw

end ConLecheX86.Compose.Bridge
