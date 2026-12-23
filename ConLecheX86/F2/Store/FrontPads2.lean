import ConLecheX86.F2.Store.PadsN2
import ConLecheX86.F2.Store.Views2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Model.Store

def FrontPads2 (st : Store) (us : List (BitVec 32)) : Prop := PadsOK2 st us

/-- **The entry store's pads**: `empty2 cap` has no node, so no pad lies after a node's end and no node ends below
the top. -/
theorem FrontPads2.empty2 {cap : Nat} {img : StoreImg2} (_hok : StoreImgOK2 (empty2 cap) img) :
    FrontPads2 (empty2 cap) img.us := by
  refine ⟨fun u _ _ ⟨h, e, he, _⟩ _ => ?_, fun h e he _ => ?_⟩
  · simp [Store.empty2] at he
  · simp [Store.empty2] at he

/-- **A hot maker** (`intern2` of a node outside the generation that is not a bvar node, 12 bytes: no pad), for
the tables' laws (`TablesKeep2`), which have no maker post: `PadsOK2.hot_ok`. -/
theorem FrontPads2.hot {st st' : Store} {v : Node} {h : Handle} {img img' : StoreImg2}
    (hok : StoreImgOK2 st img) (hvg : inGen v = false) (hv : ∀ i, v ≠ .e (.bvar i))
    (hi : st.intern2 v = some (h, st')) (hg : Grow2 img img') (hf : FrontPads2 st img.us) :
    FrontPads2 st' img'.us :=
  PadsOK2.hot_ok hok hvg hv hi hg hf

/-- **A step that keeps the store and every unit below its top** (FLAG's write is at a name node's unit; a step that
writes only the H slots or the side words). -/
theorem FrontPads2.frame {st st' : Store} {us us' : List (BitVec 32)} (hf : FrontPads2 st us) (hst : st' = st)
    (hus : ∀ u, u < st.top → us'.getD u 0 = us.getD u 0) : FrontPads2 st' us' :=
  PadsOK2.frame hf hst hus

end ConLecheX86.Model.Store
