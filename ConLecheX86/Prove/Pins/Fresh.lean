import ConLecheX86.Prove.Pins.View
import ConLecheX86.Compose.Bridge.FreshFromDef

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Pins

open ConLecheX86.Compose.Bridge (FreshFrom)
open ConLecheX86.Prove.F7 (cacheWords)

theorem fresh_refl (st : Store) (img : StoreImg) : FreshFrom st st img :=
  ConLecheX86.Compose.Bridge.FreshFrom.refl st img

/-- **The store kept, the image grown**: the nodes' words lie below the old top, which `Grow` keeps. -/
theorem fresh_grow {st0 st : Store} {img img' : StoreImg} (hf : FreshFrom st0 st img) (hok : StoreImgOK st img)
    (hgr : Grow img img') : FreshFrom st0 st img' := by
  intro g ent hg hn w hw
  have hsp := (hok.wf.span g ent hg).2
  have hlt := ConLecheX86.Compose.Bridge.cacheWords_lt ent.node hw
  exact (hgr.old (g + w) (by rw [hok.top]; simp only [Handle] at hsp ⊢; omega)).trans (hf g ent hg hn w hw)

/-- **Two steps in a row**: `a → b` then `b → c`, with `c` extending `b`, `ib` standing for `b`, `ib` grown to
`ic`. -/
theorem fresh_trans {a b c : Store} {ib ic : StoreImg} (h1 : FreshFrom a b ib) (hok : StoreImgOK b ib)
    (hx : Store.Ext b c) (hgr : Grow ib ic) (h2 : FreshFrom b c ic) : FreshFrom a c ic := by
  intro g ent hc ha w hw
  cases hb : b.nodes[g]? with
  | none => exact h2 g ent hc hb w hw
  | some ent' =>
    have e : ent' = ent := Option.some.inj ((hx.nodes g ent' hb).symm.trans hc)
    subst e
    exact fresh_grow h1 hok hgr g ent' hb ha w hw

/-- `fresh_grow` at the whole image. -/
theorem fresh_growW {st0 st : Store} {w w' : WholeImg} {anonH lzH : Handle} (hf : FreshFrom st0 st w.img)
    (hok : StoreOK st w anonH lzH) (hgr : WGrow w w') : FreshFrom st0 st w'.img :=
  fresh_grow hf hok.1.img hgr

/-- `fresh_trans` at the whole image. -/
theorem fresh_transW {a b c : Store} {w1 w2 : WholeImg} {anonH lzH : Handle} (h1 : FreshFrom a b w1.img)
    (hok : StoreOK b w1 anonH lzH) (hx : Store.Ext b c) (hgr : WGrow w1 w2) (h2 : FreshFrom b c w2.img) :
    FreshFrom a c w2.img :=
  fresh_trans h1 hok.1.img hx hgr h2

/-- **One maker call**: the node `v` interned at `h`, the image grown, the maker post's `Fresh0` for each of
`v`'s cache words. -/
theorem fresh_of_intern {st st' : Store} {img img' : StoreImg} {v : Node} {h : Handle} (hok : StoreImgOK st img)
    (hi : st.intern v = some (h, st')) (hgr : Grow img img') (hfr : ∀ w ∈ cacheWords v, Fresh0 img img' h w) :
    FreshFrom st st' img' :=
  (fresh_refl st img).intern hok hi hgr hfr

/-- `fresh_of_intern` at the whole image. -/
theorem fresh_of_internW {st st' : Store} {w : WholeImg} {img' : StoreImg} {anonH lzH : Handle} {v : Node}
    {h : Handle} (hok : StoreOK st w anonH lzH) (hi : st.intern v = some (h, st')) (hgr : Grow w.img img')
    (hfr : ∀ k ∈ cacheWords v, Fresh0 w.img img' h k) : FreshFrom st st' img' :=
  fresh_of_intern hok.1.img hi hgr hfr

/-- A node with the one cache word 2 (every expression node but a constant, a level, a name). -/
theorem fresh_of_intern1 {st st' : Store} {img img' : StoreImg} {v : Node} {h : Handle} (hok : StoreImgOK st img)
    (hi : st.intern v = some (h, st')) (hgr : Grow img img') (hc : cacheWords v = [2]) (hfr : Fresh0 img img' h 2) :
    FreshFrom st st' img' :=
  fresh_of_intern hok hi hgr (fun w hw => by rw [hc, List.mem_singleton] at hw; subst hw; exact hfr)

/-- A constant node: cache words 2 and 3. -/
theorem fresh_of_intern2 {st st' : Store} {img img' : StoreImg} {v : Node} {h : Handle} (hok : StoreImgOK st img)
    (hi : st.intern v = some (h, st')) (hgr : Grow img img') (hc : cacheWords v = [2, 3])
    (hfr2 : Fresh0 img img' h 2) (hfr3 : Fresh0 img img' h 3) : FreshFrom st st' img' :=
  fresh_of_intern hok hi hgr (fun w hw => by
    rw [hc] at hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact hfr2
    · rw [List.mem_singleton] at hw; subst hw; exact hfr3)

/-- A node with no cache word (a level list, a string chunk): no `Fresh0` needed. -/
theorem fresh_of_intern0 {st st' : Store} {img img' : StoreImg} {v : Node} {h : Handle} (hok : StoreImgOK st img)
    (hi : st.intern v = some (h, st')) (hgr : Grow img img') (hc : cacheWords v = []) : FreshFrom st st' img' :=
  fresh_of_intern hok hi hgr (fun w hw => by rw [hc] at hw; cases hw)

/-- **A step followed by one maker call** at the whole image: `FreshFrom a b w1.img`, then the node `v` interned
on `b` (store `c`, image `w2`), the image grown, the maker's `Fresh0` for `v`'s cache words. -/
theorem fresh_after {a b c : Store} {w1 w2 : WholeImg} {anonH lzH : Handle} {v : Node} {h : Handle}
    (h1 : FreshFrom a b w1.img) (hok : StoreOK b w1 anonH lzH) (hi : b.intern v = some (h, c))
    (hgr : WGrow w1 w2) (hfr : ∀ k ∈ cacheWords v, Fresh0 w1.img w2.img h k) : FreshFrom a c w2.img :=
  h1.intern hok.1.img hi hgr hfr

/-- **The whole image's other tables kept in place**: T_GEN's base and size, the bvar table's base. -/
def WGeo (w w' : WholeImg) : Prop := w'.g.base = w.g.base ∧ w'.g.lg = w.g.lg ∧ w'.bv.base = w.bv.base

theorem WGeo.refl (w : WholeImg) : WGeo w w := ⟨rfl, rfl, rfl⟩

theorem WGeo.trans {w1 w2 w3 : WholeImg} (h1 : WGeo w1 w2) (h2 : WGeo w2 w3) : WGeo w1 w3 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- A hot-table maker: only the store image changes. -/
theorem WGeo.img (w : WholeImg) (img' : StoreImg) : WGeo w { w with img := img' } := ⟨rfl, rfl, rfl⟩

/-- A T_GEN maker (`GenMadePost`'s two equations), the bvar table kept. -/
theorem WGeo.gen {w : WholeImg} {img' : StoreImg} {g' : GenImg} (hb : g'.base = w.g.base) (hlg : g'.lg = w.g.lg) :
    WGeo w ⟨img', g', w.bv⟩ := ⟨hb, hlg, rfl⟩

/-- The bvar maker: T_GEN kept. -/
theorem WGeo.bvar {w : WholeImg} {img' : StoreImg} {bv' : BvarImg} (hb : bv'.base = w.bv.base) :
    WGeo w ⟨img', w.g, bv'⟩ := ⟨rfl, rfl, hb⟩

end ConLecheX86.Prove.Pins
