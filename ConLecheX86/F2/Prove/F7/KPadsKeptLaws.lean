import ConLecheX86.F2.Prove.F7.Knot

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7

/-- A pad of the larger store is a pad of the smaller one (`Store.Ext` keeps every old node). -/
theorem padAt_of_ext {st st' : Store} (hx : st.Ext st') {u : Nat} (hp : st'.PadAt u) : st.PadAt u :=
  ⟨hp.1, fun g e he hc => hp.2 g e (hx.nodes g e he) hc⟩

/-- An image that is not written keeps its pads, over any two stores. -/
theorem KPadsKept.of_eq (st st' : Store) (img : StoreImg2) : KPadsKept st st' img img := fun _ _ _ => rfl

theorem KPadsKept.refl (st : Store) (img : StoreImg2) : KPadsKept st st img img := KPadsKept.of_eq st st img

/-- **`KPadsKept` composes over two store extensions.** -/
theorem KPadsKept.trans {a b c : Store} {i0 i1 i2 : StoreImg2} (hab : a.Ext b) (hbc : b.Ext c)
    (h1 : KPadsKept a b i0 i1) (h2 : KPadsKept b c i1 i2) : KPadsKept a c i0 i2 := by
  intro u hu hp
  rw [h2 u (Nat.lt_of_lt_of_le hu hab.top) hp, h1 u hu (padAt_of_ext hbc hp)]

theorem KPadsKept.of_old {st st' : Store} {img img' : StoreImg2} (htop : img.top = st.top)
    (hold : ∀ j, j < img.top → img'.us.getD j 0 = img.us.getD j 0) : KPadsKept st st' img img' :=
  fun u hu _ => hold u (by rw [htop]; exact hu)

/-- A write that changes only units inside the NEW store's nodes (every unit outside them keeps its word) keeps the
pads: a pad is in no node. -/
theorem KPadsKept.of_cover {st st' : Store} {img img' : StoreImg2}
    (hoff : ∀ u, (∀ (h : Handle) (e : Entry), st'.nodes[h]? = some e → ¬ (h ≤ u ∧ u < h + e.node.units)) →
      img'.us.getD u 0 = img.us.getD u 0) : KPadsKept st st' img img' :=
  fun u _ hp => hoff u hp.2

end ConLecheX86.F2.Prove.F7
