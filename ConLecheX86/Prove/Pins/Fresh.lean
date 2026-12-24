import ConLecheX86.Prove.Pins.View
import ConLecheX86.Compose.Bridge.FreshFromDef

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Pins

open ConLecheX86.Compose.Bridge (FreshFrom)
open ConLecheX86.Prove.F7 (cacheWords)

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
