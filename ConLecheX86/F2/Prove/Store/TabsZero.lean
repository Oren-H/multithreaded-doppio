import ConLecheX86.F2.Store.Core2

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.Prove.Store

/-- `TabsZeroOK2` for a new T_GEN image whose geometry facts are given. -/
theorem TabsZeroOK2.of_geom_gen {img img' : StoreImg2} {g g' : GenImg} (h : TabsZeroOK2 img g)
    (htabs : img'.tapp.base = img.tapp.base ∧ img'.tapp.lg = img.tapp.lg ∧ img'.tlam.base = img.tlam.base ∧
      img'.tlam.lg = img.tlam.lg ∧ img'.tpi.base = img.tpi.base ∧ img'.tpi.lg = img.tpi.lg)
    (h3 : 3 ≤ g'.lg) (hal : g'.base.toNat % 8 = 0) (hw : g'.base.toNat + 8 * g'.n ≤ 2 ^ 64) :
    TabsZeroOK2 img' g' :=
  { TabsZeroOK2.of_geom (g' := g) h htabs rfl rfl with lg_gen := h3, al_gen := hal, wrap_gen := hw }

end ConLecheX86.Prove.Store
