import ConLecheX86.Prove.Store.GenView

open Kraken.X64

namespace ConLecheX86.Prove.Store

structure TabsZeroOK (img : StoreImg) (g : GenImg) : Prop where
  lg_app : 4 ≤ img.tapp.lg
  lg_lam : 4 ≤ img.tlam.lg
  lg_pi : 4 ≤ img.tpi.lg
  lg_gen : 3 ≤ g.lg
  al_app : img.tapp.base.toNat % 8 = 0
  al_lam : img.tlam.base.toNat % 8 = 0
  al_pi : img.tpi.base.toNat % 8 = 0
  al_gen : g.base.toNat % 8 = 0
  wrap_app : img.tapp.base.toNat + 4 * img.tapp.n ≤ 2 ^ 64
  wrap_lam : img.tlam.base.toNat + 4 * img.tlam.n ≤ 2 ^ 64
  wrap_pi : img.tpi.base.toNat + 4 * img.tpi.n ≤ 2 ^ 64
  wrap_gen : g.base.toNat + 8 * g.n ≤ 2 ^ 64

/-- `TabsZeroOK` reads only the three hot tables of the store image: an image with the same three tables has it. -/
theorem TabsZeroOK.of_tabs {img img' : StoreImg} {g : GenImg} (h : TabsZeroOK img g) (ha : img'.tapp = img.tapp)
    (hl : img'.tlam = img.tlam) (hp : img'.tpi = img.tpi) : TabsZeroOK img' g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨ha ▸ h1, hl ▸ h2, hp ▸ h3, h4, ha ▸ h5, hl ▸ h6, hp ▸ h7, h8, ha ▸ h9, hl ▸ h10, hp ▸ h11, h12⟩

/-- **`TabsZeroOK` is kept when the four tables keep their base and log** (the `tabs` of `Grow` / `BiInit.Geom`, and
T_GEN's base and log): the slot lists and counts may change; `n` is `2 ^ lg`. -/
theorem TabsZeroOK.of_geom {img img' : StoreImg} {g g' : GenImg} (h : TabsZeroOK img g)
    (htabs : img'.tapp.base = img.tapp.base ∧ img'.tapp.lg = img.tapp.lg ∧ img'.tlam.base = img.tlam.base ∧
      img'.tlam.lg = img.tlam.lg ∧ img'.tpi.base = img.tpi.base ∧ img'.tpi.lg = img.tpi.lg)
    (hgb : g'.base = g.base) (hgl : g'.lg = g.lg) : TabsZeroOK img' g' := by
  obtain ⟨a1, a2, b1, b2, c1, c2⟩ := htabs
  have nA : img'.tapp.n = img.tapp.n := by unfold HotImg.n; rw [a2]
  have nL : img'.tlam.n = img.tlam.n := by unfold HotImg.n; rw [b2]
  have nP : img'.tpi.n = img.tpi.n := by unfold HotImg.n; rw [c2]
  have nG : g'.n = g.n := by unfold GenImg.n; rw [hgl]
  exact
    { lg_app := by rw [a2]; exact h.lg_app
      lg_lam := by rw [b2]; exact h.lg_lam
      lg_pi := by rw [c2]; exact h.lg_pi
      lg_gen := by rw [hgl]; exact h.lg_gen
      al_app := by rw [a1]; exact h.al_app
      al_lam := by rw [b1]; exact h.al_lam
      al_pi := by rw [c1]; exact h.al_pi
      al_gen := by rw [hgb]; exact h.al_gen
      wrap_app := by rw [a1, nA]; exact h.wrap_app
      wrap_lam := by rw [b1, nL]; exact h.wrap_lam
      wrap_pi := by rw [c1, nP]; exact h.wrap_pi
      wrap_gen := by rw [hgb, nG]; exact h.wrap_gen }

theorem TabsZeroOK.of_geom_gen {img img' : StoreImg} {g g' : GenImg} (h : TabsZeroOK img g)
    (htabs : img'.tapp.base = img.tapp.base ∧ img'.tapp.lg = img.tapp.lg ∧ img'.tlam.base = img.tlam.base ∧
      img'.tlam.lg = img.tlam.lg ∧ img'.tpi.base = img.tpi.base ∧ img'.tpi.lg = img.tpi.lg)
    (h3 : 3 ≤ g'.lg) (hal : g'.base.toNat % 8 = 0) (hw : g'.base.toNat + 8 * g'.n ≤ 2 ^ 64) :
    TabsZeroOK img' g' :=
  { TabsZeroOK.of_geom (g' := g) h htabs rfl rfl with lg_gen := h3, al_gen := hal, wrap_gen := hw }

end ConLecheX86.Prove.Store
