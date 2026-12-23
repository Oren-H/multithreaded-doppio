import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.Prove.Store.BinLemmas
import ConLecheX86.Prove.Store.TabsZero
import ConLecheX86.Prove.Store.GenLemmas

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.Prove.Store

namespace Bin

/-- The kind's hot table in the image, second form. -/
def tbl2 : Bin → StoreImg2 → HotImg
  | .app, i => i.tapp
  | .lam, i => i.tlam
  | .pi, i => i.tpi

/-- The image with the kind's table replaced, second form. -/
def setTbl2 : Bin → StoreImg2 → HotImg → StoreImg2
  | .app, i, t => { i with tapp := t }
  | .lam, i, t => { i with tlam := t }
  | .pi, i, t => { i with tpi := t }

end Bin

/-- **The miss path's image of a binary maker**, second form: three units at the
old top (the header unit `w`, then `x`, `y`), the top advanced by 3, one slot of the kind's table. -/
def missImgBin2 (bk : Bin) (img : StoreImg2) (x y j : Nat) (w : BitVec 32) : StoreImg2 :=
  { bk.setTbl2 img ((bk.tbl2 img).put j img.top) with
    us := ((img.us.set img.top w).set (img.top + 1) (BitVec.ofNat 32 x)).set (img.top + 2) (BitVec.ofNat 32 y)
    top := img.top + 3 }

/-- **The four tables' geometry**, second form, field for field. -/
structure TabsZeroOK2 (img : StoreImg2) (g : GenImg) : Prop where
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

/-- `TabsZeroOK2` reads only the three hot tables. -/
theorem TabsZeroOK2.of_tabs {img img' : StoreImg2} {g : GenImg} (h : TabsZeroOK2 img g) (ha : img'.tapp = img.tapp)
    (hl : img'.tlam = img.tlam) (hp : img'.tpi = img.tpi) : TabsZeroOK2 img' g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨ha ▸ h1, hl ▸ h2, hp ▸ h3, h4, ha ▸ h5, hl ▸ h6, hp ▸ h7, h8, ha ▸ h9, hl ▸ h10, hp ▸ h11, h12⟩

/-- **`TabsZeroOK2` is kept when the four tables keep their base and log**, second form: the slot lists and counts may change; `n` is `2 ^ lg`. -/
theorem TabsZeroOK2.of_geom {img img' : StoreImg2} {g g' : GenImg} (h : TabsZeroOK2 img g)
    (htabs : img'.tapp.base = img.tapp.base ∧ img'.tapp.lg = img.tapp.lg ∧ img'.tlam.base = img.tlam.base ∧
      img'.tlam.lg = img.tlam.lg ∧ img'.tpi.base = img.tpi.base ∧ img'.tpi.lg = img.tpi.lg)
    (hgb : g'.base = g.base) (hgl : g'.lg = g.lg) : TabsZeroOK2 img' g' := by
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

/-- **The units after `st_gen_fix`'s miss path**, second form: the pad at the old top
`top`, then at the placement `p = placeU top v` the header word `w`, `genW1 v`, 0 and, for a four-word node, `genW3 v`,
each a 64-bit store (low unit, then high unit), in the machine's order. -/
def fixWs2 (us : List (BitVec 32)) (top : Nat) (v : Node) (w : BitVec 64) : List (BitVec 32) :=
  let p := placeU top v
  let u0 := us.set top 0#32
  let u1 := (u0.set p (w.extractLsb' 0 32)).set (p + 1) (w.extractLsb' 32 32)
  let u2 := (u1.set (p + 2) ((genW1 v).extractLsb' 0 32)).set (p + 3) ((genW1 v).extractLsb' 32 32)
  let u3 := (u2.set (p + 4) 0#32).set (p + 5) 0#32
  if v.words = 4 then (u3.set (p + 6) ((genW3 v).extractLsb' 0 32)).set (p + 7) ((genW3 v).extractLsb' 32 32) else u3

/-- **The arena image after the miss path**, second form: the top becomes
`placeU top v + units` (`st_gen_fix.s`: `leaq 1(%r9,%r8), %r11; andq $-2, %r11; movq %r11, 72(%r14)`). -/
def fixImg2 (img : StoreImg2) (v : Node) (w : BitVec 64) : StoreImg2 :=
  { img with us := fixWs2 img.us img.top v w, top := placeU img.top v + v.units }

theorem fixWs2_length (us : List (BitVec 32)) (top : Nat) (v : Node) (w : BitVec 64) :
    (fixWs2 us top v w).length = us.length := by
  simp only [fixWs2]
  split <;> simp only [List.length_set]

theorem missImgBin2_length (bk : Bin) (img : StoreImg2) (x y j : Nat) (w : BitVec 32) :
    (missImgBin2 bk img x y j w).us.length = img.us.length := by
  cases bk <;> simp only [missImgBin2, List.length_set]

end ConLecheX86.Prove.Store
