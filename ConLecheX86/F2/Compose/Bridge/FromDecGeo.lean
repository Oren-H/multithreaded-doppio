import ConLecheX86.F2.Compose.Bridge.FromDecV
import ConLecheX86.F2.Compose.Bridge.LimbT
import ConLecheX86.F2.Compose.Bridge.FrontTM
import ConLecheX86.F2.Prove.F10.TabsGeo

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Bridge.FromDecGeo

open ConLecheX86.F2.Compose.Bridge.B11 (GenPart LimbPartT genPartT)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F10.FrMainC16.Keep (tabsWithOk geoP)

variable [XHost]

/-- **A T_GEN part of `V` with `P` added to the predicate**, when every T_GEN replacement that keeps T_GEN's base
and log size keeps `P`. Cells, access, image and replacement are `G`'s. -/
def genPartWith {V : Tables2} (G : GenPart V) (P : V.Img → Prop)
    (hP : ∀ i g, g.base = (G.gen i).base → g.lg = (G.gen i).lg → P i → P (G.upd i g)) :
    GenPart { V with ok := fun st img vi => V.ok st img vi ∧ P vi } where
  gen i := G.gen i
  fr S i := G.fr S i
  cells S i := G.cells S i
  ok h := G.ok h.1
  acc h := G.acc h
  upd i g := G.upd i g
  upd_cells S i g := G.upd_cells S i g
  made hok hso hv hint hso' hgo hpo hgr hgb hgl hpz :=
    ⟨G.made hok.1 hso hv hint hso' hgo hpo hgr hgb hgl hpz, hP _ _ hgb hgl hok.2⟩
  upd_acc hacc hgb hgl := G.upd_acc hacc hgb hgl

/-- **A limb space of `V` with `P` added to the predicate**, over `genPartWith G P hP`, when every replacement of
T_GEN and the limb words that keeps T_GEN's base, log size and the count of limb words keeps `P`. -/
def limbPartWith {V : Tables2} {G : GenPart V} (Lp : LimbPartT V G) (P : V.Img → Prop)
    (hP : ∀ i g, g.base = (G.gen i).base → g.lg = (G.gen i).lg → P i → P (G.upd i g))
    (hQ : ∀ i g (l : List (BitVec 64)), g.base = (G.gen i).base → g.lg = (G.gen i).lg →
      l.length = (Lp.lsp i).length → P i → P (Lp.upd i g l)) :
    LimbPartT { V with ok := fun st img vi => V.ok st img vi ∧ P vi } (genPartWith G P hP) where
  base := Lp.base
  lsp := Lp.lsp
  rest := Lp.rest
  cells S i := Lp.cells S i
  ok h := Lp.ok h.1
  acc h ha := Lp.acc h.1 ha
  upd := Lp.upd
  upd_cells S i g l := Lp.upd_cells S i g l
  made hok hso hv hint hso' hgo hpo hgr hgb hgl hl hpz :=
    ⟨Lp.made hok.1 hso hv hint hso' hgo hpo hgr hgb hgl hl hpz, hQ _ _ _ hgb hgl hl hok.2⟩
  upd_acc hok hacc hgb hgl hl := Lp.upd_acc hok.1 hacc hgb hgl hl

/-- **T_GEN's part of the front's tables with the places of `i0`**: `genPartL genPartT` through the limb space;
the geometry is kept because a make replaces T_GEN only and keeps its base and log size. -/
def genPartGeo (M : LMap) (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M).V.Img) : GenPart (tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M) (geoP M i0)).V :=
  genPartWith (V := ConLecheX86.F2.Compose.Bridge.limbT storeT2 (ConLecheX86.Prove.View.WholeM.limbW M.toLMap)
      (ConLecheX86.F2.Compose.Bridge.FrontTM.frontNL M))
    (ConLecheX86.F2.Compose.Bridge.genPartL genPartT (ConLecheX86.Prove.View.WholeM.limbW M.toLMap) (ConLecheX86.F2.Compose.Bridge.FrontTM.frontNL M))
    (geoP M i0) (fun _ _ hgb hgl h => by
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨h1, hgb.trans h2, hgl.trans h3⟩)

/-- **The limb space of the front's tables with the places of `i0`**: `limbPartL genPartT` (the limb words at
`limbW M S`, `frontNL M` of them), the geometry kept as in `genPartGeo`. -/
def limbPartGeo (M : LMap) {L : Nat} (hM : M.Is L) (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M).V.Img) :
    LimbPartT (tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M) (geoP M i0)).V (genPartGeo M i0) :=
  limbPartWith (V := ConLecheX86.F2.Compose.Bridge.limbT storeT2 (ConLecheX86.Prove.View.WholeM.limbW M.toLMap)
      (ConLecheX86.F2.Compose.Bridge.FrontTM.frontNL M))
    (ConLecheX86.F2.Compose.Bridge.limbPartL genPartT (ConLecheX86.Prove.View.WholeM.limbW M.toLMap) (ConLecheX86.F2.Compose.Bridge.FrontTM.frontNL M)
      (ConLecheX86.F2.Compose.Bridge.FrontTM.frontNL_lt hM))
    (geoP M i0) (fun _ _ hgb hgl h => by
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨h1, hgb.trans h2, hgl.trans h3⟩)
    (fun _ _ _ hgb hgl _ h => by
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨h1, hgb.trans h2, hgl.trans h3⟩)

theorem fromDecVC_geo (M : LMap) {L : Nat} (hM : M.Is L) (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M).V.Img) {e : Int64} {d0 : Nat}
    (h : ConLecheX86.F2.Prove.Nat.Node.fromDecC.Meets d0 e) {d : Nat} (hd : d0 ≤ d) (lr : BitVec 64)
    (ds : List UInt8) :
    (ConLecheX86.F2.Prove.F1.PaNatVal.fromDecVC (tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M) (geoP M i0)).V lr ds).Meets d e :=
  ConLecheX86.F2.Compose.Bridge.B11.fromDecVC_of_native (genPartGeo M i0) (limbPartGeo M hM i0) h hd lr ds

end ConLecheX86.F2.Compose.Bridge.FromDecGeo
