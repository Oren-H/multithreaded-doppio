import ConLecheX86.F2.Compose.Bridge.B11Gen
import ConLecheX86.F2.Compose.Bridge.LimbT
import ConLecheX86.F2.Compose.Bridge.FrontTM
import ConLecheX86.F2.Prove.F10.TabsGeo

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Bridge.GeoLift

open ConLecheX86.F2.Compose.Bridge.B11 (GenPart genPartT)
variable [XHost]

/-- **A T_GEN part of `V` with `P` added to the predicate**, when every T_GEN replacement that keeps T_GEN's base
and log size keeps `P`. Cells, access, image and replacement are `G`'s. -/
def genPartOk {V : Tables2} (G : GenPart V) (P : V.Img → Prop)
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

def genPart_geo (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M).V.Img) :
    GenPart (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
      (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP M i0)).V :=
  genPartOk (V := ConLecheX86.F2.Compose.Bridge.limbT storeT2 (ConLecheX86.Prove.View.WholeM.limbW M.toLMap)
      (ConLecheX86.F2.Compose.Bridge.FrontTM.frontNL M))
    (ConLecheX86.F2.Compose.Bridge.genPartL genPartT (ConLecheX86.Prove.View.WholeM.limbW M.toLMap)
      (ConLecheX86.F2.Compose.Bridge.FrontTM.frontNL M))
    (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP M i0)
    (fun _ _ hgb hgl h => by
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨h1, hgb.trans h2, hgl.trans h3⟩)

end ConLecheX86.F2.Compose.Bridge.GeoLift
