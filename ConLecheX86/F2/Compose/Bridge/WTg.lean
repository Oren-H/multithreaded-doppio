import ConLecheX86.F2.Store.StoreTables2
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Prove.View.Whole

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Bridge

variable [XHost]

/-- **`storeT2` with the geometry of `i0`** in its predicate. -/
def wTg (i0 : StoreTImg) : Tables2 where
  Img := StoreTImg
  cells := storeT2.cells
  ok st img i := storeT2.ok st img i ∧ ConLecheX86.F2.Prove.View.wTGeom i0 i
  acc := storeT2.acc
  noro := storeT2.noro

theorem wTg_keep (i0 : StoreTImg) : TablesKeep2 (wTg i0) where
  app := fun hmk hok hok' hgr hv => ⟨storeT2_keep.app hmk hok hok' hgr hv.1, hv.2⟩
  lam := fun hmk hok hok' hgr hv => ⟨storeT2_keep.lam hmk hok hok' hgr hv.1, hv.2⟩
  pi := fun hmk hok hok' hgr hv => ⟨storeT2_keep.pi hmk hok hok' hgr hv.1, hv.2⟩

end ConLecheX86.F2.Compose.Bridge
