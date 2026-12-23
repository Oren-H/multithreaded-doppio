import ConLecheX86.F2.Store.StoreTables2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.WTg

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F5c.Lift.NV

variable [XHost]

/-- **`storeT2` with the predicate `P`** (image type, cells, access and read-only facts `storeT2`'s). -/
def tv (P : Store → StoreImg2 → StoreTImg → Prop) : Tables2 where
  Img := StoreTImg
  cells := storeT2.cells
  ok := P
  acc := storeT2.acc
  noro := storeT2.noro

/-- **What a lift needs of the native's view family `P`**: the pre at the entry's own T image, from `storeT2.ok`
and the declaration words; `storeT2.ok` and the geometry from the post's predicate. -/
structure Fit (P : StoreTImg → Store → StoreImg2 → StoreTImg → Prop) : Prop where
  enter : ∀ {st : Store} {img : StoreImg2} {i : StoreTImg}, storeT2.ok st img i → DeclWordOK2 st img.us →
    P i st img i
  leave : ∀ {i0 : StoreTImg} {st : Store} {img : StoreImg2} {i : StoreTImg}, P i0 st img i →
    storeT2.ok st img i ∧ ConLecheX86.F2.Prove.View.wTGeom i0 i

/-- `wTg i0`'s predicate. -/
def pg (i0 : StoreTImg) (st : Store) (img : StoreImg2) (i : StoreTImg) : Prop :=
  storeT2.ok st img i ∧ ConLecheX86.F2.Prove.View.wTGeom i0 i

/-- `dwT (wTg i0)`'s predicate. -/
def pd (i0 : StoreTImg) (st : Store) (img : StoreImg2) (i : StoreTImg) : Prop :=
  pg i0 st img i ∧ DeclWordOK2 st img.us

theorem fit_d : Fit pd := ⟨fun h hd => ⟨⟨h, rfl, rfl, rfl⟩, hd⟩, fun h => h.1⟩

end ConLecheX86.F2.Prove.F5c.Lift.NV
