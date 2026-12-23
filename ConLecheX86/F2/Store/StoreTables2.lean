import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.Prove.Store.StoreTables

open Kraken.X64

namespace ConLecheX86.Prove.Store

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model

/-- The second form of `ConLecheX86.Prove.Store.storeT` (`ok` over the unit image: `PayloadOK2`). -/
def storeT2 [XHost] : Tables2 where
  Img := StoreTImg
  cells S i := BvarCells S i.bv ∗ GenCells S i.gen
  ok st img i := BvarOK st i.bv ∧ GenOKx st i.gen ∧ PayloadOK2 st img.us
  acc _ i := BvarAcc i.bv ∧ GenAcc i.gen
  noro S i := SepProp.NoRO.sepConj (bvarCells_noro S i.bv) (genCells_noro S i.gen)

end ConLecheX86.Prove.Store
