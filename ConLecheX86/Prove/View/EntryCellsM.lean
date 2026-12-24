import ConLecheX86.Prove.View.EntryCells
import ConLecheX86.Prove.View.WholeM
import ConLecheX86.Prove.F0.LayoutMapInit
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.Prove.F0.LayoutSpecM
import ConLecheX86.Prove.F0.LayoutFactsM
import ConLecheX86.M1.Layout

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept
open ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout
open ConLecheX86.Prove.F0.LayoutMap
open ConLecheX86.Prove.F0.LayoutM
open ConLecheX86.Prove.View (areaTail limbW)

namespace ConLecheX86.Prove.View.EntryCellsM

variable [XHost]

def keptEntry (M : LMap) (W : BitVec 64) (lgx lgp lgs : Nat) (bt bf : BitVec 64)
    (lsp : List (BitVec 64)) (l : LImg) (li : ConLecheX86.Prove.F5.Read.LbvImg) : KeptW where
  x :=
    { mbase := at' W M.xmap
      lg := lgx
      count := 0
      limit := 2 ^ lgx / 2
      slots := List.replicate (2 ^ lgx) 0
      rbase := at' W M.xrec
      top := 1
      recs := List.replicate (4 * M.cXrec) 0
      rlim := M.cXrec }
  p := { base := at' W M.pair, lg := lgp, ws := List.replicate (4 * 2 ^ lgp) 0 }
  rule := { base := at' W M.rulet, lg := lgs, ws := List.replicate (2 * 2 ^ lgs) 0 }
  leqv := { base := at' W M.leqv, lg := lgs, ws := List.replicate (2 * 2 ^ lgs) 0 }
  wb := at' W M.walk
  gen := 0
  walk := List.replicate Walk.aWords 0
  lr := 0
  irTop := 0
  irK := 0
  irOne := 0
  ilTop := 0
  ilK := 0
  lsp := lsp
  bt := bt
  bf := bf
  l := l
  lbvB := li.base
  lbv := li.ws
  h := ⟨0#64, List.replicate (2 * 2 ^ ConLecheX86.F2.Prove.Kept.PairHome.hLg) 0#64, 1, ConLecheX86.F2.Prove.Kept.PairHome.hBound⟩

omit [XHost] in
@[simp] theorem keptEntry_x_n (M : LMap) (W : BitVec 64) (lgx lgp lgs : Nat) (bt bf : BitVec 64)
    (lsp : List (BitVec 64)) (l : LImg) (li : ConLecheX86.Prove.F5.Read.LbvImg) :
    (keptEntry M W lgx lgp lgs bt bf lsp l li).x.n = 2 ^ lgx := rfl

omit [XHost] in
@[simp] theorem keptEntry_p_n (M : LMap) (W : BitVec 64) (lgx lgp lgs : Nat) (bt bf : BitVec 64)
    (lsp : List (BitVec 64)) (l : LImg) (li : ConLecheX86.Prove.F5.Read.LbvImg) :
    (keptEntry M W lgx lgp lgs bt bf lsp l li).p.n = 2 ^ lgp := rfl

/-! ## The access facts over the map -/

/-! ## The limb space over the map -/

/-! ## From the pieces to `keptCellsW M` -/

end ConLecheX86.Prove.View.EntryCellsM
