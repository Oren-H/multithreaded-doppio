import ConLecheX86.Prove.View.EntryCells
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.InitWhole
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutCellsM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Model2.Memo2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (at' nb cellsAt cellsAt_filter cellsAt_append cellsAt_perm getD_replicate' at'_toNat zeroAreas logOf_range hotLimit_lt)
open ConLecheX86.F2.Prove.F0.LayoutM (lgT1M lgT2M limOf limOf_eq_hotLimit)

namespace ConLecheX86.F2.Prove.View
open_if_ns ConLecheX86.Prove.View

/-- **A side table as the entry leaves it**: at `base`, log `lg`, count 0, limit `limOf lg` (`cap - cap / 4`, the
text's `S_T*M_LIMIT`), `2 ^ lg` zero slots. -/
def sideEntry (c : Nat) (base : BitVec 64) (lg : Nat) : SideImg :=
  { base := base, lg := lg, count := 0, limit := limOf lg, slots := List.replicate (2 ^ lg) 0, ord := some c }

/-- **T1M as the entry leaves it**: `sideEntry` with the zero bits at `bb`. -/
def t1Entry (base bb : BitVec 64) (lg : Nat) : SideImg :=
  { sideEntry Path.turn1 base lg with bbase := bb, bits := List.replicate bitWords 0#32 }

def keptEntry (W : BitVec 64) (lgx lgp lgs lg1 lg2 : Nat) (bt bf : BitVec 64)
    (lsp : List (BitVec 64)) (l : LImg) (li : ConLecheX86.Prove.F5.Read.LbvImg) (mi : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) : KeptW where
  x :=
    { mbase := at' W W_XMAP
      lg := lgx
      count := 0
      limit := 2 ^ lgx / 2
      slots := List.replicate (2 ^ lgx) 0
      rbase := at' W W_XREC
      top := 1
      recs := List.replicate (4 * cXrec) 0
      rlim := cXrec
      ord := some Path.turnX }
  p := { base := at' W W_PAIR, lg := lgp, ws := List.replicate (4 * 2 ^ lgp) 0 }
  rule := { base := at' W W_RULET, lg := lgs, ws := List.replicate (2 * 2 ^ lgs) 0 }
  leqv := { base := at' W W_LEQV, lg := lgs, ws := List.replicate (2 * 2 ^ lgs) 0 }
  wb := at' W W_WALK
  gen := 0
  walk := List.replicate ConLecheX86.Prove.Walk.aWords 0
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
  t1m := t1Entry (at' W W_T1M) (at' W (W_ARENA - ConLecheX86.F2.Prove.F0.LayoutMap.T1B_BYTES)) lg1
  t2m := sideEntry Path.turn2 (at' W W_T2M) lg2
  irK48 := 0
  mem := mi

@[simp] theorem keptEntry_x_n (W : BitVec 64) (lgx lgp lgs lg1 lg2 : Nat) (bt bf : BitVec 64)
    (lsp : List (BitVec 64)) (l : LImg) (li : ConLecheX86.Prove.F5.Read.LbvImg) (mi : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) :
    (keptEntry W lgx lgp lgs lg1 lg2 bt bf lsp l li mi).x.n = 2 ^ lgx := rfl

@[simp] theorem keptEntry_p_n (W : BitVec 64) (lgx lgp lgs lg1 lg2 : Nat) (bt bf : BitVec 64)
    (lsp : List (BitVec 64)) (l : LImg) (li : ConLecheX86.Prove.F5.Read.LbvImg) (mi : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) :
    (keptEntry W lgx lgp lgs lg1 lg2 bt bf lsp l li mi).p.n = 2 ^ lgp := rfl

/-! ## The access facts -/

variable [XHost]

/-! ## The cells -/

def keptZeroOffs : List Nat :=
  [S_IR_TOP, S_IR_K, S_IR_ONE, S_ILIFT_TOP, S_ILIFT_K, S_XMAP_COUNT, S_LIT_RES, S_T2M_COUNT, S_T1M_COUNT,
   S_IR_K48]

omit [XHost] in
/-- A side table's entry cells are its four written words, its zero count word and its zero slots. -/
theorem sideCells_entry {c : Nat} (S W : BitVec 64) (o0 o1 o2 o3 o4 : BitVec 64) (o lg : Nat) :
    SideCells S o0 o1 o2 o3 o4 (sideEntry c (at' W o) lg) =
      (((S + o0) ↦₆₄ at' W o) ∗ ((S + o1) ↦₆₄ BitVec.ofNat 64 ((2 ^ lg - 1) * 8)) ∗
        ((S + o2) ↦₆₄ BitVec.ofNat 64 (61 - lg)) ∗ ((S + o3) ↦₆₄ BitVec.ofNat 64 0) ∗
        ((S + o4) ↦₆₄ BitVec.ofNat 64 (limOf lg)) ∗ (at' W o ↦₆₄* List.replicate (2 ^ lg) 0)) := rfl

omit [XHost] in
/-- T1M's entry cells: the side table's, and its zero bits. -/
theorem t1Cells_entry (S W bb : BitVec 64) (o lg : Nat) :
    T1MCells S (t1Entry (at' W o) bb lg) =
      (((S + 1536#64) ↦₆₄ at' W o) ∗ ((S + 1544#64) ↦₆₄ BitVec.ofNat 64 ((2 ^ lg - 1) * 8)) ∗
        ((S + 1552#64) ↦₆₄ BitVec.ofNat 64 (61 - lg)) ∗ ((S + 1560#64) ↦₆₄ BitVec.ofNat 64 0) ∗
        ((S + 1568#64) ↦₆₄ BitVec.ofNat 64 (limOf lg)) ∗ (at' W o ↦₆₄* List.replicate (2 ^ lg) 0)) ∗
      X86WP.Heap.pointsToWords32 bb (List.replicate bitWords 0#32) := rfl

end ConLecheX86.F2.Prove.View
