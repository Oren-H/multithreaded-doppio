import ConLecheX86.Prove.View.InitWhole
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.Prove.F0.LayoutSpecM
import ConLecheX86.Prove.F0.LayoutCapM
import ConLecheX86.Prove.F9.ClPartsELM
import ConLecheX86.Prove.F0.LayoutFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept
open ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout

namespace ConLecheX86.Prove.View

def keptEntry (W : BitVec 64) (lgx lgp lgs : Nat) (bt bf : BitVec 64)
    (lsp : List (BitVec 64)) (l : LImg) (li : ConLecheX86.Prove.F5.Read.LbvImg) : KeptW where
  x :=
    { mbase := at' W W_XMAP
      lg := lgx
      count := 0
      limit := 2 ^ lgx / 2
      slots := List.replicate (2 ^ lgx) 0
      rbase := at' W W_XREC
      top := 1
      recs := List.replicate (4 * cXrec) 0
      rlim := cXrec }
  p := { base := at' W W_PAIR, lg := lgp, ws := List.replicate (4 * 2 ^ lgp) 0 }
  rule := { base := at' W W_RULET, lg := lgs, ws := List.replicate (2 * 2 ^ lgs) 0 }
  leqv := { base := at' W W_LEQV, lg := lgs, ws := List.replicate (2 * 2 ^ lgs) 0 }
  wb := at' W W_WALK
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

@[simp] theorem keptEntry_x_n (W : BitVec 64) (lgx lgp lgs : Nat) (bt bf : BitVec 64)
    (lsp : List (BitVec 64)) (l : LImg) (li : ConLecheX86.Prove.F5.Read.LbvImg) :
    (keptEntry W lgx lgp lgs bt bf lsp l li).x.n = 2 ^ lgx := rfl

@[simp] theorem keptEntry_p_n (W : BitVec 64) (lgx lgp lgs : Nat) (bt bf : BitVec 64)
    (lsp : List (BitVec 64)) (l : LImg) (li : ConLecheX86.Prove.F5.Read.LbvImg) :
    (keptEntry W lgx lgp lgs bt bf lsp l li).p.n = 2 ^ lgp := rfl

/-! ## The access facts -/

variable [XHost]

/-! ## From the pieces to `keptCellsW` -/

/-- The bytes of an area above the `m` words a table uses. -/
def areaTail (W : BitVec 64) (o n m : Nat) : SepProp :=
  pointsToBytes (at' W (o + 8 * m)) (List.replicate (n - 8 * m) 0)

omit [XHost] in
/-- An area's zero bytes are a table's zero words and the tail above them. -/
theorem area_split (W : BitVec 64) (o n m : Nat) (h : 8 * m ≤ n) :
    pointsToBytes (at' W o) (List.replicate n 0)
      = (at' W o ↦₆₄* List.replicate m (0 : BitVec 64)) ∗ areaTail W o n m := by
  rw [words64_zero, areaTail, ← at'_add, ← zbytes_add, show 8 * m + (n - 8 * m) = n from by omega]

omit [XHost] in
/-- A zero 64-bit word is two zero 32-bit words (`S_IR_ONE` / `S_IR_ONE_END`). -/
theorem zero64_split32 (a : BitVec 64) :
    (a ↦₆₄ (0#64 : BitVec 64)) = (a ↦₃₂ (0#32 : BitVec 32)) ∗ ((a + 4#64) ↦₃₂ (0#32 : BitVec 32)) := by
  have h8 : unpack64 (0#64 : BitVec 64) = List.replicate 4 (0 : BitVec 8) ++ List.replicate 4 0 := by decide
  have h4 : unpack32 (0#32 : BitVec 32) = List.replicate 4 (0 : BitVec 8) := by decide
  rw [pointsTo64_eq_pointsToBytes, pointsTo32_eq_pointsToBytes, pointsTo32_eq_pointsToBytes, h8, h4,
    pointsToBytes_append, List.length_replicate]

end ConLecheX86.Prove.View
