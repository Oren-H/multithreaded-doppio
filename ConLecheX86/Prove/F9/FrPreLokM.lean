import ConLecheX86.Prove.F9.FrPreLCellsM
import ConLecheX86.Prove.F1.PgViewC

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.Model.Layout
open ConLecheX86.Prove.F1.PgView (LImg LCells LCellsC LCellsC_def LOKc LAccC)
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.Prove.F0.Layout (at' cellsAt)
open ConLecheX86.Prove.F0.LayoutMap
open ConLecheX86.Prove.F9.FrPreLCells (toNat_at)
open ConLecheX86.Prove.F9.FrPreLCellsM (wiOf ownCells own_lcells lacc_wiOf c_xstk c_ord c_ind c_ind0 pbuf8 ord8
  wiOf_xB wiOf_xlim wiOf_ob wiOf_ow_length wiOf_IAb areaOf)

namespace ConLecheX86.Prove.F9.FrPreLokM

/-! ## The map's STRBUF size -/

/-! ## The cells -/

/-- The word `S_STRBUF_BYTES` with the map's STRBUF size (written by `entry_layout`). -/
def strWords (M : LMap) : List (Nat × BitVec 64) := [(S_STRBUF_BYTES, BitVec.ofNat 64 M.cStrbuf)]

/-- **The bytes taken** over the map: `FrPreLCellsM`'s, and the word `S_STRBUF_BYTES`. -/
def ownCellsC (M : LMap) (W : BitVec 64) : SepProp := ownCells M W ∗ cellsAt W (strWords M)

variable [XHost]

omit [XHost] in
/-- **The reader's cells from their own bytes** over the map, with STRBUF's size word. -/
theorem own_lcellsC {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) (d : DeclImg)
    (hW : W.toNat + M.endB ≤ 2 ^ 64) : ownCellsC M W ⊢ LCellsC M.cStrbuf W (wiOf M W d) := by
  rw [ownCellsC, LCellsC_def]
  refine sepConj_mono (own_lcells hM W d hW) ?_
  simp only [strWords, cellsAt, sepConj_emp, S_STRBUF_BYTES]
  exact entails_refl _

/-! ## The image's facts -/

end ConLecheX86.Prove.F9.FrPreLokM
