import ConLecheX86.Compose.Bridge.FrPreSplit3H
import ConLecheX86.Compose.Bridge.FrPreSplit3M
import ConLecheX86.Compose.Bridge.FrPreVi
import ConLecheX86.Prove.F0.LayoutSpecM
import ConLecheX86.Prove.F0.LayoutMap

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Layout ConLecheX86.Prove.Store
open ConLecheX86.Prove.F0.Layout (at' nb hotLimit cellsAt zeroAreas words64_zero bv0 gen0)
open ConLecheX86.Prove.F0.LayoutM (lgGenM gen0M)
open ConLecheX86.Prove.F0.LayoutMap
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (zbytes Wof Lof)
open ConLecheX86.Prove.F9.ClCheck.ELM (mapOf mapOf_full ElOK ElOut Hole top B)
open ConLecheX86.Compose.Bridge.FrPreSplit (inT)
open ConLecheX86.Compose.Bridge.FrPreSplit3H (sw32_zero T12 taken4Z pow_gen)
open ConLecheX86.Compose.Bridge.FrPreSplitM (tag filter_tag Cells3 take hPre declPre FixOwn)
open ConLecheX86.Compose.Bridge.FrPreSplit3M (rest3W rest3Z rest3A fr_pre_split8 biPre orderPre)
open ConLecheX86.Prove.F9.FrPreLCellsM (ownCells)
open ConLecheX86.Compose.Bridge.FrPreIdsM (idWords idBytes)
open ConLecheX86.Prove.F9.FrPreWords (Words)
open ConLecheX86.Prove.F10.BiInit (wholeT)

namespace ConLecheX86.Compose.Bridge.FrPreSplit4M

/-- The words the table view takes, in the order of `allW`, over the map. -/
def taken4W (a : CallArgs) : List (Nat × BitVec 64) :=
  [(S_TGEN_BASE, at' (Wof a) (mapOf a).tgen),
   (S_TGEN_MASK, nb ((2 ^ lgGenM (mapOf a) a.b.size - 1) * 2 ^ EL_LG_GEN)),
   (S_TGEN_SHIFT, nb (EL_SH_GEN - lgGenM (mapOf a) a.b.size)),
   (S_TGEN_LIMIT, nb (hotLimit (lgGenM (mapOf a) a.b.size))),
   (S_BVAR_BASE, at' (Wof a) W_BVAR)]

/-- The areas it takes, in the order of `allAreas`, over the map. -/
def taken4A (M : LMap) (inl : Nat) : List (Nat × Nat × Nat) :=
  [(W_BVAR, W_BVAR, 4 * 65536), (W_TGEN, M.tgen, 8 * 2 ^ lgGenM M inl)]

/-! ## The table view's premise over the map -/

variable [XHost]

/-- The table view's premise over the map: the empty bvar table and the empty T_GEN at the map's place and log. -/
def viPre (M : LMap) (W : BitVec 64) (inl : Nat) : SepProp := BvarCells W (bv0 W) ∗ GenCells W (gen0M M W inl)

/-- **`viPre` is the view's cells** at the checker's tables and the image `⟨bv0 W, gen0M M W inl⟩` (at `full` it is
`FrPreVi.viOf W inl`). -/
theorem vi_cells (M : LMap) (W : BitVec 64) (inl : Nat) :
    viPre M W inl = wholeT.V.cells W ((⟨bv0 W, gen0M M W inl⟩ : StoreTImg) : wholeT.V.Img) := by
  unfold viPre
  exact (ConLecheX86.Compose.Bridge.FrPreVi.wholeT_cells W
    ((⟨bv0 W, gen0M M W inl⟩ : StoreTImg) : wholeT.V.Img)).symm

set_option maxRecDepth 100000 in
omit [XHost] in
/-- **The fourth taken part IS the view's premise**, over the map. -/
theorem taken4_eq (a : CallArgs) :
    Cells3 (Wof a) (taken4W a) taken4Z (taken4A (mapOf a) a.b.size) = viPre (mapOf a) (Wof a) a.b.size := by
  simp only [Cells3, taken4W, taken4Z, taken4A, cellsAt, zeroAreas, List.map_cons, List.map_nil, sepConj_emp,
    viPre, BvarCells, GenCells, bv0, gen0M, GenImg.n, sw32_zero, words64_zero, pow_gen]
  simp only [at', nb, S_TGEN_BASE, S_TGEN_MASK, S_TGEN_SHIFT, S_TGEN_COUNT, S_TGEN_LIMIT, S_BVAR_BASE,
    EL_SH_GEN, BitVec.ofNat_eq_ofNat]
  ac_rfl

end ConLecheX86.Compose.Bridge.FrPreSplit4M

/-! ## The axioms of what this file adds -/
