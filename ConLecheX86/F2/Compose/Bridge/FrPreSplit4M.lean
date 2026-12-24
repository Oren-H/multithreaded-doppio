import ConLecheX86.Compose.Bridge.FrPreSplit4M
import ConLecheX86.F2.Compose.Bridge.FrPreSplit3M
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Store.StoreTables2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.Store (BvarCells GenCells GenImg.n StoreTImg storeT2)
open ConLecheX86.Prove.F0.Layout (at' nb hotLimit cellsAt zeroAreas words64_zero bv0)
open ConLecheX86.Prove.F0.LayoutM (lgGenM)
open ConLecheX86.F2.Prove.F0.LayoutM (gen0M)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (mapOf)
open ConLecheX86.Compose.Bridge.FrPreSplit (inT)
open ConLecheX86.Compose.Bridge.FrPreSplit3H (sw32_zero T12 taken4Z)
open ConLecheX86.Compose.Bridge.FrPreSplitM (Cells3)
open ConLecheX86.Compose.Bridge.FrPreSplit4M (taken4A)

namespace ConLecheX86.F2.Compose.Bridge.FrPreSplit4M
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

def taken4W (a : CallArgs) : List (Nat × BitVec 64) :=
  [(S_TGEN_BASE, at' (Wof a) (mapOf a).tgen),
   (S_TGEN_MASK, nb ((2 ^ lgGenM (mapOf a).toLMap a.b.size - 1) * 2 ^ EL_LG_GEN)),
   (S_TGEN_SHIFT, nb (EL_SH_GEN - lgGenM (mapOf a).toLMap a.b.size)),
   (S_TGEN_LIMIT, nb (hotLimit (lgGenM (mapOf a).toLMap a.b.size))),
   (S_BVAR_BASE, at' (Wof a) W_BVAR), (ConLecheX86.Hand.Prove.F0.FirstHomes.S_TGEN_FSHIFT, nb (61 - ConLecheX86.Hand.Prove.F0.FirstHomes.flgGen (mapOf a) a.b.size))]

variable [XHost]

def viPre (M : LMap) (W : BitVec 64) (inl : Nat) : SepProp := BvarCells W (bv0 W) ∗ GenCells W (gen0M M W inl)

/-- **`viPre` is the table view's cells** at the image `⟨bv0 W, gen0M M W inl⟩`. -/
theorem vi_cells (M : LMap) (W : BitVec 64) (inl : Nat) :
    viPre M W inl = storeT2.cells W ((⟨bv0 W, gen0M M W inl⟩ : StoreTImg) : storeT2.Img) := by
  unfold viPre
  simp only [storeT2]

set_option maxRecDepth 100000 in
omit [XHost] in
theorem taken4_eq (a : CallArgs) :
    Cells3 (Wof a) (taken4W a) taken4Z (taken4A (mapOf a).toLMap a.b.size) = viPre (mapOf a) (Wof a) a.b.size := by
  have h8 : (2 : Nat) ^ EL_LG_GEN = 8 := by decide
  simp only [Cells3, taken4W, taken4Z, taken4A, cellsAt, zeroAreas, List.map_cons, List.map_nil, sepConj_emp,
    viPre, BvarCells, GenCells, bv0, gen0M, GenImg.n, sw32_zero, words64_zero, h8]
  simp only [at', nb, S_TGEN_BASE, S_TGEN_MASK, S_TGEN_SHIFT, S_TGEN_LIMIT, S_BVAR_BASE, ConLecheX86.Hand.Prove.F0.FirstHomes.S_TGEN_FSHIFT,
    ConLecheX86.Model.Layout.S_TGEN_COUNT, EL_SH_GEN, BitVec.ofNat_eq_ofNat]
  ac_rfl

end ConLecheX86.F2.Compose.Bridge.FrPreSplit4M
