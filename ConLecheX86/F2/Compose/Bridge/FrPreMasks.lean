import ConLecheX86.F2.Compose.Bridge.FrPreSplit12J
import ConLecheX86.F2.Compose.Bridge.FrPreRd
import ConLecheX86.F2.Compose.Bridge.FrPreIdsImg
import ConLecheX86.F2.Compose.Bridge.FrPreTail
import ConLecheX86.Compose.Bridge.FrPreIdsM
import ConLecheX86.F2.Prove.F1.Masks
import ConLecheX86.Prove.F1.IdMaps

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.F9.ClCheck (zbytes)
open ConLecheX86.Prove.F9.FrPreLCells (zb_words)
open ConLecheX86.Prove.F1.Apply (IdCells MaskCells MaskScr)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Hand.Prove.F0.MasksLayout (LMSK_WORDS)
open ConLecheX86.Hand.Prove.F0.XlimWord (XlOK)
open ConLecheX86.F2.Compose.Bridge.FrPreIdsM (idsImg0)
open ConLecheX86.F2.Compose.Bridge.FrPreSplitJ (MtZ)
open ConLecheX86.F2.Compose.Bridge.FrPreSplit12J (MskZ)

namespace ConLecheX86.F2.Compose.Bridge.FrPreMasks

/-- Zeros as words of 4 bytes, in the store layer's name. -/
theorem zb_store32 (a : BitVec 64) (n : Nat) : zbytes a (4 * n) = ConLecheX86.Prove.Store.pointsToWords32 a (List.replicate n 0#32) :=
  (ConLecheX86.Prove.F0.Layout.words32_zero a n).symm

/-- The names' table at the entry. -/
theorem tab_zero (a : BitVec 64) :
    zbytes a 2048 = (a ↦₆₄* ConLecheX86.F2.Prove.F1.Masks.packs ConLecheX86.F2.Prove.F1.Masks.NTab.empty.keys ConLecheX86.F2.Prove.F1.Masks.NTab.empty.bits) := by
  rw [show ConLecheX86.F2.Prove.F1.Masks.packs ConLecheX86.F2.Prove.F1.Masks.NTab.empty.keys ConLecheX86.F2.Prove.F1.Masks.NTab.empty.bits = List.replicate 256 0#64 from
    ConLecheX86.F2.Prove.F1.Masks.packs_zero 256]
  exact zb_words a 256

/-- A zero word in its two halves. -/
theorem half_zero (W : BitVec 64) : ((W + 4032#64) ↦₆₄ 0#64) = ((W + 4032#64) ↦₃₂ 0#32) ∗ ((W + 4036#64) ↦₃₂ 0#32) := by
  have e : W + 4032#64 + 4#64 = W + 4036#64 := by rw [BitVec.add_assoc]; rfl
  rw [pointsTo64_halves (W + 4032#64) 0#64, e]
  rfl

/-- Four zero bytes as a region. -/
theorem z32_region (a : BitVec 64) : (a ↦₃₂ 0#32) ⊢ memRegion a 4 := by
  have h : zbytes a 4 = (a ↦₃₂ 0#32) := by rw [X86WP.Heap.pointsTo32_eq]; rfl
  rw [← h]
  exact ConLecheX86.Prove.F9.ClCheck.zb_region a 4

/-- (variables only) -/
theorem ac_masks (a n b N T x l : SepProp) : ((a ∗ n) ∗ (b ∗ x ∗ l)) ∗ (N ∗ T) = (n ∗ T ∗ x ∗ l) ∗ ((a ∗ b) ∗ N) := by ac_rfl

/-- The levels' masks at the entry. -/
theorem lm_zero (W : BitVec 64) : zbytes (W + 57741376#64) 524288 = ConLecheX86.Prove.Store.pointsToWords32 (W + 57741376#64) (List.replicate LMSK_WORDS 0#32) :=
  zb_store32 (W + 57741376#64) 131072

/-- **The words and the small tables of the reader's masks at the entry.** -/
theorem mskZ_cells (W : BitVec 64) (xl : Nat) :
    MskZ W xl ∗ MtZ W ⊢
      (((W + 4036#64) ↦₃₂ BitVec.ofNat 32 ConLecheX86.F2.Prove.F1.Masks.NTab.empty.n) ∗
          ((W + 3133440#64) ↦₆₄* ConLecheX86.F2.Prove.F1.Masks.packs ConLecheX86.F2.Prove.F1.Masks.NTab.empty.keys ConLecheX86.F2.Prove.F1.Masks.NTab.empty.bits) ∗
          ((W + 4048#64) ↦₆₄ BitVec.ofNat 64 xl) ∗ ConLecheX86.Prove.Store.pointsToWords32 (W + 57741376#64) (List.replicate LMSK_WORDS 0#32)) ∗
        (MaskScr W ∗ zbytes (W + 3112960#64) 20480) := by
  unfold MskZ MtZ MaskScr
  rw [half_zero, tab_zero, lm_zero, ac_masks]
  exact sepConj_mono_right (sepConj_mono_left (sepConj_mono (z32_region _) (pointsTo64_memRegion _ _)))

/-- (variables only) -/
theorem ac_ids (Wd N L XM E n T x S LM : SepProp) :
    (Wd ∗ (N ∗ ((L ∗ XM) ∗ E))) ∗ ((n ∗ T ∗ x ∗ LM) ∗ S) = ((Wd ∗ (N ∗ (L ∗ E))) ∗ (XM ∗ LM ∗ n ∗ T ∗ x)) ∗ S := by ac_rfl

/-- **The id maps' words and bytes and the masks' zeros are the ids' cells at the first image**: the end of the levels' map is the expressions' masks. With them the words of
the line that is read and the masks beside the reader's tables. -/
theorem idCells_masks {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) {xl : Nat} (hx : XlOK M xl) :
    (ConLecheX86.Compose.Bridge.FrPreIdsM.idWords M.toLMap W (M.cIdmap - xl) ∗ ConLecheX86.Compose.Bridge.FrPreIdsM.idBytes M.toLMap W) ∗ (MskZ W xl ∗ MtZ W) ⊢
      IdCells W (idsImg0 M W xl) ∗ (MaskScr W ∗ zbytes (W + 3112960#64) 20480) := by
  refine entails_trans (sepConj_mono_right (mskZ_cells W xl)) (Entails.of_eq ?_)
  unfold ConLecheX86.Compose.Bridge.FrPreIdsM.idBytes
  rw [ConLecheX86.F2.Compose.Bridge.FrPreTail.tail_split hM hx W, ac_ids]
  congr 1
  unfold IdCells MaskCells ConLecheX86.Compose.Bridge.FrPreIdsM.idWords
  rw [zb_store32, zb_store32]
  simp only [sepConj_assoc]
  rfl

end ConLecheX86.F2.Compose.Bridge.FrPreMasks
