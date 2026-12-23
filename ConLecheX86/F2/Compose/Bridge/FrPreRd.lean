import ConLecheX86.F2.Compose.Bridge.FrPreSplitJ
import ConLecheX86.F2.Prove.F1.PsLines3View
import ConLecheX86.Prove.F9.FrPreLCells

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.F9.ClCheck (zbytes zb_region)
open ConLecheX86.Prove.F9.FrPreLCells (zb_words)
open ConLecheX86.F2.Prove.F1.PsLines2 (RdTab RdMem RdLoop RdMemAcc)
open ConLecheX86.F2.Compose.Bridge.FrPreSplitJ (RdZ)

namespace ConLecheX86.F2.Compose.Bridge.FrPreRd

/-- A table's keys: the first word is arbitrary, the others are 0. -/
theorem keys_of (W : BitVec 64) (o n o' : Nat) (h : o + 8 = o') :
    zbytes (W + BitVec.ofNat 64 o) (8 + 8 * n) ⊢ memRegion (W + BitVec.ofNat 64 o) 8 ∗ ((W + BitVec.ofNat 64 o') ↦₆₄* List.replicate n 0#64) := by
  rw [ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.zb_cut W o 8 (8 * n) o' h, zb_words]
  exact sepConj_mono_left (zb_region _ _)

/-- (variables only) -/
theorem ac_tab (a1 b1 a2 a3 b3 a4 a5 b5 a6 a7 : SepProp) : ((a1 ∗ b1) ∗ a2 ∗ (a3 ∗ b3) ∗ a4 ∗ (a5 ∗ b5) ∗ a6 ∗ a7) =
    (a1 ∗ b1 ∗ a2 ∗ a3 ∗ b3 ∗ a4 ∗ a5 ∗ b5 ∗ a6 ∗ a7) := by ac_rfl

/-- **The zeros are the line reader's memory.** -/
theorem rdZ_tab (W : BitVec 64) : RdZ W ⊢ RdMem W := by
  unfold RdZ RdMem
  refine sepConj_mono ?_ (zb_region _ _)
  unfold RdTab
  refine entails_trans (sepConj_mono (keys_of W 2097152 4095 2097160 rfl) (sepConj_mono (zb_region _ _)
    (sepConj_mono (keys_of W 2162688 1023 2162696 rfl) (sepConj_mono (zb_region _ _)
      (sepConj_mono (keys_of W 2359296 1023 2359304 rfl) (sepConj_mono (zb_region _ _) (zb_region _ _))))))) ?_
  rw [ac_tab]
  exact entails_refl _

end ConLecheX86.F2.Compose.Bridge.FrPreRd
