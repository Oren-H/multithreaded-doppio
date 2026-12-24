import ConLecheX86.F2.Compose.Bridge.FrPreSplitJ
import ConLecheX86.F2.Prove.F1.PsLines3View
import ConLecheX86.Prove.F9.FrPreLCells

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.F9.ClCheck (zbytes zb_region)
open ConLecheX86.Prove.F9.FrPreLCells (zb_words)
open ConLecheX86.F2.Prove.F1.PsLines2 (RdKeys RdMem RdLoop RdKt KnRest knRest_zero RdMemAcc)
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

/-- Zeros as words of 4 bytes. -/
theorem zb_words32 (a : BitVec 64) (n : Nat) : zbytes a (4 * n) = X86WP.Heap.pointsToWords32 a (List.replicate n 0#32) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm, ConLecheX86.Prove.F9.ClCheck.zbytes_split, List.replicate_succ, X86WP.Heap.pointsToWords32_cons, ← ih]
    have h : zbytes a 4 = (a ↦₃₂ 0#32) := by rw [X86WP.Heap.pointsTo32_eq]; rfl
    rw [h]

/-- The zeros behind the loops' words are an empty table of the names' numbers. -/
theorem kn_of (W : BitVec 64) : zbytes (W + 2428928#64) 32768 ∗ zbytes (W + 2461696#64) 16384 ⊢ KnRest W := by
  have h1 : zbytes (W + 2428928#64) 32768 = ((W + 2428928#64) ↦₆₄* List.replicate 4096 0#64) := zb_words _ 4096
  have h2 : zbytes (W + 2461696#64) 16384 = X86WP.Heap.pointsToWords32 (W + 2461696#64) (List.replicate 4096 0#32) :=
    zb_words32 _ 4096
  rw [h1, h2]
  exact knRest_zero W

/-- **The zeros are the line reader's memory.** -/
theorem rdZ_tab (W : BitVec 64) : RdZ W ∗ zbytes (W + 3112960#64) 20480 ⊢ RdMem W := by
  unfold RdZ RdMem
  rw [sepConj_assoc, sepConj_comm _ (zbytes (W + 3112960#64) 20480)]
  refine sepConj_mono ?_ (sepConj_mono (zb_region _ _) (entails_trans (sepConj_mono (zb_region _ _) (sepConj_mono (zb_region _ _) (sepConj_mono (zb_region _ _) (kn_of W))))
    (Entails.of_eq (sepConj_comm _ _))))
  unfold RdKeys
  refine entails_trans (sepConj_mono (keys_of W 2097152 4095 2097160 rfl) (sepConj_mono (zb_region _ _)
    (sepConj_mono (keys_of W 2162688 1023 2162696 rfl) (sepConj_mono (zb_region _ _)
      (sepConj_mono (keys_of W 2359296 1023 2359304 rfl) (sepConj_mono (zb_region _ _) (zb_region _ _))))))) ?_
  rw [ac_tab]
  exact entails_refl _

end ConLecheX86.F2.Compose.Bridge.FrPreRd
