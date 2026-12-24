import ConLecheX86.Prove.F11.CrestCanonCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Crest.Canon

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Crest

/-- **The stack area given back**: the area below the buffer, the buffer's cells and its rest, and the frame's
nine words at `f = r13` make the area `[lo, f + 72)`. -/
theorem back_frame {lo f : BitVec 64} {n B : Nat} {bw : List (BitVec 32)} (hbl : bw.length = n)
    (h4 : 4 * n ≤ B) (hB : lo.toNat + B ≤ f.toNat) (h72 : f.toNat + 72 < 2 ^ 64)
    (v1 v2 v3 v4 v5 v6 v7 v8 : BitVec 64) :
    memRegion lo ((f - BitVec.ofNat 64 B).toNat - lo.toNat) ∗
      X86WP.Heap.pointsToWords32 (f - BitVec.ofNat 64 B) bw ∗
      memRegion (f - BitVec.ofNat 64 B + BitVec.ofNat 64 (4 * n)) (B - 4 * n) ∗ memRegion f 8 ∗
      ((f + 8#64) ↦₆₄ v1) ∗ ((f + 16#64) ↦₆₄ v2) ∗ ((f + 24#64) ↦₆₄ v3) ∗ ((f + 32#64) ↦₆₄ v4) ∗
      ((f + 40#64) ↦₆₄ v5) ∗ ((f + 48#64) ↦₆₄ v6) ∗ ((f + 56#64) ↦₆₄ v7) ∗ ((f + 64#64) ↦₆₄ v8) ⊢
    memRegion lo ((f + 72#64).toNat - lo.toNat) := by
  have hr : (f + 72#64).toNat = f.toNat + 72 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [frame9 (r := f + 72#64) (by lia)]
  have e72 : f + 72#64 - 72#64 = f := BitVec.add_sub_cancel _ _
  have e8 : f + 72#64 - 8#64 = f + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16 : f + 72#64 - 16#64 = f + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e24 : f + 72#64 - 24#64 = f + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e32 : f + 72#64 - 32#64 = f + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e40 : f + 72#64 - 40#64 = f + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e48 : f + 72#64 - 48#64 = f + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e56 : f + 72#64 - 56#64 = f + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e64 : f + 72#64 - 64#64 = f + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e8, e16, e24, e32, e40, e48, e56, e64, e72, area_buf (lo := lo) (f := f) h4 hB]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Entails.sepExists_right ⟨bw, hbl⟩ ?_
  xent

variable [XHost] (T : TierI)

end ConLecheX86.Prove.F11.Crest.Canon
