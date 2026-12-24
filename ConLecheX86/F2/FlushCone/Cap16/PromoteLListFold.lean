import ConLecheX86.F2.FlushCone.Cap16.PromoteLListArm
import ConLecheX86.F2.FlushCone.Cap16.PromoteLList
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoTable2
import ConLecheX86.F2.FlushCone.Cap16.ScratchCarry
import ConLecheX86.F2.FlushCone.Cap16.PromoteCode2
import ConLecheX86.F2.FlushCone.Cap16.PartPromoteGo2
import ConLecheX86.F2.Flush.TiledS2Flush
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC

open Kraken.X64

open X86WP X86WP.Heap SepProp

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.Cap16.LList120
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16

/-- The top 8 bytes of the stack area below `r` (a return slot or a pushed word). -/
theorem area1 (lo r : BitVec 64) (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have hl := lo.isLt
  have e8 : (r - 8#64).toNat = r.toNat - 8 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e8, show r.toNat - lo.toNat = r.toNat - 8 - lo.toNat + 8 by lia, memRegion_split lo _ 8 (by lia)]
  have a1 : lo + BitVec.ofNat 64 (r.toNat - 8 - lo.toNat) = r - 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [a1, sepConj_comm]

/-- The top `b` bytes of the stack area below `r` (a frame). -/
theorem areaN (lo r : BitVec 64) (b : Nat) (h : lo.toNat + b ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 b) b ∗ memRegion lo ((r - BitVec.ofNat 64 b).toNat - lo.toNat) := by
  have hr := r.isLt
  have eb : (r - BitVec.ofNat 64 b).toNat = r.toNat - b := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [eb]
  exact memRegion_split_below h

/-- A region split at `n` bytes. -/
theorem split_at (a : BitVec 64) (b n : Nat) (h : n ≤ b) (hb : b < 2 ^ 64) :
    memRegion a b = memRegion a n ∗ memRegion (a + BitVec.ofNat 64 n) (b - n) := by
  have := memRegion_split a n (b - n) (by lia)
  rwa [Nat.add_sub_cancel' h] at this

theorem sub8_8 (r : BitVec 64) : r - 8#64 - 8#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem sub16_8 (r : BitVec 64) : r - 16#64 - 8#64 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem sub24_8 (r : BitVec 64) : r - 24#64 - 8#64 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem sub32_8 (r : BitVec 64) : r - 32#64 - 8#64 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem sub16_8'' (r : BitVec 64) : r - 16#64 - 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem toNat_subc (r : BitVec 64) (c : Nat) (hc : c ≤ r.toNat) :
    (r - BitVec.ofNat 64 c).toNat = r.toNat - c := by
  have := r.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia

/-- The four saved words below the body's stack pointer `T - 8`. -/
theorem fold_T (lo T : BitVec 64) (h : lo.toNat + 48 ≤ T.toNat) :
    memRegion lo ((T - 8#64).toNat - lo.toNat) =
      memRegion (T - 16#64) 8 ∗ (memRegion (T - 24#64) 8 ∗ (memRegion (T - 32#64) 8 ∗
        (memRegion (T - 40#64) 8 ∗ memRegion lo ((T - 40#64).toNat - lo.toNat)))) := by
  have e8 := toNat_subc T 8 (by lia)
  have e16 := toNat_subc T 16 (by lia)
  have e24 := toNat_subc T 24 (by lia)
  have e32 := toNat_subc T 32 (by lia)
  rw [area1 lo (T - 8#64) (by rw [e8]; lia), sub8_8, area1 lo (T - 16#64) (by rw [e16]; lia), sub16_8,
    area1 lo (T - 24#64) (by rw [e24]; lia), sub24_8, area1 lo (T - 32#64) (by rw [e32]; lia), sub32_8]

/-- The buffer (its head of `4 i` bytes and its tail), the two pushed words and the return slot below `R`. -/
theorem fold_B (lo R : BitVec 64) (b i : Nat) (hb : 4 * i ≤ b) (hb62 : b < 2 ^ 62)
    (h : lo.toNat + 24 + b ≤ R.toNat) :
    memRegion lo (R.toNat - lo.toNat) =
      (memRegion (R - BitVec.ofNat 64 b) (4 * i) ∗
          memRegion (R - BitVec.ofNat 64 b + BitVec.ofNat 64 (4 * i)) (b - 4 * i)) ∗
        (memRegion (R - BitVec.ofNat 64 b - 8#64) 8 ∗
          (memRegion (R - BitVec.ofNat 64 b - 16#64) 8 ∗
            (memRegion (R - BitVec.ofNat 64 b - 24#64) 8 ∗
              memRegion lo ((R - BitVec.ofNat 64 b - 24#64).toNat - lo.toNat)))) := by
  have eB := toNat_subc R b (by lia)
  have eB8 : (R - BitVec.ofNat 64 b - 8#64).toNat = R.toNat - b - 8 := by
    rw [toNat_subc _ 8 (by rw [eB]; lia), eB]
  have eB16 : (R - BitVec.ofNat 64 b - 16#64).toNat = R.toNat - b - 16 := by
    rw [toNat_subc _ 16 (by rw [eB]; lia), eB]
  rw [areaN lo R b (by lia), area1 lo (R - BitVec.ofNat 64 b) (by rw [eB]; lia),
    area1 lo (R - BitVec.ofNat 64 b - 8#64) (by rw [eB8]; lia), sub8_8,
    area1 lo (R - BitVec.ofNat 64 b - 16#64) (by rw [eB16]; lia), sub16_8,
    split_at (R - BitVec.ofNat 64 b) b (4 * i) hb (by lia)]

/-- **The stack area at `out`, cut along the level-list arm's frame**: the four saved words, the buffer, the
two pushed words, the call's return slot and the area below. -/
theorem out_fold (lo T : BitVec 64) (b i : Nat) (hb : 4 * i ≤ b) (hb62 : b < 2 ^ 62)
    (h : lo.toNat + 64 + b ≤ T.toNat) :
    memRegion lo ((T - 8#64).toNat - lo.toNat) =
      memRegion (T - 16#64) 8 ∗ (memRegion (T - 24#64) 8 ∗ (memRegion (T - 32#64) 8 ∗
        (memRegion (T - 40#64) 8 ∗
          ((memRegion (T - 40#64 - BitVec.ofNat 64 b) (4 * i) ∗
              memRegion (T - 40#64 - BitVec.ofNat 64 b + BitVec.ofNat 64 (4 * i)) (b - 4 * i)) ∗
            (memRegion (T - 40#64 - BitVec.ofNat 64 b - 8#64) 8 ∗
              (memRegion (T - 40#64 - BitVec.ofNat 64 b - 16#64) 8 ∗
                (memRegion (T - 40#64 - BitVec.ofNat 64 b - 24#64) 8 ∗
                  memRegion lo ((T - 40#64 - BitVec.ofNat 64 b - 24#64).toNat - lo.toNat)))))))) := by
  rw [fold_T lo T (by lia), fold_B lo (T - 40#64) b i hb hb62 (by rw [toNat_subc T 40 (by lia)]; lia)]

end ConLecheX86.F2.Prove.Cap16.LList120
