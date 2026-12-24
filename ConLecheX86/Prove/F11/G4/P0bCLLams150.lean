import ConLecheX86.Prove.F11.G4.P0bCLFacts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.P0bCLLams150

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P0b
open ConLecheX86.Prove.F11.G4.P0bCuts

set_option linter.unusedSectionVars false

variable [XHost]

/-! ## Helpers of the `done` block -/

/-- The room's free bytes, cut at D's words and D's padding (`memRegion` split twice). -/
theorem room_split {rt rl : BitVec 64} {n c : Nat} (h1 : 4 * n ≤ c) (h2 : rt.toNat + c ≤ rl.toNat) :
    memRegion rt (rl.toNat - rt.toNat) =
      memRegion rt (4 * n) ∗ (memRegion (rt + BitVec.ofNat 64 (4 * n)) (c - 4 * n) ∗
        memRegion (rt + BitVec.ofNat 64 c) (rl.toNat - (rt + BitVec.ofNat 64 c).toNat)) := by
  have hrl := rl.isLt
  have hca : (rt + BitVec.ofNat 64 c).toNat = rt.toNat + c := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 64 by lia),
      Nat.mod_eq_of_lt (by lia)]
  have he : rt + BitVec.ofNat 64 (4 * n) + BitVec.ofNat 64 (c - 4 * n) = rt + BitVec.ofNat 64 c := by
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  rw [hca, show rl.toNat - rt.toNat = 4 * n + ((c - 4 * n) + (rl.toNat - (rt.toNat + c))) by lia,
    memRegion_split rt (4 * n) _ (by lia),
    memRegion_split (rt + BitVec.ofNat 64 (4 * n)) (c - 4 * n) _ (by lia), he]

/-- The frame of `ib_close_lams`, from the low side: 56 bytes above `r`. -/
theorem frame7s {lo r : BitVec 64} (h : lo.toNat + 56 ≤ (r + 56#64).toNat) :
    memRegion lo ((r + 56#64).toNat - lo.toNat) = memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗
      (memRegion (r + 16#64) 8 ∗ (memRegion (r + 24#64) 8 ∗ (memRegion (r + 32#64) 8 ∗
        (memRegion (r + 40#64) 8 ∗ (memRegion (r + 48#64) 8 ∗ memRegion lo (r.toNat - lo.toNat))))))) := by
  rw [frame7 h]
  have e1 : r + 56#64 - 56#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 56#64 - 48#64 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 56#64 - 40#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r + 56#64 - 32#64 = r + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r + 56#64 - 24#64 = r + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r + 56#64 - 16#64 = r + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r + 56#64 - 8#64 = r + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, e6, e7]

/-- The 8 bytes at `+16` are the body's u32 and 4 unused bytes. -/
theorem split44 (b : BitVec 64) :
    memRegion (b + 16#64) 8 = memRegion (b + 16#64) 4 ∗ memRegion (b + 20#64) 4 := by
  rw [show (8 : Nat) = 4 + 4 from rfl, memRegion_split (b + 16#64) 4 4 (by decide),
    show b + 16#64 + BitVec.ofNat 64 4 = b + 20#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

theorem words_to_region {m : Mem 64} {rt : BitVec 64} {ws : List (BitVec 32)} {F : SepProp} {n : Nat}
    (hn : ws.length = n) (hb : 4 * n ≤ 2 ^ 64)
    (h : m ⊨ (ConLecheX86.Prove.Store.pointsToWords32 rt ws) ∗ F) :
    m ⊨ memRegion rt (4 * n) ∗ F := by
  subst hn
  exact Satisfies.mono (sepConj_mono_left (words32_region rt ws hb)) h

variable (T : TierI)

end ConLecheX86.Prove.F11.G4.P0bCLLams150
