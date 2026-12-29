import X86Arm.Bytes.Process
import Kraken.AArch64.Monotonicity

/-!
# An instruction with its labels, and the same instruction with numbers

The program of the theorem names addresses by labels; what the decoder reads has numbers. `resolve lab a x` is the
instruction `x` at the address `a` with the numbers that the labels' places `lab` give, and `resolve_meaning` says that it
means the same. Nothing here is trusted.
-/

namespace X86Arm.Bytes

open Kraken (Labels Label)
open Kraken.AArch64 (ConstExpr)

/-- Where the labels are: the address, and the number of the directive. -/
abbrev Places := String → Option (Nat × Nat)

/-- The instruction `x` at the address `a` with numbers in the place of labels. -/
def resolve (lab : Places) (a : Nat) (x : AInstr) : Option AInstr :=
  match x with
  | ⟨_, .B (.label l)⟩ => (lab l).map fun b => ⟨.W64, .B (num ((b.1 : Int) - a))⟩
  | ⟨_, .BL (.label l)⟩ => (lab l).map fun b => ⟨.W64, .BL (num ((b.1 : Int) - a))⟩
  | ⟨_, .B_cond c (.label l)⟩ => (lab l).map fun b => ⟨.W64, .B_cond c (num ((b.1 : Int) - a))⟩
  | ⟨_, .ADRP d (.label l)⟩ =>
    (lab l).map fun b => ⟨.W64, .ADRP d (num (((b.1 / 4096 * 4096 : Nat) : Int) - (a / 4096 * 4096 : Nat)))⟩
  | ⟨w, .ADD_e d n (.imm ⟨.lo12 (.label l), .S0⟩)⟩ =>
    (lab l).map fun b => ⟨w, .ADD_e d n (.imm ⟨num (b.1 % 4096 : Nat), .S0⟩)⟩
  | x => if x.usedLabels.isEmpty then some x else none

theorem ofNat_add_ofInt (a b : Nat) : Int64.ofNat a + Int64.ofInt ((b : Int) - a) = Int64.ofNat b := by
  apply Int64.toBitVec_inj.mp
  rw [Int64.toBitVec_add, Int64.toBitVec_ofNat', Int64.toBitVec_ofNat', Int64.toBitVec_ofInt,
    ← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
  congr 1
  omega

theorem ofInt_toInt (v : Int64) : BitVec.ofInt 64 v.toInt = v.toBitVec := by
  rw [← Int64.toInt_toBitVec, BitVec.ofInt_toInt]

theorem page (n : Nat) : BitVec.ofNat 64 n &&& ~~~0xFFF#64 = BitVec.ofNat 64 (n / 4096 * 4096) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e : n / 4096 * 4096 = (n >>> 12) <<< 12 := by rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have e2 : (0xFFF#64).getLsbD i = decide (i < 12) := by
    rw [show (0xFFF#64) = BitVec.ofNat 64 (2 ^ 12 - 1) from rfl, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    simp [hi]
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, e2, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, e, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  by_cases h : 12 ≤ i
  · simp [hi, h, show ¬ i < 12 by omega]
  · simp [hi, h, show i < 12 by omega]

theorem low12 (n : Nat) : BitVec.ofNat 64 n &&& 0xFFF#64 = BitVec.ofNat 64 (n % 4096) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xFFF#64).toNat = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

theorem page_dist (a b : Nat) :
    BitVec.ofInt 64 ((Int64.ofNat a).toInt + (Int64.ofInt (((b / 4096 * 4096 : Nat) : Int) - (a / 4096 * 4096 : Nat))).toInt) &&&
      ~~~0xFFF#64 = BitVec.ofNat 64 (b / 4096 * 4096) := by
  have e : (a : Int) + (((b / 4096 * 4096 : Nat) : Int) - (a / 4096 * 4096 : Nat)) =
      ((b / 4096 * 4096 + a % 4096 : Nat) : Int) := by omega
  have e2 : (b / 4096 * 4096 + a % 4096) / 4096 * 4096 = b / 4096 * 4096 := by omega
  rw [BitVec.ofInt_add, ofInt_toInt, ofInt_toInt, Int64.toBitVec_ofNat', Int64.toBitVec_ofInt, ← BitVec.ofInt_natCast,
    ← BitVec.ofInt_add, e, BitVec.ofInt_natCast, page, e2]

variable {lab : Places} {L : Labels}

/-- **`resolve` keeps the meaning**, when every label that `lab` knows has its address there. -/
theorem resolve_meaning (hL : ∀ l b, lab l = some b → @Labels.label! L l = Int64.ofNat b.1) {a : Nat} {x y : AInstr}
    (h : resolve lab a x = some y) (s : AData) (ret : Int64 → AData → Kraken.AArch64.Effects) :
    @Kraken.AArch64.Instr.interp noLabels y s ⟨Int64.ofNat a, Int64.ofNat a + 4⟩ (ret (Int64.ofNat a + 4)) ret =
      @Kraken.AArch64.Instr.interp L x s ⟨Int64.ofNat a, Int64.ofNat a + 4⟩ (ret (Int64.ofNat a + 4)) ret := by
  unfold resolve at h
  split at h
  case h_6 =>
    split at h
    · rename_i he
      cases h
      refine Kraken.AArch64.Directives.interp_mono (L₁ := noLabels) (L₂ := L) (fun _ _ h => by cases h)
        [⟨.instr _, 4⟩] ?_ s (Int64.ofNat a) ret
      intro c hc l hl
      rw [List.mem_singleton.mp hc] at hl
      have hl : l ∈ Kraken.AArch64.Instr.usedLabels _ := hl
      rw [List.isEmpty_iff.mp he] at hl
      cases hl
    · cases h
  all_goals
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    have hl := hL _ _ hb
    unfold Kraken.AArch64.Instr.interp
    dsimp only [Kraken.AArch64.Operation.interp, num, ConstExpr.evalBranchTarget, ConstExpr.interp!,
      Kraken.AArch64.ExtOrImmReg.interp]
  · rw [ofNat_add_ofInt, hl]
  · rw [ofNat_add_ofInt, hl]
  · rw [ofNat_add_ofInt, hl]
  · rw [hl, ofInt_toInt, Int64.toBitVec_ofNat', page, page_dist]
  · rw [hl, ofInt_toInt, Int64.toBitVec_ofNat', low12]
    have e : Int64.ofInt ((b.1 % 4096 : Nat) : Int) = Int64.ofNat (BitVec.ofNat 64 (b.1 % 4096)).toNat := by
      have : b.1 % 4096 < 2 ^ 64 := by omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
      rfl
    rw [e]

end X86Arm.Bytes
