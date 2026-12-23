import ConLecheX86.F2.Prove.F11.G4.FireBase151
import X86WP.Rules.AddrArith
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Roots.ViewE2
import ConLecheX86.F2.Store.WordsAt2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G4.AuxFire151
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4

/-! ## Helpers of this region -/

section EntryLemmas

variable [XHost]

set_option linter.unusedSectionVars false

/-- Two assertions that entail each other are equal (`SepProp` is a predicate on heaps). -/
theorem sep_eq_of_entails {P Q : SepProp} (h1 : P ⊢ Q) (h2 : Q ⊢ P) : P = Q := by
  apply SepProp.ext
  funext h
  exact propext ⟨fun hp => h1 h hp, fun hq => h2 h hq⟩

/-- **A record of the read-only chunks as an equation**: the chunks hold a copy of it beside themselves. -/
theorem ro_dup {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) :
    ROCells R = (ROCells R ∗ (a ↦₆₄ᵣ* rec)) :=
  sep_eq_of_entails (ro_take h) (ro_give h)

theorem lor_mul_two_pow {a : Nat} (b : Nat) {k : Nat} (ha : a < 2 ^ k) :
    a ||| b * 2 ^ k = a + b * 2 ^ k := by
  rw [Nat.mul_comm, Nat.add_comm, Nat.two_pow_add_eq_or_of_lt ha, Nat.or_comm]

/-- **A local copy** of `mul_two_pow_lor`. -/
theorem mul_two_pow_lor {a : Nat} (b : Nat) {k : Nat} (ha : a < 2 ^ k) :
    b * 2 ^ k ||| a = a + b * 2 ^ k :=
  (Nat.or_comm _ _).trans (lor_mul_two_pow b ha)

/-- `andq $-2`: the value rounded down to an even number. -/
theorem and_m2_toNat (v : BitVec 64) :
    (v &&& 18446744073709551614#64).toNat = v.toNat / 2 * 2 := by
  have hv := v.isLt
  rw [BitVec.toNat_and, show (18446744073709551614#64 : BitVec 64).toNat = (2 ^ 63 - 1) <<< 1 from rfl,
    ConLecheX86.Prove.Store.and_mask]
  omega

theorem size_calc (L P : Nat) (hL : L < 2 ^ 32) (hP : P < 2 ^ 32) :
    ((BitVec.ofNat 64 L + 1#64 &&& 18446744073709551614#64) +
        (BitVec.ofNat 64 P + 2#64 &&& 18446744073709551614#64)) * 4#64 + 8#64
      = BitVec.ofNat 64 (8 + 4 * (2 * ((L + 1) / 2) + 2 * ((P + 2) / 2))) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, and_m2_toNat, BitVec.toNat_ofNat]
  omega

theorem round8_nbOf (L P : Nat) :
    round8 (8 + 4 * (2 * ((L + 1) / 2) + 2 * ((P + 2) / 2)))
      = 8 + 4 * (2 * ((L + 1) / 2) + 2 * ((P + 2) / 2)) := by
  show (8 + 4 * (2 * ((L + 1) / 2) + 2 * ((P + 2) / 2)) + 7) / 8 * 8 = _
  omega

theorem nb_lt (L P : Nat) (hL : L < 2 ^ 32) (hP : P < 2 ^ 32) :
    8 + 4 * (2 * ((L + 1) / 2) + 2 * ((P + 2) / 2)) < 2 ^ 64 := by omega

/-- The record holds at least its first word. -/
theorem nb_ge8 (L P : Nat) : 8 ≤ 8 + 4 * (2 * ((L + 1) / 2) + 2 * ((P + 2) / 2)) := by omega

/-- The `.lev` cut's measure is below the entry's. -/
theorem meas_lev (n : Nat) (h : n < 2 ^ 32) : 2 ^ 65 + n < 2 ^ 66 := by omega

/-- `leaq 16(%r15,%rdx,4)`: the level list's first handle, unit `l + 4` of the arena's units. -/
theorem base_lvl (B : BitVec 64) (l : Nat) :
    B + BitVec.ofNat 64 l * 4#64 + 16#64 = B + BitVec.ofNat 64 (4 * l + 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem pts64_halves (a v : BitVec 64) :
    (a ↦₆₄ v) = ((a ↦₃₂ v.extractLsb' 0 32) ∗ ((a + 4#64) ↦₃₂ v.extractLsb' 32 32)) := by
  rw [pointsTo64_eq, pointsTo32_eq, pointsTo32_eq]
  have e := pointsToBytes_append a
    [(v.extractLsb' 0 32).extractLsb' 0 8, (v.extractLsb' 0 32).extractLsb' 8 8,
      (v.extractLsb' 0 32).extractLsb' 16 8, (v.extractLsb' 0 32).extractLsb' 24 8]
    [(v.extractLsb' 32 32).extractLsb' 0 8, (v.extractLsb' 32 32).extractLsb' 8 8,
      (v.extractLsb' 32 32).extractLsb' 16 8, (v.extractLsb' 32 32).extractLsb' 24 8]
  simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append] at e
  rw [show a + BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1) = a + 4#64 by rfl] at e
  rw [← e]
  congr 1
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega

theorem halves_hd (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.ofNat 64 n <<< 32 ||| 1#64).extractLsb' 0 32 = 1#32 ∧
      (BitVec.ofNat 64 n <<< 32 ||| 1#64).extractLsb' 32 32 = BitVec.ofNat 32 n := by
  have hv : (BitVec.ofNat 64 n <<< 32 ||| 1#64).toNat = 1 + n * 2 ^ 32 := by
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      mul_two_pow_lor _ (show 1 < 2 ^ 32 by decide)]
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    rw [BitVec.extractLsb'_toNat, hv, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] <;> omega

end EntryLemmas

variable (T : TierI) [XHost]

end ConLecheX86.F2.Prove.F11.G4.AuxFire151
