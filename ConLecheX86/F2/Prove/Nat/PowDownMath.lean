import ConLecheX86.Prove.Nat.PowLimbs
import ConLecheX86.F2.Prove.Nat.SqrSpec

open Kraken.X64

open X86WP.Heap X86WP.Mech
open X86WP (XHost)

namespace ConLecheX86.F2.Prove.Nat.PowDown

open ConLecheX86.Prove.Nat ConLecheX86.Pilot

/-! ## The marked exponent -/

theorem mark_pos (i m : Nat) : 0 < 2 ^ i + m := Nat.add_pos_left (Nat.two_pow_pos i) m

theorem mark_lt {i m : Nat} (hi : i < 64) (hm : m < 2 ^ i) : 2 ^ i + m < 2 ^ 64 := by
  have h1 : 2 ^ i + m < 2 ^ (i + 1) := by rw [Nat.pow_succ]; omega
  exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hi)

theorem mark_log2 {i m : Nat} (hm : m < 2 ^ i) : (2 ^ i + m).log2 = i := by
  have h0 := mark_pos i m
  exact (Nat.log2_eq_iff (by omega)).mpr ⟨by omega, by rw [Nat.pow_succ]; omega⟩

/-- `bsrq`: the place of the mark. -/
theorem mark_bsr {i m : Nat} (hi : i < 64) (hm : m < 2 ^ i) :
    63#64 - (BitVec.ofNat 64 (2 ^ i + m)).clz = BitVec.ofNat 64 i := by
  have h0 := mark_pos i m
  have hz : BitVec.ofNat 64 (2 ^ i + m) ≠ 0 := by
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (mark_lt hi hm)] at this
    exact Nat.ne_of_gt h0 this
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_clz, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (mark_lt hi hm),
    ite_eq_right hz, mark_log2 hm]
  omega

/-- The count of `shlq %cl`: `cl` modulo 64. -/
theorem count_mask : ∀ {i : Nat}, i < 64 → ((BitVec.ofNat 64 i).take 8).toNat &&& X86WP.shiftMask .W64 = i := by
  decide

theorem one_shl {i : Nat} : 1#64 <<< i = BitVec.ofNat 64 (2 ^ i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp

theorem mark_shr {j : Nat} (hj : j + 1 < 64) : BitVec.ofNat 64 (2 ^ (j + 1)) >>> 1 = BitVec.ofNat 64 (2 ^ j) := by
  have h1 : 2 ^ (j + 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hj
  have h2 : 2 ^ j < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2,
    Nat.shiftRight_eq_div_pow, Nat.pow_succ]
  omega

theorem mark_sub {i m : Nat} : BitVec.ofNat 64 (2 ^ i + m) - BitVec.ofNat 64 (2 ^ i) = BitVec.ofNat 64 m := by
  rw [BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]

/-- What is left without the mark, with the next mark: `m mod 2^j` under a mark at `j`. -/
theorem mark_next {j m : Nat} (hm : m < 2 ^ (j + 1)) : m ||| 2 ^ j = 2 ^ j + m % 2 ^ j := by
  have hr : m % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
  have h1 := Nat.two_pow_add_eq_or_of_lt hr 1
  rw [Nat.mul_one] at h1
  rcases Nat.lt_or_ge m (2 ^ j) with h | h
  · rw [Nat.mod_eq_of_lt h] at h1 ⊢
    rw [h1, Nat.or_comm]
  · have hd : m = 2 ^ j + m % 2 ^ j := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by rw [Nat.pow_succ] at hm; omega)]; omega
    conv => lhs; rw [hd, h1]
    rw [Nat.or_comm, ← Nat.or_assoc, Nat.or_self, h1]

/-- Bit `j` of what is left. -/
theorem mark_bit {j m : Nat} (hm : m < 2 ^ (j + 1)) : m &&& 2 ^ j = 2 ^ j * (m / 2 ^ j) := by
  have h2 : m / 2 ^ j < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ] at hm; exact hm)
  have hb : m.testBit j = decide (m / 2 ^ j = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.mod_eq_of_lt h2]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  rcases (show m / 2 ^ j = 0 ∨ m / 2 ^ j = 1 by revert h2; generalize m / 2 ^ j = q; omega) with h | h
  · rw [h, Nat.mul_zero, Nat.zero_testBit]
    by_cases hk : j = k
    · subst hk; rw [hb, h]; rfl
    · simp [hk]
  · rw [h, Nat.mul_one, Nat.testBit_two_pow]
    by_cases hk : j = k
    · subst hk; rw [hb, h]; simp
    · simp [hk]

/-- The bit that a turn takes. -/
theorem rem_div (e j : Nat) : e % 2 ^ (j + 1) / 2 ^ j = e / 2 ^ j % 2 := by
  rw [Nat.pow_succ]; exact Nat.mod_mul_right_div_self ..

theorem rem_rem (e j : Nat) : e % 2 ^ (j + 1) % 2 ^ j = e % 2 ^ j :=
  Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))

/-- The machine's `orq`: what is left with the next mark. -/
theorem word_next (e j : Nat) :
    BitVec.ofNat 64 (e % 2 ^ (j + 1)) ||| BitVec.ofNat 64 (2 ^ j) = BitVec.ofNat 64 (2 ^ j + e % 2 ^ j) := by
  rw [← BitVec.ofNat_or, mark_next (Nat.mod_lt _ (Nat.two_pow_pos _)), rem_rem]

/-- The machine's `testq`: bit `j` of `e`, in its place. -/
theorem word_bit (e j : Nat) :
    BitVec.ofNat 64 (e % 2 ^ (j + 1)) &&& BitVec.ofNat 64 (2 ^ j) = BitVec.ofNat 64 (2 ^ j * (e / 2 ^ j % 2)) := by
  rw [← BitVec.ofNat_and, mark_bit (Nat.mod_lt _ (Nat.two_pow_pos _)), rem_div]

/-- The test's answer. -/
theorem word_bit_zero {e j : Nat} (hj : j < 64) : BitVec.ofNat 64 (2 ^ j * (e / 2 ^ j % 2)) = 0#64 ↔ e / 2 ^ j % 2 = 0 := by
  have h1 : 2 ^ j < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hj
  have h0 := Nat.two_pow_pos j
  constructor
  · intro h
    have h2 := congrArg BitVec.toNat h
    rcases Nat.mod_two_eq_zero_or_one (e / 2 ^ j) with hb | hb
    · exact hb
    · rw [hb, Nat.mul_one, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at h2
      exact absurd h2 (Nat.ne_of_gt h0)
  · intro h
    rw [h, Nat.mul_zero]

theorem half (e j : Nat) : e / 2 ^ j = 2 * (e / 2 ^ (j + 1)) + e / 2 ^ j % 2 := by
  have : e / 2 ^ (j + 1) = e / 2 ^ j / 2 := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  omega

/-! ## The power -/

theorem pow_square (A e j : Nat) (h : e / 2 ^ j % 2 = 0) :
    A ^ (e / 2 ^ (j + 1)) * A ^ (e / 2 ^ (j + 1)) = A ^ (e / 2 ^ j) := by
  rw [← Nat.pow_add, half e j, h]; congr 1; omega

theorem pow_times (A e j : Nat) (h : e / 2 ^ j % 2 = 1) :
    A * (A ^ (e / 2 ^ (j + 1)) * A ^ (e / 2 ^ (j + 1))) = A ^ (e / 2 ^ j) := by
  rw [← Nat.pow_add, ← Nat.pow_succ', half e j, h]; congr 1; omega

/-- A power on the way is at most the whole. -/
theorem pow_le (A e j : Nat) (hA : 0 < A) (n : Nat) (hn : n ≤ e / 2 ^ j) : A ^ n ≤ A ^ e :=
  Nat.pow_le_pow_right hA (Nat.le_trans hn (Nat.div_le_self _ _))

theorem square_le (A e j : Nat) (hA : 0 < A) : A ^ (e / 2 ^ (j + 1)) * A ^ (e / 2 ^ (j + 1)) ≤ A ^ e := by
  rw [← Nat.pow_add]
  exact pow_le A e j hA _ (by have := half e j; omega)

/-! ## `nat_mul` with one factor owned -/

variable [XHost]

omit [XHost] in
/-- A read-only assertion lends itself. -/
theorem lends_ro {P : SepProp} (hP : ROPlain P) : Lends P P := by
  intro h hh
  obtain ⟨hro, hm⟩ := hP h hh
  refine ⟨h, Heap.empty, Heap.disjoint_empty h, (Heap.union_empty h).symm, Lend.Plain.of_mapped hm, h, hh,
    ⟨fun a c hc => ?_, hm⟩⟩
  obtain ⟨b, rfl⟩ := hro a c hc
  exact Lend.roImage_of_ro hc

/-- `nat_mul` with its first factor read-only at the caller, its second owned by the caller. -/
def natMulKeepC : Contract MulArgs :=
  lendC natMulC (fun x _ => (x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄* x.b)) (fun x _ => x.po ↦₆₄* x.o)
    (fun x _ s => ∃∗ o' : List (BitVec 64), ⌜MulResult x s.regs.rax.toBitVec o'⌝ ∗ (x.po ↦₆₄* o'))

theorem natMulKeep_meets {d : Nat} {e : Int64} (h : natMulC.Meets d e) : natMulKeepC.Meets d e := by
  refine meets_lend h _ (fun x _ => (x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b)) _ _
    (fun x _ => Lends.sepConj (lends_ro (ROPlain.pointsToWords64RO _ _)) (Lends.pointsToWords64 _ _))
    (fun x _ => by rw [natMulC_eq]; dsimp only; rw [SepProp.sepConj_assoc]; exact SepProp.entails_refl _)
    (fun x _ s => ?_) (fun x _ s => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (SepProp.NoRO.pointsToWords64 _ _))
  rw [natMulC_eq]
  refine Lend.post_sepExists fun o' => ?_
  exact keep_last3 _ _ _ _

end ConLecheX86.F2.Prove.Nat.PowDown
