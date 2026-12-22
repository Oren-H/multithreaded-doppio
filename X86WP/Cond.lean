module

public import X86WP.Core

@[expose] public section

set_option linter.unusedSimpArgs false

namespace X86WP

theorem bv_sub_beq_zero {n : Nat} (b a : BitVec n) : (b - a == 0#n) = (b == a) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
  constructor
  · intro h; calc b = b - a + a := (BitVec.sub_add_cancel b a).symm
      _ = a := by rw [h]; simp
  · intro h; subst h; simp

namespace Flags

/-! ## `Flags.sub b a`: the flags of `b - a` -/

theorem sub_zf {w : Width} (b a : w.type) : (Flags.sub b a).zf = (b == a) := by
  simp only [Flags.sub, StatusFlags.from_result, BitVec.zero_eq, bv_sub_beq_zero]

theorem sub_cf {w : Width} (b a : w.type) : (Flags.sub b a).cf = b.ult a := by
  simp only [Flags.sub, StatusFlags.from_result, BitVec.unsigned, BitVec.ult]
  have := a.isLt; have := b.isLt
  cases w <;> simp only [Width.bits] at * <;> rw [BitVec.toNat_sub] <;>
  by_cases h : b.toNat < a.toNat <;> simp [h] <;> omega

/-- The overflow flag of `b - a`: the signed difference `b.toInt - a.toInt` does not fit in
`w.bits` bits. -/
theorem sub_of {w : Width} (b a : w.type) :
    (Flags.sub b a).of = BitVec.ssubOverflow b a := by
  simp only [Flags.sub, StatusFlags.from_result, BitVec.signed, BitVec.ssubOverflow,
    BitVec.toInt_sub]
  have h1 := @BitVec.two_mul_toInt_lt _ b
  have h2 := @BitVec.le_two_mul_toInt _ b
  have h3 := @BitVec.two_mul_toInt_lt _ a
  have h4 := @BitVec.le_two_mul_toInt _ a
  generalize b.toInt = x at *
  generalize a.toInt = y at *
  rw [Int.bmod_def]
  cases w <;> simp only [Width.bits] at * <;> split <;> grind

theorem sub_pf {w : Width} (b a : w.type) :
    (Flags.sub b a).pf = (((b - a).take 8).cpop % 2 == 0#8) := by
  simp only [Flags.sub, StatusFlags.from_result, BitVec.zero_eq]

/-- `sf != of` after `b - a` is the signed comparison `b < a`. -/
theorem sub_sf_bne_of {w : Width} (b a : w.type) :
    ((Flags.sub b a).sf != (Flags.sub b a).of) = b.slt a := by
  simp only [Flags.sub, StatusFlags.from_result, BitVec.signed, BitVec.slt, BitVec.msb_eq_toInt,
    BitVec.toInt_sub]
  have h1 := @BitVec.two_mul_toInt_lt _ b
  have h2 := @BitVec.le_two_mul_toInt _ b
  have h3 := @BitVec.two_mul_toInt_lt _ a
  have h4 := @BitVec.le_two_mul_toInt _ a
  generalize b.toInt = x at *
  generalize a.toInt = y at *
  rw [Int.bmod_def]
  cases w <;> simp only [Width.bits] at * <;> split <;> grind

/-! ## `Flags.logic v af`: the flags of a bitwise operation with result `v` -/

theorem logic_zf {w : Width} (v : w.type) (af : Bool) : (Flags.logic v af).zf = (v == 0#_) := by
  simp only [Flags.logic, StatusFlags.from_result, BitVec.zero_eq]

theorem logic_cf {w : Width} (v : w.type) (af : Bool) : (Flags.logic v af).cf = false := by
  simp only [CondCode.interp, Flags.logic, Flags.sub, Flags.add, StatusFlags.from_result, Bool.not_false]

theorem logic_of {w : Width} (v : w.type) (af : Bool) : (Flags.logic v af).of = false := by
  simp only [CondCode.interp, Flags.logic, Flags.sub, Flags.add, StatusFlags.from_result, Bool.not_false]

theorem logic_sf {w : Width} (v : w.type) (af : Bool) : (Flags.logic v af).sf = v.msb := by
  simp only [CondCode.interp, Flags.logic, Flags.sub, Flags.add, StatusFlags.from_result, Bool.not_false]

theorem logic_pf {w : Width} (v : w.type) (af : Bool) :
    (Flags.logic v af).pf = ((v.take 8).cpop % 2 == 0#8) := by
  simp only [Flags.logic, StatusFlags.from_result, BitVec.zero_eq]

/-! ## `Flags.add a b`: the flags of `a + b` -/

theorem add_zf {w : Width} (a b : w.type) : (Flags.add a b).zf = (a + b == 0#_) := by
  simp only [Flags.add, StatusFlags.from_result, BitVec.zero_eq]

/-- The overflow flag of `a + b`: the signed sum does not fit (w-g27: checked `i64` additions, `jo`). -/
theorem add_of {w : Width} (a b : w.type) :
    (Flags.add a b).of = BitVec.saddOverflow a b := by
  simp only [Flags.add, StatusFlags.from_result, BitVec.signed, BitVec.saddOverflow,
    BitVec.toInt_add]
  have h1 := @BitVec.two_mul_toInt_lt _ a
  have h2 := @BitVec.le_two_mul_toInt _ a
  have h3 := @BitVec.two_mul_toInt_lt _ b
  have h4 := @BitVec.le_two_mul_toInt _ b
  generalize a.toInt = x at *
  generalize b.toInt = y at *
  rw [Int.bmod_def]
  cases w <;> simp only [Width.bits] at * <;> split <;> grind

/-- The carry flag of `a + b`: the unsigned sum does not fit in `w.bits` bits. -/
theorem add_cf {w : Width} (a b : w.type) :
    (Flags.add a b).cf = decide (2 ^ w.bits ≤ a.toNat + b.toNat) := by
  simp only [Flags.add, StatusFlags.from_result, BitVec.unsigned, BitVec.toNat_add]
  have := a.isLt; have := b.isLt
  by_cases h : 2 ^ w.bits ≤ a.toNat + b.toNat <;> simp only [h, decide_true, decide_false] <;>
  cases w <;> simp only [Width.bits] at * <;> simp [bne_iff_ne] <;> omega

end Flags

namespace Cond

/-! ## After `cmp`/`sub`: `Flags.sub b a`, the flags of `b - a` -/

theorem o_add {w : Width} (a b : w.type) :
    CondCode.interp .o (Flags.add a b) = BitVec.saddOverflow a b :=
  Flags.add_of a b

theorem no_add {w : Width} (a b : w.type) :
    CondCode.interp .no (Flags.add a b) = !(BitVec.saddOverflow a b) := by
  simp only [CondCode.interp, Flags.add_of]

theorem o_sub {w : Width} (b a : w.type) :
    CondCode.interp .o (Flags.sub b a) = BitVec.ssubOverflow b a :=
  Flags.sub_of b a

theorem no_sub {w : Width} (b a : w.type) :
    CondCode.interp .no (Flags.sub b a) = !(BitVec.ssubOverflow b a) := by
  simp only [CondCode.interp, Flags.sub_of]

theorem e_sub {w : Width} (b a : w.type) : CondCode.interp .z (Flags.sub b a) = (b == a) :=
  Flags.sub_zf b a

theorem ne_sub {w : Width} (b a : w.type) : CondCode.interp .nz (Flags.sub b a) = !(b == a) := by
  simp only [CondCode.interp, Flags.sub_zf]

theorem b_sub {w : Width} (b a : w.type) : CondCode.interp .c (Flags.sub b a) = b.ult a :=
  Flags.sub_cf b a

theorem ae_sub {w : Width} (b a : w.type) : CondCode.interp .nc (Flags.sub b a) = !(b.ult a) := by
  simp only [CondCode.interp, Flags.sub_cf]

theorem a_sub {w : Width} (b a : w.type) : CondCode.interp .a (Flags.sub b a) = a.ult b := by
  simp only [CondCode.interp, Flags.sub_cf, Flags.sub_zf, BitVec.ult]
  by_cases h : a.toNat < b.toNat
  · have h1 : ¬ b.toNat < a.toNat := by omega
    have h2 : b ≠ a := fun e => by subst e; omega
    simp [h, h1, h2]
  · by_cases h' : b = a
    · subst h'; simp
    · have h1 : b.toNat < a.toNat := by
        have : b.toNat ≠ a.toNat := fun e => h' (BitVec.eq_of_toNat_eq e)
        omega
      simp [h, h1]

theorem be_sub {w : Width} (b a : w.type) : CondCode.interp .be (Flags.sub b a) = !(a.ult b) := by
  have := a_sub b a
  simp only [CondCode.interp] at this ⊢
  rw [← this]; cases (Flags.sub b a).cf <;> cases (Flags.sub b a).zf <;> rfl

theorem s_sub {w : Width} (b a : w.type) : CondCode.interp .s (Flags.sub b a) = (b - a).msb := by
  simp only [CondCode.interp, Flags.logic, Flags.sub, Flags.add, StatusFlags.from_result, Bool.not_false]

theorem ns_sub {w : Width} (b a : w.type) :
    CondCode.interp .ns (Flags.sub b a) = !(b - a).msb := by
  simp only [CondCode.interp, Flags.logic, Flags.sub, Flags.add, StatusFlags.from_result, Bool.not_false]

theorem p_sub {w : Width} (b a : w.type) :
    CondCode.interp .p (Flags.sub b a) = (((b - a).take 8).cpop % 2 == 0#8) :=
  Flags.sub_pf b a

theorem np_sub {w : Width} (b a : w.type) :
    CondCode.interp .np (Flags.sub b a) = !(((b - a).take 8).cpop % 2 == 0#8) := by
  simp only [CondCode.interp, Flags.sub_pf]

theorem l_sub {w : Width} (b a : w.type) : CondCode.interp .l (Flags.sub b a) = b.slt a :=
  Flags.sub_sf_bne_of b a

theorem ge_sub {w : Width} (b a : w.type) :
    CondCode.interp .ge (Flags.sub b a) = !(b.slt a) := by
  have := Flags.sub_sf_bne_of b a
  simp only [CondCode.interp]
  rw [← this]; cases (Flags.sub b a).sf <;> cases (Flags.sub b a).of <;> rfl

theorem le_sub {w : Width} (b a : w.type) : CondCode.interp .le (Flags.sub b a) = b.sle a := by
  simp only [CondCode.interp, Flags.sub_sf_bne_of, Flags.sub_zf, BitVec.slt, BitVec.sle]
  by_cases h : b = a
  · subst h; simp
  · have : b.toInt ≠ a.toInt := fun e => h (BitVec.toInt_inj.mp e)
    have hne : (b == a) = false := by simp [h]
    rw [hne, Bool.or_false]
    by_cases hl : b.toInt < a.toInt
    · have hle : b.toInt ≤ a.toInt := by omega
      simp [hl, hle]
    · have hle : ¬ b.toInt ≤ a.toInt := by omega
      simp [hl, hle]

theorem g_sub {w : Width} (b a : w.type) : CondCode.interp .g (Flags.sub b a) = a.slt b := by
  have hl := Flags.sub_sf_bne_of b a
  have hg : (!(Flags.sub b a).zf && ((Flags.sub b a).sf == (Flags.sub b a).of)) =
      (!(b == a) && !(b.slt a)) := by
    rw [← hl, Flags.sub_zf]; cases (Flags.sub b a).sf <;> cases (Flags.sub b a).of <;> rfl
  simp only [CondCode.interp]
  rw [hg]
  simp only [BitVec.slt]
  by_cases h : b = a
  · subst h; simp
  · have : b.toInt ≠ a.toInt := fun e => h (BitVec.toInt_inj.mp e)
    have hne : (b == a) = false := by simp [h]
    rw [hne, Bool.not_false, Bool.true_and]
    by_cases hl : a.toInt < b.toInt
    · have hle : ¬ b.toInt < a.toInt := by omega
      simp [hl, hle]
    · have hle : b.toInt < a.toInt := by omega
      simp [hl, hle]

/-! ## After `test`/`and`/`or`/`xor`: `Flags.logic v af` (`cf = of = false`; `af` does not matter) -/

theorem o_logic {w : Width} (v : w.type) (af : Bool) :
    CondCode.interp .o (Flags.logic v af) = false := by
  simp only [CondCode.interp, Flags.logic, Flags.sub, Flags.add, StatusFlags.from_result, Bool.not_false]

theorem no_logic {w : Width} (v : w.type) (af : Bool) :
    CondCode.interp .no (Flags.logic v af) = true := by
  simp only [CondCode.interp, Flags.logic, Flags.sub, Flags.add, StatusFlags.from_result, Bool.not_false]

theorem b_logic {w : Width} (v : w.type) (af : Bool) :
    CondCode.interp .c (Flags.logic v af) = false := by
  simp only [CondCode.interp, Flags.logic, Flags.sub, Flags.add, StatusFlags.from_result, Bool.not_false]

theorem ae_logic {w : Width} (v : w.type) (af : Bool) :
    CondCode.interp .nc (Flags.logic v af) = true := by
  simp only [CondCode.interp, Flags.logic, Flags.sub, Flags.add, StatusFlags.from_result, Bool.not_false]

theorem e_logic {w : Width} (v : w.type) (af : Bool) :
    CondCode.interp .z (Flags.logic v af) = (v == 0#_) :=
  Flags.logic_zf v af

theorem ne_logic {w : Width} (v : w.type) (af : Bool) :
    CondCode.interp .nz (Flags.logic v af) = !(v == 0#_) := by
  simp only [CondCode.interp, Flags.logic_zf]

theorem be_logic {w : Width} (v : w.type) (af : Bool) :
    CondCode.interp .be (Flags.logic v af) = (v == 0#_) := by
  simp only [CondCode.interp, Flags.logic_cf, Flags.logic_zf, Bool.false_or]

theorem a_logic {w : Width} (v : w.type) (af : Bool) :
    CondCode.interp .a (Flags.logic v af) = !(v == 0#_) := by
  simp only [CondCode.interp, Flags.logic_cf, Flags.logic_zf, Bool.not_false, Bool.true_and]

theorem s_logic {w : Width} (v : w.type) (af : Bool) :
    CondCode.interp .s (Flags.logic v af) = v.msb := by
  simp only [CondCode.interp, Flags.logic, Flags.sub, Flags.add, StatusFlags.from_result, Bool.not_false]

theorem ns_logic {w : Width} (v : w.type) (af : Bool) :
    CondCode.interp .ns (Flags.logic v af) = !v.msb := by
  simp only [CondCode.interp, Flags.logic, Flags.sub, Flags.add, StatusFlags.from_result, Bool.not_false]

theorem p_logic {w : Width} (v : w.type) (af : Bool) :
    CondCode.interp .p (Flags.logic v af) = ((v.take 8).cpop % 2 == 0#8) :=
  Flags.logic_pf v af

theorem np_logic {w : Width} (v : w.type) (af : Bool) :
    CondCode.interp .np (Flags.logic v af) = !((v.take 8).cpop % 2 == 0#8) := by
  simp only [CondCode.interp, Flags.logic_pf]

theorem l_logic {w : Width} (v : w.type) (af : Bool) :
    CondCode.interp .l (Flags.logic v af) = v.msb := by
  simp only [CondCode.interp, Flags.logic_sf, Flags.logic_of, Bool.bne_false]

theorem ge_logic {w : Width} (v : w.type) (af : Bool) :
    CondCode.interp .ge (Flags.logic v af) = !v.msb := by
  simp only [CondCode.interp, Flags.logic_sf, Flags.logic_of]
  cases v.msb <;> rfl

theorem le_logic {w : Width} (v : w.type) (af : Bool) :
    CondCode.interp .le (Flags.logic v af) = (v.msb || v == 0#_) := by
  simp only [CondCode.interp, Flags.logic_sf, Flags.logic_of, Flags.logic_zf, Bool.bne_false]

theorem g_logic {w : Width} (v : w.type) (af : Bool) :
    CondCode.interp .g (Flags.logic v af) = (!(v == 0#_) && !v.msb) := by
  simp only [CondCode.interp, Flags.logic_sf, Flags.logic_of, Flags.logic_zf]
  cases v.msb <;> rfl

/-! ## After `add`: `Flags.add a b`, the flags of `a + b` -/

theorem e_add {w : Width} (a b : w.type) :
    CondCode.interp .z (Flags.add a b) = (a + b == 0#_) :=
  Flags.add_zf a b

theorem ne_add {w : Width} (a b : w.type) :
    CondCode.interp .nz (Flags.add a b) = !(a + b == 0#_) := by
  simp only [CondCode.interp, Flags.add_zf]

theorem s_add {w : Width} (a b : w.type) : CondCode.interp .s (Flags.add a b) = (a + b).msb := by
  simp only [CondCode.interp, Flags.logic, Flags.sub, Flags.add, StatusFlags.from_result, Bool.not_false]

theorem ns_add {w : Width} (a b : w.type) :
    CondCode.interp .ns (Flags.add a b) = !(a + b).msb := by
  simp only [CondCode.interp, Flags.logic, Flags.sub, Flags.add, StatusFlags.from_result, Bool.not_false]

theorem b_add {w : Width} (a b : w.type) :
    CondCode.interp .c (Flags.add a b) = decide (2 ^ w.bits ≤ a.toNat + b.toNat) :=
  Flags.add_cf a b

theorem ae_add {w : Width} (a b : w.type) :
    CondCode.interp .nc (Flags.add a b) = !decide (2 ^ w.bits ≤ a.toNat + b.toNat) := by
  simp only [CondCode.interp, Flags.add_cf]

end Cond

end X86WP
