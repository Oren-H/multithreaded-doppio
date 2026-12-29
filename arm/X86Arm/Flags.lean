import X86Arm.Fetch

/-!
# Flags

The AArch64 flags after the emitted code, against the x86-64 flags after the instruction.
-/

namespace X86Arm

open Kraken.AArch64 (XReg XRegOrXzr RegWidth MemWidth)
open Kraken.X64 (Reg64 Reg Width AddrExpr RegOrMem Operand)

variable {A : String → Int64} {lab : String → Bool} {Rd Wr : Nat → Prop}

/-! ## Carries and overflows as conditions on bit vectors -/

theorem sub_unsigned {n : Nat} (x y : BitVec n) :
    ((x - y).unsigned != x.unsigned - y.unsigned) = x.ult y := by
  have h1 := x.isLt
  have h2 := y.isLt
  rw [Bool.eq_iff_iff]
  simp only [BitVec.unsigned, bne_iff_ne, ne_eq, BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub]
  by_cases h : x.toNat < y.toNat
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show 2 ^ n - y.toNat + x.toNat = (x.toNat - y.toNat) + 2 ^ n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]; omega

theorem add_unsigned {n : Nat} (x y : BitVec n) :
    ((x + y).unsigned != x.unsigned + y.unsigned) = x.uaddOverflow y := by
  have h1 := x.isLt
  have h2 := y.isLt
  rw [Bool.eq_iff_iff]
  simp only [BitVec.unsigned, bne_iff_ne, ne_eq, BitVec.uaddOverflow, decide_eq_true_eq, BitVec.toNat_add]
  by_cases h : x.toNat + y.toNat < 2 ^ n
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem sub_signed {n : Nat} (x y : BitVec n) :
    ((x - y).signed != x.signed - y.signed) = x.ssubOverflow y := by
  have h1 := (x - y).toInt_lt
  have h2 := (x - y).le_toInt
  rw [Bool.eq_iff_iff]
  simp only [BitVec.signed, bne_iff_ne, ne_eq]
  constructor
  · intro h
    apply Decidable.byContradiction
    intro h'
    exact h (BitVec.toInt_sub_of_not_ssubOverflow (by simpa using h'))
  · intro h h'
    simp only [BitVec.ssubOverflow, Bool.or_eq_true, decide_eq_true_eq] at h
    rw [h'] at h1 h2
    omega

theorem add_signed {n : Nat} (x y : BitVec n) :
    ((x + y).signed != x.signed + y.signed) = x.saddOverflow y := by
  have h1 := (x + y).toInt_lt
  have h2 := (x + y).le_toInt
  rw [Bool.eq_iff_iff]
  simp only [BitVec.signed, bne_iff_ne, ne_eq]
  constructor
  · intro h
    apply Decidable.byContradiction
    intro h'
    exact h (BitVec.toInt_add_of_not_saddOverflow (by simpa using h'))
  · intro h h'
    simp only [BitVec.saddOverflow, Bool.or_eq_true, decide_eq_true_eq] at h
    rw [h'] at h1 h2
    omega

theorem arm_subs {n : Nat} (x y : BitVec n) :
    Kraken.AArch64.StatusFlags.subs (x - y) x y = ⟨(x - y).msb, x - y == 0, !x.ult y, x.ssubOverflow y⟩ := by
  simp only [Kraken.AArch64.StatusFlags.subs, Kraken.AArch64.StatusFlags.from_result, ← sub_unsigned, ← sub_signed]
  cases h : ((x - y).unsigned == x.unsigned - y.unsigned) <;> simp [bne, h] <;> rfl

theorem arm_adds {n : Nat} (x y : BitVec n) :
    Kraken.AArch64.StatusFlags.adds (x + y) x y = ⟨(x + y).msb, x + y == 0, x.uaddOverflow y, x.saddOverflow y⟩ := by
  simp only [Kraken.AArch64.StatusFlags.adds, Kraken.AArch64.StatusFlags.from_result, ← add_unsigned, ← add_signed]
  rfl

/-! ## The flags that the operations give -/

/-- The flags of `x - y`, in the AArch64 form. -/
def subFl {n : Nat} (x y : BitVec n) : Kraken.AArch64.StatusFlags := ⟨(x - y).msb, x - y == 0, !x.ult y, x.ssubOverflow y⟩
def addFl {n : Nat} (x y : BitVec n) : Kraken.AArch64.StatusFlags :=
  ⟨(x + y).msb, x + y == 0, x.uaddOverflow y, x.saddOverflow y⟩
/-- The flags of a logical result. -/
def logFl {n : Nat} (v : BitVec n) : Kraken.AArch64.StatusFlags := ⟨v.msb, v == 0, true, false⟩

theorem frel_sub (live : Live) {n : Nat} (x y : BitVec n) (af : Bool) :
    FRel live (.from_result (x - y)
      { cf := (x - y).unsigned != x.unsigned - y.unsigned
        af := af
        of := (x - y).signed != x.signed - y.signed }) (subFl x y) := by
  rw [sub_unsigned, sub_signed]
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem frel_log (live : Live) {n : Nat} (v : BitVec n) (af : Bool) :
    FRel live (.from_result v { cf := false, af := af, of := false }) (logFl v) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem frel_none (x y) : FRel .none x y := by constructor <;> intro h <;> cases h

/-- The condition codes agree. -/
theorem cond_eq {cc u c} (h : cond cc = some (u, c)) {f : Live} {x y} (hf : FRel f x y) (hu : u.sub f = true) :
    c.interp y = cc.interp x := by
  obtain ⟨h1, h2, h3, h4⟩ := hf.sub hu
  cases cc <;> cases h <;>
    simp_all [Kraken.X64.CondCode.interp, Kraken.AArch64.CondCode.interp] <;>
    cases x.cf <;> cases x.zf <;> cases x.sf <;> cases x.of <;> rfl

/-! ## Code -/

theorem flagsOf_steps (w : Width) {d : XReg} {a : AState} {v : w.type} (h : (a.reg d).setWidth w.bits = v) :
    ∃ a', Steps A Rd Wr (flagsOf w d) a a' ∧ Keep [T1] a a' ∧ a'.fl = logFl v := by
  refine ⟨_, steps_execs a (by cases w <;> rfl), ?_, ?_⟩
  · cases w
    · exact (Keep.set _ _ _ (by simp)).trans (Keep.flags ..)
    · exact (Keep.set _ _ _ (by simp)).trans (Keep.flags ..)
    · exact Keep.flags ..
    · exact Keep.flags ..
  · subst h
    generalize hx : a.reg d = x
    cases w
    all_goals
      show Kraken.AArch64.StatusFlags.subs _ _ _ = _
      rw [arm_subs]
      simp only [AState.gw, get_reg, hx, up, rw, M.exec, set_same, logFl, Kraken.AArch64.StatusFlags.mk.injEq]
    · show (((x.setWidth 32 <<< 24).setWidth 64).setWidth 32 - (0#12).setWidth 32).msb = (x.setWidth 8).msb ∧
        (((x.setWidth 32 <<< 24).setWidth 64).setWidth 32 - (0#12).setWidth 32 == 0#32) = (x.setWidth 8 == 0#8) ∧
        (!(((x.setWidth 32 <<< 24).setWidth 64).setWidth 32).ult ((0#12).setWidth 32)) = true ∧
        (((x.setWidth 32 <<< 24).setWidth 64).setWidth 32).ssubOverflow ((0#12).setWidth 32) = false
      have h := top_subs (B := 0#32) (b := 0#8) (.inl ⟨rfl, rfl⟩) (up8 x) rfl
      have h0 := subs_zero (x.setWidth 8)
      exact ⟨h.1.trans h0.1, h.2.1.trans h0.2.1, h.2.2.1.trans h0.2.2.1, h.2.2.2.trans h0.2.2.2⟩
    · show (((x.setWidth 32 <<< 16).setWidth 64).setWidth 32 - (0#12).setWidth 32).msb = (x.setWidth 16).msb ∧
        (((x.setWidth 32 <<< 16).setWidth 64).setWidth 32 - (0#12).setWidth 32 == 0#32) = (x.setWidth 16 == 0#16) ∧
        (!(((x.setWidth 32 <<< 16).setWidth 64).setWidth 32).ult ((0#12).setWidth 32)) = true ∧
        (((x.setWidth 32 <<< 16).setWidth 64).setWidth 32).ssubOverflow ((0#12).setWidth 32) = false
      have h := top_subs (B := 0#32) (b := 0#16) (.inr ⟨rfl, rfl⟩) (up16 x) rfl
      have h0 := subs_zero (x.setWidth 16)
      exact ⟨h.1.trans h0.1, h.2.1.trans h0.2.1, h.2.2.1.trans h0.2.2.1, h.2.2.2.trans h0.2.2.2⟩
    · show (x.setWidth 32 - (0#12).setWidth 32).msb = (x.setWidth 32).msb ∧
        (x.setWidth 32 - (0#12).setWidth 32 == 0#32) = (x.setWidth 32 == 0#32) ∧
        (!(x.setWidth 32).ult ((0#12).setWidth 32)) = true ∧
        (x.setWidth 32).ssubOverflow ((0#12).setWidth 32) = false
      exact subs_zero (x.setWidth 32)
    · show (x.setWidth 64 - (0#12).setWidth 64).msb = (x.setWidth 64).msb ∧
        (x.setWidth 64 - (0#12).setWidth 64 == 0#64) = (x.setWidth 64 == 0#64) ∧
        (!(x.setWidth 64).ult ((0#12).setWidth 64)) = true ∧
        (x.setWidth 64).ssubOverflow ((0#12).setWidth 64) = false
      exact subs_zero (x.setWidth 64)

theorem flipC_steps (a : AState) :
    ∃ a', Steps A Rd Wr flipC a a' ∧ Keep [T1] a a' ∧ a'.fl.c = !a.fl.c := by
  refine ⟨_, ⟨_, rfl, _, rfl, rfl⟩, (Keep.set _ _ _ (by simp)).trans (Keep.flags ..), ?_⟩
  show (Kraken.AArch64.StatusFlags.subs _ _ _).c = _
  rw [arm_subs]
  simp only [AState.gw, get_reg, set_same, Kraken.AArch64.CondCode.interp, M.exec]
  rcases Bool.eq_false_or_eq_true a.fl.c with h | h
  rotate_left
  all_goals simp only [h, if_true, if_false, Bool.false_eq_true]
  · show (!((1#64).setWidth 64).ult ((1#12).setWidth 64)) = true; decide
  · show (!((0#64).setWidth 64).ult ((1#12).setWidth 64)) = false; decide

end X86Arm
