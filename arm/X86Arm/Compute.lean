import X86Arm.Flags

/-!
# Computations on registers

`Comp`: the code leaves the result in the result register and the live flags as the x86-64 instruction gives them.
-/

namespace X86Arm

open Kraken.AArch64 (XReg XRegOrXzr RegWidth MemWidth)
open Kraken.X64 (Reg64 Reg Width AddrExpr RegOrMem Operand)

variable {A : String → Int64} {lab : String → Bool} {Rd Wr : Nat → Prop}

def Comp (A : String → Int64) (Rd Wr : Nat → Prop) (k : List M) (d : XReg) {w : Width} (v : w.type) (live : Live)
    (st : Kraken.X64.StatusFlags) (a : AState) : Prop :=
  ∃ b, Steps A Rd Wr k a b ∧ Res w v (b.reg d) ∧ Keep [d, TD, T1, T2] a b ∧ FRel live st b.fl

theorem get_other (a : AState) {d : XReg} {x : XRegOrXzr} (v) (h : x ≠ .reg d) : (a.set d v).get x = a.get x := by
  cases x with
  | XZR => rfl
  | reg r => exact set_other a v fun e => h (e ▸ rfl)

@[simp] theorem get_flags (a : AState) (f) (x) : (a.flags f).get x = a.get x := by cases x <;> rfl

/-- Not a register that computations write before they are done with their operands. -/
def Opnd (x : XRegOrXzr) : Prop := x ≠ .reg T1 ∧ x ≠ .reg T2

theorem Opnd.base {t r} (h : Base t r) (h1 : t ≠ T1) (h2 : t ≠ T2) : Opnd (.reg r) :=
  ⟨fun e => base_ne h (x := T1) (by simp) h1 (by simpa using e),
    fun e => base_ne h (x := T2) (by simp) h2 (by simpa using e)⟩

theorem Opnd.src {x} (h : SrcReg x) : Opnd x := by
  rcases h with rfl | ⟨r, rfl, hb⟩
  · exact ⟨by simp, by simp⟩
  · exact .base hb (by decide) (by decide)

theorem Opnd.dst {r} (h : Base TD r) : Opnd (.reg r) := .base h (by decide) (by decide)

theorem fetch_base {t : XReg} {w : Width} {o : RegOrMem w} {l : Loc} (h : fetch lab t o = some l) : Base t l.reg := by
  unfold fetch at h
  split at h
  · cases h; exact .inr ⟨_, rfl⟩
  · cases h
  · split at h
    · cases h; exact .inl rfl
    · cases h

theorem fetchSrc_src {w : Width} {o : Operand w} {c x} (h : fetchSrc lab o = some (c, x)) : SrcReg x := by
  unfold fetchSrc at h
  split at h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨l, h, rfl, rfl⟩ := h
    exact .inr ⟨_, rfl, fetch_base h⟩
  · split at h <;> cases h
    · exact .inl rfl
    · exact .inr ⟨_, rfl, .inl rfl⟩
  · cases h

theorem gpr_ne (r : Reg64) {x : XReg} (hx : x ∈ scr) : gpr r ≠ x := fun h => gpr_scr r (h ▸ hx)

theorem resReg_ne {w : Width} (d : RegOrMem w) : resReg d ≠ T1 ∧ resReg d ≠ T2 ∧ resReg d ≠ TS ∧ resReg d ≠ TA := by
  unfold resReg
  split
  · split
    · exact ⟨gpr_ne _ (by simp), gpr_ne _ (by simp), gpr_ne _ (by simp), gpr_ne _ (by simp)⟩
    · decide
  · decide

/-! ## Subtraction and comparison -/

/-- `x - y` for its flags. -/
theorem cmpCode_steps (w : Width) {x y : XRegOrXzr} (hy : Opnd y) {a : AState} {u v : w.type}
    (hu : (a.get x).setWidth w.bits = u) (hv : (a.get y).setWidth w.bits = v) :
    ∃ b, Steps A Rd Wr (cmpCode w x y) a b ∧ Keep [T1, T2] a b ∧ b.fl = subFl u v := by
  subst hu hv
  cases w
  · refine ⟨_, ⟨_, rfl, _, rfl, _, rfl, rfl⟩, ?_, ?_⟩
    · exact ((Keep.set _ _ _ (by simp)).trans (Keep.set _ _ _ (by simp))).trans (Keep.flags ..)
    · show Kraken.AArch64.StatusFlags.subs _ _ _ = _
      rw [arm_subs]
      simp only [AState.gw, M.exec, get_reg, set_same, set_other _ _ (show T1 ≠ T2 by decide), get_other _ _ hy.1,
        subFl, Kraken.AArch64.StatusFlags.mk.injEq]
      generalize a.get x = X
      generalize a.get y = Y
      show ((((X.setWidth 32 <<< 24).setWidth 64).setWidth 32) - (((Y.setWidth 32 <<< 24).setWidth 64).setWidth 32)).msb =
          (X.setWidth 8 - Y.setWidth 8).msb ∧
        (((X.setWidth 32 <<< 24).setWidth 64).setWidth 32 - ((Y.setWidth 32 <<< 24).setWidth 64).setWidth 32 == 0#32) =
          (X.setWidth 8 - Y.setWidth 8 == 0#8) ∧
        (!(((X.setWidth 32 <<< 24).setWidth 64).setWidth 32).ult (((Y.setWidth 32 <<< 24).setWidth 64).setWidth 32)) =
          (!(X.setWidth 8).ult (Y.setWidth 8)) ∧
        (((X.setWidth 32 <<< 24).setWidth 64).setWidth 32).ssubOverflow (((Y.setWidth 32 <<< 24).setWidth 64).setWidth 32)
          = (X.setWidth 8).ssubOverflow (Y.setWidth 8)
      exact top_subs (.inl ⟨rfl, rfl⟩) (up8 X) (up8 Y)
  · refine ⟨_, ⟨_, rfl, _, rfl, _, rfl, rfl⟩, ?_, ?_⟩
    · exact ((Keep.set _ _ _ (by simp)).trans (Keep.set _ _ _ (by simp))).trans (Keep.flags ..)
    · show Kraken.AArch64.StatusFlags.subs _ _ _ = _
      rw [arm_subs]
      simp only [AState.gw, M.exec, get_reg, set_same, set_other _ _ (show T1 ≠ T2 by decide), get_other _ _ hy.1,
        subFl, Kraken.AArch64.StatusFlags.mk.injEq]
      generalize a.get x = X
      generalize a.get y = Y
      show ((((X.setWidth 32 <<< 16).setWidth 64).setWidth 32) - (((Y.setWidth 32 <<< 16).setWidth 64).setWidth 32)).msb =
          (X.setWidth 16 - Y.setWidth 16).msb ∧
        (((X.setWidth 32 <<< 16).setWidth 64).setWidth 32 - ((Y.setWidth 32 <<< 16).setWidth 64).setWidth 32 == 0#32) =
          (X.setWidth 16 - Y.setWidth 16 == 0#16) ∧
        (!(((X.setWidth 32 <<< 16).setWidth 64).setWidth 32).ult (((Y.setWidth 32 <<< 16).setWidth 64).setWidth 32)) =
          (!(X.setWidth 16).ult (Y.setWidth 16)) ∧
        (((X.setWidth 32 <<< 16).setWidth 64).setWidth 32).ssubOverflow (((Y.setWidth 32 <<< 16).setWidth 64).setWidth 32)
          = (X.setWidth 16).ssubOverflow (Y.setWidth 16)
      exact top_subs (.inr ⟨rfl, rfl⟩) (up16 X) (up16 Y)
  · exact ⟨_, ⟨_, rfl, rfl⟩, Keep.flags .., arm_subs _ _⟩
  · exact ⟨_, ⟨_, rfl, rfl⟩, Keep.flags .., arm_subs _ _⟩

theorem addCode_steps (w : Width) (hw : isWide w = false) {x y : XRegOrXzr} (hy : Opnd y) {a : AState} {u v : w.type}
    (hu : (a.get x).setWidth w.bits = u) (hv : (a.get y).setWidth w.bits = v) :
    ∃ b, Steps A Rd Wr [.lsli .W32 T1 x (up w), .lsli .W32 T2 y (up w), .adds .W32 .XZR (.reg T1) (.reg T2)] a b ∧
      Keep [T1, T2] a b ∧ b.fl = addFl u v := by
  subst hu hv
  cases w
  · refine ⟨_, ⟨_, rfl, _, rfl, _, rfl, rfl⟩, ?_, ?_⟩
    · exact ((Keep.set _ _ _ (by simp)).trans (Keep.set _ _ _ (by simp))).trans (Keep.flags ..)
    · show Kraken.AArch64.StatusFlags.adds _ _ _ = _
      rw [arm_adds]
      simp only [AState.gw, M.exec, get_reg, set_same, set_other _ _ (show T1 ≠ T2 by decide), get_other _ _ hy.1,
        addFl, Kraken.AArch64.StatusFlags.mk.injEq]
      generalize a.get x = X
      generalize a.get y = Y
      show ((((X.setWidth 32 <<< 24).setWidth 64).setWidth 32) + (((Y.setWidth 32 <<< 24).setWidth 64).setWidth 32)).msb =
          (X.setWidth 8 + Y.setWidth 8).msb ∧
        (((X.setWidth 32 <<< 24).setWidth 64).setWidth 32 + ((Y.setWidth 32 <<< 24).setWidth 64).setWidth 32 == 0#32) =
          (X.setWidth 8 + Y.setWidth 8 == 0#8) ∧
        ((((X.setWidth 32 <<< 24).setWidth 64).setWidth 32).uaddOverflow (((Y.setWidth 32 <<< 24).setWidth 64).setWidth 32))
          = ((X.setWidth 8).uaddOverflow (Y.setWidth 8)) ∧
        (((X.setWidth 32 <<< 24).setWidth 64).setWidth 32).saddOverflow (((Y.setWidth 32 <<< 24).setWidth 64).setWidth 32)
          = (X.setWidth 8).saddOverflow (Y.setWidth 8)
      exact top_adds (.inl ⟨rfl, rfl⟩) (up8 X) (up8 Y)
  · refine ⟨_, ⟨_, rfl, _, rfl, _, rfl, rfl⟩, ?_, ?_⟩
    · exact ((Keep.set _ _ _ (by simp)).trans (Keep.set _ _ _ (by simp))).trans (Keep.flags ..)
    · show Kraken.AArch64.StatusFlags.adds _ _ _ = _
      rw [arm_adds]
      simp only [AState.gw, M.exec, get_reg, set_same, set_other _ _ (show T1 ≠ T2 by decide), get_other _ _ hy.1,
        addFl, Kraken.AArch64.StatusFlags.mk.injEq]
      generalize a.get x = X
      generalize a.get y = Y
      show ((((X.setWidth 32 <<< 16).setWidth 64).setWidth 32) + (((Y.setWidth 32 <<< 16).setWidth 64).setWidth 32)).msb =
          (X.setWidth 16 + Y.setWidth 16).msb ∧
        (((X.setWidth 32 <<< 16).setWidth 64).setWidth 32 + ((Y.setWidth 32 <<< 16).setWidth 64).setWidth 32 == 0#32) =
          (X.setWidth 16 + Y.setWidth 16 == 0#16) ∧
        ((((X.setWidth 32 <<< 16).setWidth 64).setWidth 32).uaddOverflow (((Y.setWidth 32 <<< 16).setWidth 64).setWidth 32))
          = ((X.setWidth 16).uaddOverflow (Y.setWidth 16)) ∧
        (((X.setWidth 32 <<< 16).setWidth 64).setWidth 32).saddOverflow (((Y.setWidth 32 <<< 16).setWidth 64).setWidth 32)
          = (X.setWidth 16).saddOverflow (Y.setWidth 16)
      exact top_adds (.inr ⟨rfl, rfl⟩) (up16 X) (up16 Y)
  · cases hw
  · cases hw

/-- The x86-64 value of an operation; `b` is the destination. -/
def Bin.val : Bin → {n : Nat} → BitVec n → BitVec n → BitVec n
  | .add, _, b, a => a + b
  | .sub, _, b, a => b - a
  | .and, _, b, a => b &&& a
  | .or, _, b, a => b ||| a
  | .xor, _, b, a => b ^^^ a

/-- The operation itself, without flags. -/
theorem alu_res (op : Bin) (w : Width) (d : XReg) {b x : XRegOrXzr} {a : AState} {u v : w.type}
    (hu : (a.get b).setWidth w.bits = u) (hv : (a.get x).setWidth w.bits = v) :
    Res w (op.val u v) (((M.alu op.alu (rw w) d b x).exec A a).reg d) := by
  subst hu hv
  generalize hX : a.get b = X
  generalize hY : a.get x = Y
  cases w
  · show (((M.alu op.alu .W32 d b x).exec A a).reg d).setWidth 8 = op.val (X.setWidth 8) (Y.setWidth 8)
    cases op <;> simp only [M.exec, set_same, Bin.alu, Alu.eval, AState.gw, hX, hY, Bin.val]
    · show ((X.setWidth 32 + Y.setWidth 32).setWidth 64).setWidth 8 = _; exact (low_add _ _ 8 (by decide)).trans (BitVec.add_comm ..)
    · show ((X.setWidth 32 - Y.setWidth 32).setWidth 64).setWidth 8 = _; exact low_sub8 _ _
    · show ((X.setWidth 32 &&& Y.setWidth 32).setWidth 64).setWidth 8 = _; bits
    · show ((X.setWidth 32 ||| Y.setWidth 32).setWidth 64).setWidth 8 = _; bits
    · show ((X.setWidth 32 ^^^ Y.setWidth 32).setWidth 64).setWidth 8 = _; bits
  · show (((M.alu op.alu .W32 d b x).exec A a).reg d).setWidth 16 = op.val (X.setWidth 16) (Y.setWidth 16)
    cases op <;> simp only [M.exec, set_same, Bin.alu, Alu.eval, AState.gw, hX, hY, Bin.val]
    · show ((X.setWidth 32 + Y.setWidth 32).setWidth 64).setWidth 16 = _; exact (low_add _ _ 16 (by decide)).trans (BitVec.add_comm ..)
    · show ((X.setWidth 32 - Y.setWidth 32).setWidth 64).setWidth 16 = _; exact low_sub16 _ _
    · show ((X.setWidth 32 &&& Y.setWidth 32).setWidth 64).setWidth 16 = _; bits
    · show ((X.setWidth 32 ||| Y.setWidth 32).setWidth 64).setWidth 16 = _; bits
    · show ((X.setWidth 32 ^^^ Y.setWidth 32).setWidth 64).setWidth 16 = _; bits
  · show (((M.alu op.alu .W32 d b x).exec A a).reg d) = (op.val (X.setWidth 32) (Y.setWidth 32)).setWidth 64
    cases op <;> simp only [M.exec, set_same, Bin.alu, Alu.eval, AState.gw, hX, hY, Bin.val, BitVec.add_comm]
  · show (((M.alu op.alu .W64 d b x).exec A a).reg d) = (op.val (X.setWidth 64) (Y.setWidth 64)).setWidth 64
    cases op <;> simp only [M.exec, set_same, Bin.alu, Alu.eval, AState.gw, hX, hY, Bin.val, BitVec.add_comm]

/-- The x86-64 flags of an operation. -/
def Bin.flags (op : Bin) {n : Nat} (b a : BitVec n) (af : Bool) : Kraken.X64.StatusFlags :=
  match op with
  | .add => .from_result (a + b)
      { cf := (a + b).unsigned != a.unsigned + b.unsigned, af := af, of := (a + b).signed != a.signed + b.signed }
  | .sub => .from_result (b - a)
      { cf := (b - a).unsigned != b.unsigned - a.unsigned, af := af, of := (b - a).signed != b.signed - a.signed }
  | op => .from_result (op.val b a) { cf := false, af := af, of := false }

theorem addFl_comm {n : Nat} (x y : BitVec n) : addFl x y = addFl y x := by
  have h1 : x.uaddOverflow y = y.uaddOverflow x := by simp [BitVec.uaddOverflow, Nat.add_comm]
  have h2 : x.saddOverflow y = y.saddOverflow x := by simp [BitVec.saddOverflow, Int.add_comm]
  simp only [addFl, BitVec.add_comm x y, h1, h2]

/-- After an addition: the flags other than `cf`. -/
theorem frel_add {live : Live} (hl : live.cf = false) {n : Nat} (b a : BitVec n) (af : Bool) :
    FRel live (Bin.flags .add b a af) (addFl a b) := by
  simp only [Bin.flags, add_unsigned, add_signed]
  exact ⟨fun h => by simp [hl] at h, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- After an addition and `flipC`: `cf`. -/
theorem frel_addC {live : Live} (hc : live.cf = true) (hl : live.addOk = true) {n : Nat} (b a : BitVec n) (af : Bool)
    {y : Kraken.AArch64.StatusFlags} (h : y.c = !(addFl a b).c) : FRel live (Bin.flags .add b a af) y := by
  simp only [Bin.flags, add_unsigned, add_signed]
  simp only [Live.addOk, hc, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hl
  obtain ⟨⟨h1, h2⟩, h3⟩ := hl
  exact ⟨fun _ => h, fun h => by simp [h1] at h, fun h => by simp [h2] at h, fun h => by simp [h3] at h⟩

/-- `flipC` where it is needed. -/
theorem flip_steps {live : Live} (hl : live.addOk = true) {n : Nat} (b a : BitVec n) (af : Bool) {s : AState}
    (h : s.fl = addFl a b) :
    ∃ t, Steps A Rd Wr (if live.cf = true then flipC else []) s t ∧ Keep [T1] s t ∧
      FRel live (Bin.flags .add b a af) t.fl := by
  by_cases hc : live.cf = true
  · rw [if_pos hc]
    obtain ⟨t, h1, h2, h3⟩ := flipC_steps (A := A) (Rd := Rd) (Wr := Wr) s
    exact ⟨t, h1, h2, frel_addC hc hl b a af (h ▸ h3)⟩
  · rw [if_neg hc]
    exact ⟨s, rfl, Keep.refl .., h ▸ frel_add (by simpa using hc) b a af⟩

theorem Keep.get {S a b} (h : Keep S a b) {x : XRegOrXzr} (hx : ∀ r ∈ S, x ≠ .reg r) : b.get x = a.get x := by
  cases x with
  | XZR => rfl
  | reg r => exact h.reg r fun hr => hx r hr rfl

theorem live_none {live : Live} (h : live = .none) (x y) : FRel live x y := h ▸ frel_none x y

/-- **`binCode` computes the operation and its flags.** -/
theorem binCode_comp {op : Bin} {w : Width} {live : Live} {d : XReg} {b x : XRegOrXzr} {k : List M}
    (h : binCode op w live d b x = some k) (hd : d ≠ T1) (hb : Opnd b) (hx : Opnd x) {a : AState} {u v : w.type}
    (hu : (a.get b).setWidth w.bits = u) (hv : (a.get x).setWidth w.bits = v) (af : Bool) :
    Comp A Rd Wr k d (op.val u v) live (op.flags u v af) a := by
  -- the operation at the end, after code that keeps the operands
  have last : ∀ {c : List M} {a1 : AState}, Steps A Rd Wr c a a1 → Keep [T1, T2] a a1 →
      FRel live (op.flags u v af) a1.fl → Comp A Rd Wr (c ++ [.alu op.alu (rw w) d b x]) d (op.val u v) live
        (op.flags u v af) a := by
    intro c a1 h1 h2 h3
    refine ⟨_, h1.append ⟨_, rfl, rfl⟩, alu_res op w d ?_ ?_, ?_, h3⟩
    · rw [h2.get (by simp; exact hb)]; exact hu
    · rw [h2.get (by simp; exact hx)]; exact hv
    · exact (h2.mono (by simp)).trans (Keep.set _ _ _ (by simp))
  -- a wide operation that sets the flags itself
  have logic : op ≠ .add → op ≠ .sub →
      (if live = .none then some [M.alu op.alu (rw w) d b x] else some (.alu op.alu (rw w) d b x :: flagsOf w d)) = some k →
      Comp A Rd Wr k d (op.val u v) live (op.flags u v af) a := by
    intro h1 h2 h
    split at h
    · rename_i hl
      cases h
      exact last (c := []) rfl (Keep.refl ..) (live_none hl ..)
    · cases h
      have hr := alu_res (A := A) op w d hu hv
      obtain ⟨a2, k1, k2, k3⟩ := flagsOf_steps (A := A) (Rd := Rd) (Wr := Wr) w hr.low
      refine ⟨a2, ⟨_, rfl, k1⟩, ?_, (Keep.set _ _ _ (by simp)).trans (k2.mono (by simp)), ?_⟩
      · rw [k2.reg d (by simpa using hd)]; exact hr
      · rw [k3]
        cases op <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact frel_log live _ af
  cases op
  case add =>
    unfold binCode at h
    dsimp only at h
    split at h
    · cases h
    rename_i hl
    have hl : live.addOk = true := by simpa using hl
    split at h
    · rename_i hw
      cases h
      have hr := alu_res (A := A) .add w d hu hv
      have hfl : ((M.adds (rw w) (.reg d) b x).exec A a).fl = addFl v u := by
        subst hu hv
        cases w <;> first | (cases hw; done) | exact (arm_adds _ _).trans (addFl_comm _ _)
      obtain ⟨a2, k1, k2, k3⟩ := flip_steps (A := A) (Rd := Rd) (Wr := Wr) hl u v af hfl
      refine ⟨a2, ⟨_, rfl, k1⟩, ?_, ?_, k3⟩
      · rw [k2.reg d (by simpa using hd)]; exact hr
      · exact ((Keep.flags ..).trans (Keep.set _ _ _ (by simp))).trans (k2.mono (by simp))
    rename_i hw
    have hw : isWide w = false := by simpa using hw
    split at h
    · rename_i hl
      cases h
      have : rw w = .W32 := by cases w <;> first | rfl | cases hw
      rw [← this]
      exact last (c := []) rfl (Keep.refl ..) (live_none hl ..)
    · cases h
      obtain ⟨a1, k1, k2, k3⟩ := addCode_steps (A := A) (Rd := Rd) (Wr := Wr) w hw hx hu hv
      obtain ⟨a2, j1, j2, j3⟩ := flip_steps (A := A) (Rd := Rd) (Wr := Wr) hl u v af (k3.trans (addFl_comm ..))
      have : rw w = .W32 := by cases w <;> first | rfl | cases hw
      have := last (k1.append j1) (k2.trans (j2.mono (by simp))) j3
      simp_all [Bin.alu]
  case sub =>
    unfold binCode at h
    dsimp only at h
    split at h
    · rename_i hw
      cases h
      have hr := alu_res (A := A) .sub w d hu hv
      refine ⟨_, ⟨_, rfl, rfl⟩, hr, (Keep.flags ..).trans (Keep.set _ _ _ (by simp)), ?_⟩
      have hfl : ((M.subs (rw w) (.reg d) b x).exec A a).fl = subFl u v := by
        subst hu hv
        cases w <;> first | (cases hw; done) | exact arm_subs _ _
      rw [hfl]; exact frel_sub live u v af
    rename_i hw
    have hw : isWide w = false := by simpa using hw
    have hrw : rw w = .W32 := by cases w <;> first | rfl | cases hw
    split at h
    · rename_i hl
      cases h
      rw [← hrw]
      exact last (c := []) rfl (Keep.refl ..) (live_none hl ..)
    · cases h
      obtain ⟨a1, k1, k2, k3⟩ := cmpCode_steps (A := A) (Rd := Rd) (Wr := Wr) w hx hu hv
      have := last k1 k2 (k3 ▸ frel_sub live u v af)
      simpa [cmpCode, hw, hrw, Bin.alu] using this
  case and => exact logic (by simp) (by simp) h
  case or => exact logic (by simp) (by simp) h
  case xor => exact logic (by simp) (by simp) h

end X86Arm
