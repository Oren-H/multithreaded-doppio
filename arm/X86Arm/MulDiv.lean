import X86Arm.Moves

/-!
# Multiplication, `bsr`, and division
-/

namespace X86Arm

open Kraken (Labels label!)
open Kraken.AArch64 (XReg XRegOrXzr RegWidth MemWidth)
open Kraken.X64 (Reg64 Reg Width AddrExpr RegOrMem Operand Operation Effects undefined ShiftCountExpr)

attribute [local instance] addr64

variable {A : String → Int64} {lab : String → Bool} {Rd Wr : Nat → Prop}

/-- Flags that an instruction leaves open: those that the AArch64 code has. -/
def openSt (y : Kraken.AArch64.StatusFlags) (cf of : Bool) : Kraken.X64.StatusFlags :=
  { cf := cf, pf := false, af := false, zf := y.z, sf := y.n, of := of }

theorem frel_open {live : Live} (h1 : live.cf = false) (h2 : live.of = false) (y cf of) :
    FRel live (openSt y cf of) y :=
  ⟨fun h => by simp [h1] at h, fun _ => rfl, fun _ => rfl, fun h => by simp [h2] at h⟩

theorem imul_sim {w : Width} {o : Option (RegOrMem w)} {d : RegOrMem w} {x : Operand w} {r : Reg64} {f live : Live}
    {l : Loc} {c1 x1} (h0 : o.getD d = .reg (.low r w)) (hc : live.cf = false) (ho : live.of = false)
    (hw : isWide w = true) (h1 : fetch lab TD d = some l) (h2 : fetchSrc lab x = some (c1, x1)) {s : XData} {a : AState}
    (hr : Rel f s a) (hx : XRuns A lab Rd Wr (.imul o d x) s) :
    Sim A lab Rd Wr live (.imul o d x) (c1 ++ l.code ++ [.alu .mul (rw w) (gpr r) (.reg l.reg) x1]) s a := by
  have hd := fetch_ok h1
  have hs := fetchSrc_ok h2
  have next : ∀ [L : Labels], Agree A lab L → ∀ (Rd Wr : Nat → Prop) (Ex : Std.Rco Int64 → Prop)
      (post : Kraken.X64.MachineState → Prop) (p : Std.Rco Int64) (next : XData → Effects) (jmp : Int64 → XData → Effects),
      AllP Rd Wr Ex post (Operation.interp (.imul o d x) p s next jmp) → RmRd A Rd s d ∧ OpRd A Rd s x ∧
        ∀ y, ∃ st, st = openSt y ((rmVal A s d * opVal A s x).signed != (rmVal A s d).signed * (opVal A s x).signed)
            ((rmVal A s d * opVal A s x).signed != (rmVal A s d).signed * (opVal A s x).signed) ∧
          AllP Rd Wr Ex post (next (rmSet A { s with status := st } (.reg (.low r w)) (rmVal A s d * opVal A s x))) := by
    intro L hL Rd Wr Ex post p next jmp h
    have fin {α β γ δ : Prop} (h : α ∧ β ∧ γ) (g : γ → δ) : α ∧ β ∧ δ := ⟨h.1, h.2.1, g h.2.2⟩
    cases o with
    | none =>
      simp only [Operation.interp, allP_op hL hs, allP_rm hL hd] at h
      refine fin h fun h y => ⟨_, rfl, ?_⟩
      have h0 : d = .reg (.low r w) := h0
      have e : ∀ v ret, Kraken.X64.MachineData.set s d v p ret = ret (s.setReg (.low r w) v) := by
        intro v ret; rw [h0]; rfl
      rw [e] at h
      exact h y.n y.z false false
    | some d' =>
      have h0 : d' = .reg (.low r w) := h0
      subst h0
      simp only [Operation.interp, allP_op hL hs, allP_rm hL hd] at h
      exact fin h fun h y => ⟨_, rfl, h y.n y.z false false⟩
  obtain ⟨L, hL, Ex, post, p, nx, jmp, hx⟩ := hx
  obtain ⟨q1, q2, _⟩ := next hL _ _ _ _ _ _ _ hx
  obtain ⟨a1, k1, k2, k3, k4, k5⟩ := fetchSrc_steps (Wr := Wr) h2 hr q2
  have hr1 := hr.keep (k3.mono (by simp)) k4
  obtain ⟨a2, j1, j2, j3, j4, j5, _⟩ := fetch_steps (Wr := Wr) h1 (by decide) hr1 q1 (by simp)
  have i2 : (a2.get x1).setWidth w.bits = opVal A s x := (congrArg _ (k5.keep j3)).trans k2
  refine reg_sim hr (r := r) hw ((k1.append j1).append (steps_one _ rfl))
    (((k3.mono (by simp)).trans (j3.mono (by simp))).trans (Keep.set _ _ _ (by simp)))
    (v := rmVal A s d * opVal A s x) (st := openSt a2.fl
      ((rmVal A s d * opVal A s x).signed != (rmVal A s d).signed * (opVal A s x).signed)
      ((rmVal A s d * opVal A s x).signed != (rmVal A s d).signed * (opVal A s x).signed)) ?_
    (frel_open hc ho a2.fl _ _) (fun hL Rd Wr Ex post p nx jmp h => ?_)
  rotate_left
  · obtain ⟨_, _, h⟩ := next hL _ _ _ _ _ _ _ h
    obtain ⟨st, rfl, h⟩ := h a2.fl
    exact h
  · refine (set_same ..).trans ?_
    have j2 : (a2.reg l.reg).setWidth w.bits = rmVal A s d := j2
    rw [← i2, ← j2]
    cases w <;> first | (cases hw; done) | rfl

theorem reg_rel2 {f live : Live} {s : XData} {a b : AState} (hr : Rel f s a) {r q : Reg64} (hrq : r ≠ q)
    (hk : Keep (gpr r :: gpr q :: scr) a b) {u v : BitVec 64} (hu : b.reg (gpr r) = u) (hv : b.reg (gpr q) = v)
    {st : Kraken.X64.StatusFlags} (hf : FRel live st b.fl) :
    Rel live { s with regs := (s.regs.set64 r u).set64 q v, status := st } b := by
  refine ⟨fun x => ?_, hk.mem.trans hr.mem, hf⟩
  show _ = ((s.regs.set64 r u).set64 q v).get64 x
  rw [xget_set, xget_set]
  split
  · subst x; exact hv
  · split
    · subst x; exact hu
    · rename_i h1 h2
      refine (hk.reg _ ?_).trans (hr.reg x)
      have := gpr_scr x
      simp only [List.mem_cons, not_or] at this ⊢
      exact ⟨fun h => h2 (gpr_inj.mp h), fun h => h1 (gpr_inj.mp h), this⟩

theorem mul_sim {x : RegOrMem .W64} {f live : Live} {l : Loc} (hc : live.cf = false) (ho : live.of = false)
    (h1 : fetch lab TS x = some l) {s : XData} {a : AState} (hr : Rel f s a) (hx : XRuns A lab Rd Wr (.mul x) s) :
    Sim A lab Rd Wr live (.mul x) (l.code ++ [.alu .mul .W64 TD (.reg (gpr .rax)) (.reg l.reg),
        .umulh (gpr .rdx) (.reg (gpr .rax)) (.reg l.reg), .alu .orr .W64 (gpr .rax) .XZR (.reg TD)]) s a := by
  have hs := fetch_ok h1
  let u : BitVec 64 := s.regs.get (.low .rax .W64)
  let v : BitVec 64 := rmVal A s x
  have next : ∀ [L : Labels], Agree A lab L → ∀ (Rd Wr : Nat → Prop) (Ex : Std.Rco Int64 → Prop)
      (post : Kraken.X64.MachineState → Prop) (p : Std.Rco Int64) (next : XData → Effects) (jmp : Int64 → XData → Effects),
      AllP Rd Wr Ex post (Operation.interp (.mul x) p s next jmp) → RmRd A Rd s x ∧
        ∀ y, ∃ st, st = openSt y ((u * v).unsigned != u.unsigned * v.unsigned) ((u * v).unsigned != u.unsigned * v.unsigned) ∧
          AllP Rd Wr Ex post (next { s with
            regs := (s.regs.set64 .rax (u * v)).set64 .rdx (BitVec.ofInt 64 ((u.unsigned * v.unsigned) >>> 64))
            status := st }) := by
    intro L hL Rd Wr Ex post p next jmp h
    simp only [Operation.interp, allP_rm hL hs, allP_undef] at h
    exact ⟨h.1, fun y => ⟨_, rfl, h.2 y.n y.z false false⟩⟩
  obtain ⟨L, hL, Ex, post, p, nx, jmp, hx⟩ := hx
  obtain ⟨q1, _⟩ := next hL _ _ _ _ _ _ _ hx
  obtain ⟨a1, k1, k2, k3, k4, k5, _⟩ := fetch_steps (Wr := Wr) h1 (by decide) hr q1 (by simp)
  have hr1 := hr.keep (k3.mono (by simp)) k4
  have k2 : a1.reg l.reg = v := (BitVec.setWidth_eq _).symm.trans k2
  have hu : a1.reg (gpr .rax) = u := (hr1.reg .rax).trans ((get_low ..).trans (BitVec.setWidth_eq _)).symm
  have hl : l.reg ≠ TD := base_ne k5 (by simp) (by decide)
  have e1 : (M.alu .mul .W64 TD (.reg (gpr .rax)) (.reg l.reg)).exec A a1 = a1.set TD (u * v) := by
    show a1.set TD _ = _
    simp [Alu.eval, AState.gw, hu, k2]
  have e2 : (M.umulh (gpr .rdx) (.reg (gpr .rax)) (.reg l.reg)).exec A (a1.set TD (u * v)) =
      (a1.set TD (u * v)).set (gpr .rdx) (BitVec.ofNat 64 (u.toNat * v.toNat / 2 ^ 64)) := by
    show (a1.set TD _).set _ _ = _
    rw [get_reg, get_reg, set_other _ _ hl, set_other _ _ (by decide), hu, k2]
  have e3 (b : AState) : (M.alu .orr .W64 (gpr .rax) .XZR (.reg TD)).exec A b = b.set (gpr .rax) (b.reg TD) := by
    show b.set _ _ = _
    simp [Alu.eval, AState.gw]
  refine ⟨_, _, k1.append (steps_exec rfl (steps_exec rfl (steps_one _ rfl))),
    reg_rel2 hr (r := .rax) (q := .rdx) (u := u * v) (v := BitVec.ofInt 64 ((u.unsigned * v.unsigned) >>> 64))
      (by decide) ?_ ?_ ?_ (frel_open hc ho _ ((u * v).unsigned != u.unsigned * v.unsigned)
        ((u * v).unsigned != u.unsigned * v.unsigned)),
    fun hL Rd Wr Ex post p nx jmp h => ?_⟩
  rotate_left 3
  · obtain ⟨_, h⟩ := next hL _ _ _ _ _ _ _ h
    obtain ⟨st, rfl, h⟩ := h _
    exact h
  all_goals rw [e1, e2, e3]
  · exact (((k3.mono (by simp)).trans (Keep.set _ _ _ (by simp))).trans (Keep.set _ _ _ (by simp))).trans
      (Keep.set _ _ _ (by simp))
  · rw [set_same, set_other _ _ (by decide), set_same]
  · rw [set_other _ _ (by decide), set_same]
    have h : u.unsigned * v.unsigned = ((u.toNat * v.toNat : Nat) : Int) := by simp [BitVec.unsigned]
    rw [h, show ((u.toNat * v.toNat : Nat) : Int) >>> 64 = ((u.toNat * v.toNat) >>> 64 : Nat) from rfl,
      BitVec.ofInt_natCast, Nat.shiftRight_eq_div_pow]

theorem exec_csel (d : XReg) (n m : XRegOrXzr) (cc : Kraken.AArch64.CondCode) (b : AState) :
    (M.csel .W64 d n m cc).exec A b = b.set d (if cc.interp b.fl then b.get n else b.get m) := by
  show b.set d _ = _
  cases cc.interp b.fl <;> simp [AState.gw]

theorem bsr_code (w : Width) (hw : isWide w = true) (r : Reg64) (l : XReg) {a : AState} {v : w.type}
    (hv : (a.reg l).setWidth w.bits = v) :
    ∃ b, Steps A Rd Wr [.alu .orr (rw w) TS .XZR (.reg l), .clz (rw w) TD (.reg TS),
      .movz T1 (BitVec.ofNat 16 (w.bits - 1)) 0, .alu .sub (rw w) TD (.reg T1) (.reg TD),
      .subsi (rw w) .XZR TS 0, .csel .W64 (gpr r) (.reg (gpr r)) (.reg TD) .EQ] a b ∧ Keep (gpr r :: scr) a b ∧
      b.reg (gpr r) = (if (v == 0) = true then a.reg (gpr r)
        else (BitVec.ofNat w.bits (w.bits - 1) - v.clz).setWidth 64) ∧ b.fl.z = (v == 0) := by
  have n1 := gpr_ne r (x := TS) (by simp)
  have n2 := gpr_ne r (x := TD) (by simp)
  have n3 := gpr_ne r (x := T1) (by simp)
  refine ⟨_, steps_exec rfl (steps_exec rfl (steps_exec rfl (steps_exec rfl (steps_exec rfl (steps_one _ rfl))))), ?_, ?_⟩
  · exact (((((Keep.set _ _ _ (by simp)).trans (Keep.set _ _ _ (by simp))).trans (Keep.set _ _ _ (by simp))).trans
      (Keep.set _ _ _ (by simp))).trans (Keep.flags ..)).trans (Keep.set _ _ _ (by simp))
  subst hv
  generalize hx : a.reg l = x
  cases w
  · cases hw
  · cases hw
  · have e1 : (M.alu .orr .W32 TS .XZR (.reg l)).exec A a = a.set TS ((x.setWidth 32).setWidth 64) := by
      show a.set TS _ = _
      simp [Alu.eval, AState.gw, hx]
    have e2 (b : AState) : (M.clz .W32 TD (.reg TS)).exec A b = b.set TD (((b.reg TS).setWidth 32).clz.setWidth 64) := rfl
    have e3 (b : AState) : (M.movz T1 (BitVec.ofNat 16 (Width.W32.bits - 1)) 0).exec A b = b.set T1 31#64 := by
      rw [exec_movz]; exact congrArg _ (by decide)
    have e4 (b : AState) : (M.alu .sub .W32 TD (.reg T1) (.reg TD)).exec A b =
        b.set TD (((b.reg T1).setWidth 32 - (b.reg TD).setWidth 32).setWidth 64) := rfl
    have e5 (b : AState) : (M.subsi .W32 .XZR TS 0).exec A b =
        b.flags (subFl ((b.reg TS).setWidth 32) ((0#12).setWidth 32)) :=
      congrArg b.flags (arm_subs ((b.reg TS).setWidth 32) ((0#12).setWidth 32))
    have e6 (b : AState) : (M.csel .W64 (gpr r) (.reg (gpr r)) (.reg TD) .EQ).exec A b =
        b.set (gpr r) (((if b.fl.z then b.reg (gpr r) else b.reg TD).setWidth 64).setWidth 64) := by
      rw [exec_csel, BitVec.setWidth_eq, BitVec.setWidth_eq]; rfl
    simp only [rw, e1, e2, e3, e4, e5, e6, set_same, set_other _ _ (show TS ≠ TD by decide),
      set_other _ _ (show TS ≠ T1 by decide), set_other _ _ (show TD ≠ T1 by decide), flags_reg,
      flags_fl, set_other _ _ n1, set_other _ _ n2, set_other _ _ n3, set_fl]
    generalize a.reg (gpr r) = g
    show (((if (((x.setWidth 32).setWidth 64).setWidth 32 - (0#12).setWidth 32 == 0) = true then g else
      (((31#64).setWidth 32 - ((((x.setWidth 32).setWidth 64).setWidth 32).clz.setWidth 64).setWidth 32).setWidth 64)
      ).setWidth 64).setWidth 64) = (if (x.setWidth 32 == 0#32) = true then g else
        (BitVec.ofNat 32 31 - (x.setWidth 32).clz).setWidth 64) ∧
      (((x.setWidth 32).setWidth 64).setWidth 32 - (0#12).setWidth 32 == 0) = (x.setWidth 32 == 0#32)
    have h1 : ((x.setWidth 32).setWidth 64).setWidth 32 = x.setWidth 32 := by simp
    have h2 : ((x.setWidth 32).clz.setWidth 64).setWidth 32 = (x.setWidth 32).clz := by simp
    have h3 : x.setWidth 32 - (0#12).setWidth 32 = x.setWidth 32 := by simp
    rw [h1, h2, h3, BitVec.setWidth_eq, BitVec.setWidth_eq]
    exact ⟨rfl, rfl⟩
  · have e1 : (M.alu .orr .W64 TS .XZR (.reg l)).exec A a = a.set TS ((x.setWidth 64).setWidth 64) := by
      show a.set TS _ = _
      simp [Alu.eval, AState.gw, hx]
    have e2 (b : AState) : (M.clz .W64 TD (.reg TS)).exec A b = b.set TD (((b.reg TS).setWidth 64).clz.setWidth 64) := rfl
    have e3 (b : AState) : (M.movz T1 (BitVec.ofNat 16 (Width.W64.bits - 1)) 0).exec A b = b.set T1 63#64 := by
      rw [exec_movz]; exact congrArg _ (by decide)
    have e4 (b : AState) : (M.alu .sub .W64 TD (.reg T1) (.reg TD)).exec A b =
        b.set TD (((b.reg T1).setWidth 64 - (b.reg TD).setWidth 64).setWidth 64) := rfl
    have e5 (b : AState) : (M.subsi .W64 .XZR TS 0).exec A b =
        b.flags (subFl ((b.reg TS).setWidth 64) ((0#12).setWidth 64)) :=
      congrArg b.flags (arm_subs ((b.reg TS).setWidth 64) ((0#12).setWidth 64))
    have e6 (b : AState) : (M.csel .W64 (gpr r) (.reg (gpr r)) (.reg TD) .EQ).exec A b =
        b.set (gpr r) (((if b.fl.z then b.reg (gpr r) else b.reg TD).setWidth 64).setWidth 64) := by
      rw [exec_csel, BitVec.setWidth_eq, BitVec.setWidth_eq]; rfl
    simp only [rw, e1, e2, e3, e4, e5, e6, set_same, set_other _ _ (show TS ≠ TD by decide),
      set_other _ _ (show TS ≠ T1 by decide), set_other _ _ (show TD ≠ T1 by decide), flags_reg,
      flags_fl, set_other _ _ n1, set_other _ _ n2, set_other _ _ n3, set_fl]
    generalize a.reg (gpr r) = g
    show (((if (((x.setWidth 64).setWidth 64).setWidth 64 - (0#12).setWidth 64 == 0) = true then g else
      (((63#64).setWidth 64 - ((((x.setWidth 64).setWidth 64).setWidth 64).clz.setWidth 64).setWidth 64).setWidth 64)
      ).setWidth 64).setWidth 64) = (if (x.setWidth 64 == 0#64) = true then g else
        (BitVec.ofNat 64 63 - (x.setWidth 64).clz).setWidth 64) ∧
      (((x.setWidth 64).setWidth 64).setWidth 64 - (0#12).setWidth 64 == 0) = (x.setWidth 64 == 0#64)
    have h1 : ((x.setWidth 64).setWidth 64).setWidth 64 = x.setWidth 64 := by simp
    have h2 : ((x.setWidth 64).clz.setWidth 64).setWidth 64 = (x.setWidth 64).clz := by simp
    have h3 : x.setWidth 64 - (0#12).setWidth 64 = x.setWidth 64 := by simp
    rw [h1, h2, h3, BitVec.setWidth_eq, BitVec.setWidth_eq]
    exact ⟨rfl, rfl⟩

theorem bsr_sim {w : Width} {x : RegOrMem w} {r : Reg64} {f live : Live} {l : Loc} (hc : live.cf = false)
    (ho : live.of = false) (hsf : live.sf = false) (hw : isWide w = true) (h1 : fetch lab TS x = some l) {s : XData}
    {a : AState} (hr : Rel f s a) (hx : XRuns A lab Rd Wr (.bsr (.low r w) x) s) :
    Sim A lab Rd Wr live (.bsr (.low r w) x) (l.code ++ [.alu .orr (rw w) TS .XZR (.reg l.reg), .clz (rw w) TD (.reg TS),
      .movz T1 (BitVec.ofNat 16 (w.bits - 1)) 0, .alu .sub (rw w) TD (.reg T1) (.reg TD),
      .subsi (rw w) .XZR TS 0, .csel .W64 (gpr r) (.reg (gpr r)) (.reg TD) .EQ]) s a := by
  have hs := fetch_ok h1
  generalize hv : rmVal A s x = v
  have next : XNext A lab (.bsr (.low r w) x) s { (if (v == 0) = true then s
      else s.setReg (.low r w) (BitVec.ofNat w.bits (w.bits - 1) - v.clz)) with
      status := openSt ⟨false, v == 0, false, false⟩ false false } := by
    intro L hL Rd Wr Ex post p next jmp h
    simp only [Operation.interp, allP_rm hL hs, allP_undef, hv] at h
    exact h.2 (openSt ⟨false, v == 0, false, false⟩ false false)
  obtain ⟨L, hL, Ex, post, p, nx, jmp, hx⟩ := hx
  simp only [Operation.interp, allP_rm hL hs] at hx
  obtain ⟨a1, k1, k2, k3, k4, k5, _⟩ := fetch_steps (Wr := Wr) h1 (by decide) hr hx.1 (by simp)
  have hr1 := hr.keep (k3.mono (by simp)) k4
  rw [hv] at k2
  obtain ⟨b, i1, i2, i3, i4⟩ := bsr_code (A := A) (Rd := Rd) (Wr := Wr) w hw r l.reg k2
  have hk := (k3.mono (S' := gpr r :: scr) (by simp)).trans i2
  have hf : FRel live (openSt ⟨false, v == 0, false, false⟩ false false) b.fl :=
    ⟨fun h => by simp [hc] at h, fun _ => i4, fun h => by simp [hsf] at h, fun h => by simp [ho] at h⟩
  refine ⟨_, b, k1.append i1, ?_, next⟩
  by_cases h0 : (v == 0) = true
  · rw [if_pos h0] at i3 ⊢
    refine ⟨fun q => ?_, hk.mem.trans hr.mem, hf⟩
    by_cases hq : q = r
    · subst q; exact i3.trans (hr1.reg r)
    · refine (hk.reg _ ?_).trans (hr.reg q)
      have := gpr_scr q
      simp only [List.mem_cons, not_or] at this ⊢
      exact ⟨fun h => hq (gpr_inj.mp h), this⟩
  · rw [if_neg h0] at i3 ⊢
    exact rel_reg (A := A) hr hk hw i3 hf

/-! ## Division -/

theorem exec_adds (d : XReg) (n m : XRegOrXzr) (b : AState) :
    (M.adds .W64 (.reg d) n m).exec A b = (b.flags (addFl (b.get n) (b.get m))).set d (b.get n + b.get m) := by
  refine Eq.trans ?_ (congrArg (fun f => (b.flags f).set d _) (arm_adds _ _))
  show (b.flags _).set d _ = _
  simp only [AState.gw]
  rw [show (b.get n).setWidth RegWidth.W64.bits = b.get n from BitVec.setWidth_eq _,
    show (b.get m).setWidth RegWidth.W64.bits = b.get m from BitVec.setWidth_eq _]
  exact congrArg _ (BitVec.setWidth_eq _)

theorem exec_subs (d : XReg) (n m : XRegOrXzr) (b : AState) :
    (M.subs .W64 (.reg d) n m).exec A b = (b.flags (subFl (b.get n) (b.get m))).set d (b.get n - b.get m) := by
  refine Eq.trans ?_ (congrArg (fun f => (b.flags f).set d _) (arm_subs _ _))
  show (b.flags _).set d _ = _
  simp only [AState.gw]
  rw [show (b.get n).setWidth RegWidth.W64.bits = b.get n from BitVec.setWidth_eq _,
    show (b.get m).setWidth RegWidth.W64.bits = b.get m from BitVec.setWidth_eq _]
  exact congrArg _ (BitVec.setWidth_eq _)

theorem exec_adcs (d : XReg) (n m : XRegOrXzr) (b : AState) :
    (M.adcs .W64 (.reg d) n m).exec A b = (b.flags (adcFlags (b.get n) (b.get m) b.fl.c)).set d
      (b.get n + b.get m + BitVec.ofNat 64 b.fl.c.toNat) := by
  show (b.flags _).set d _ = _
  simp only [AState.gw]
  rw [show (b.get n).setWidth RegWidth.W64.bits = b.get n from BitVec.setWidth_eq _,
    show (b.get m).setWidth RegWidth.W64.bits = b.get m from BitVec.setWidth_eq _]
  exact congrArg _ (BitVec.setWidth_eq _)

theorem exec_cmpC (n m : XRegOrXzr) (b : AState) :
    (M.sbcs .W64 .XZR n m).exec A b = b.flags (sbcFlags (b.get n) (b.get m) b.fl.c) := by
  show b.flags _ = _
  simp only [AState.gw]
  rw [show (b.get n).setWidth RegWidth.W64.bits = b.get n from BitVec.setWidth_eq _,
    show (b.get m).setWidth RegWidth.W64.bits = b.get m from BitVec.setWidth_eq _]

theorem exec_csetn (d : XReg) (cc : Kraken.AArch64.CondCode) (b : AState) :
    (M.csetn d cc).exec A b = b.set d (if cc.interp b.fl then 0 else 1) := rfl

theorem b2n (c : Bool) : (BitVec.ofNat 64 c.toNat).toNat = if c = true then 1 else 0 := by cases c <;> rfl

/-- One step of the long division: the state `(hi, lo)` with `hi < b` becomes the next remainder and `lo` moved up by one
bit with the new quotient bit at its end. -/
theorem divStep_steps {b : XReg} (hb : b ≠ TS ∧ b ≠ TD ∧ b ≠ T1 ∧ b ≠ T2) {a : AState}
    (h : (a.reg TD).toNat < (a.reg b).toNat) :
    ∃ a', Steps A Rd Wr (divStep (.reg b)) a a' ∧ Keep [TS, TD, T1, T2] a a' ∧
      (a'.reg TD).toNat < (a.reg b).toNat ∧ ∃ q : Nat, q ≤ 1 ∧
      2 * (a.reg TD).toNat + (a.reg TS).toNat / 2 ^ 63 = q * (a.reg b).toNat + (a'.reg TD).toNat ∧
      (a'.reg TS).toNat = 2 * (a.reg TS).toNat % 2 ^ 64 + q := by
  refine ⟨_, steps_exec rfl (steps_exec rfl (steps_exec rfl (steps_exec rfl (steps_exec rfl (steps_exec rfl
    (steps_one _ rfl)))))), ?_⟩
  simp only [exec_adds, exec_adcs, exec_csetn, exec_subs, exec_cmpC, exec_csel, get_reg, get_xzr, set_same, flags_reg,
    flags_fl, set_fl, set_other _ _ hb.1, set_other _ _ hb.2.1, set_other _ _ hb.2.2.1,
    set_other _ _ (show TS ≠ TD by decide), set_other _ _ (show TS ≠ T1 by decide), set_other _ _ (show TS ≠ T2 by decide),
    set_other _ _ (show TD ≠ TS by decide), set_other _ _ (show TD ≠ T1 by decide), set_other _ _ (show TD ≠ T2 by decide),
    set_other _ _ (show T1 ≠ T2 by decide), Kraken.AArch64.CondCode.interp, addFl, subFl, adcFlags, sbcFlags]
  constructor
  · exact ((((((Keep.flags ..).trans (Keep.set _ _ _ (by simp))).trans ((Keep.flags ..).trans (Keep.set _ _ _ (by simp)))).trans
      (Keep.set _ _ _ (by simp))).trans ((Keep.flags ..).trans (Keep.set _ _ _ (by simp)))).trans
      ((Keep.flags ..).trans (Keep.set _ _ _ (by simp)))).trans ((Keep.flags ..).trans (Keep.set _ _ _ (by simp)))
  generalize a.reg b = y at h ⊢
  generalize a.reg TD = hi at h ⊢
  generalize a.reg TS = lo at h ⊢
  have hc : (lo.uaddOverflow lo).toNat = lo.toNat / 2 ^ 63 := by
    have := lo.isLt
    simp only [BitVec.uaddOverflow]
    by_cases h : 2 ^ 64 ≤ lo.toNat + lo.toNat
    · rw [decide_eq_true (by simpa using h)]; simp; omega
    · rw [decide_eq_false (by simpa using h)]; simp; omega
  have hl := lo.isLt
  have hh := hi.isLt
  have hy := y.isLt
  have h2 : (hi + hi + BitVec.ofNat 64 (lo.uaddOverflow lo).toNat).toNat =
      (2 * hi.toNat + lo.toNat / 2 ^ 63) % 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, hc]; omega
  rw [hc]
  rw [hc] at h2
  generalize hi + hi + BitVec.ofNat 64 (lo.toNat / 2 ^ 63) = r at h2 ⊢
  have hr := r.isLt
  have hs : (r - y).toNat = (2 ^ 64 - y.toNat + r.toNat) % 2 ^ 64 := BitVec.toNat_sub ..
  have hll : (lo + lo).toNat = 2 * lo.toNat % 2 ^ 64 := by rw [BitVec.toNat_add]; omega
  have key : (decide (BitVec.toNat (0 : BitVec 64) + (!!r.ult y).toNat ≤
      (if (!decide (2 ^ 64 ≤ hi.toNat + hi.toNat + lo.toNat / 2 ^ 63)) = true then (0 : BitVec 64) else 1).toNat)) =
      decide (y.toNat ≤ 2 * hi.toNat + lo.toNat / 2 ^ 63) := by
    rw [Bool.not_not, decide_eq_decide]
    by_cases k1 : 2 ^ 64 ≤ hi.toNat + hi.toNat + lo.toNat / 2 ^ 63 <;> by_cases k2 : r.toNat < y.toNat <;>
      simp only [k1, BitVec.ult, k2, decide_true, decide_false, Bool.not_true, Bool.not_false, if_true, if_false,
        Bool.false_eq_true, Bool.toNat_true, Bool.toNat_false] <;> simp <;> omega
  have fin : ∀ z : Bool, z = decide (y.toNat ≤ 2 * hi.toNat + lo.toNat / 2 ^ 63) →
      (if z = true then r - y else r).toNat < y.toNat ∧ ∃ q, q ≤ 1 ∧
        2 * hi.toNat + lo.toNat / 2 ^ 63 = q * y.toNat + (if z = true then r - y else r).toNat ∧
        (lo + lo + 0 + BitVec.ofNat 64 z.toNat).toNat = 2 * lo.toNat % 2 ^ 64 + q := by
    intro z key
    by_cases k : y.toNat ≤ 2 * hi.toNat + lo.toNat / 2 ^ 63
    · rw [decide_eq_true k] at key
      subst key
      rw [if_pos rfl]
      refine ⟨by omega, 1, by omega, by omega, ?_⟩
      show (lo + lo + 0#64 + 1#64).toNat = _
      rw [BitVec.add_zero, BitVec.toNat_add, hll]
      simp; omega
    · rw [decide_eq_false k] at key
      subst key
      rw [if_neg (by simp)]
      refine ⟨by omega, 0, by omega, by omega, ?_⟩
      show (lo + lo + 0#64 + 0#64).toNat = _
      rw [BitVec.add_zero, BitVec.add_zero, hll]
      omega
  exact fin _ key

theorem mod_two_mul (r Q q : Nat) (hQ : 0 < Q) (hq : q ≤ 1) : (2 * r + q) % (2 * Q) = 2 * (r % Q) + q := by
  have h := Nat.div_add_mod r Q
  have h1 := Nat.mod_lt r hQ
  have e : 2 * r + q = 2 * Q * (r / Q) + (2 * (r % Q) + q) := by rw [Nat.mul_assoc]; omega
  rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

theorem div_nums (n : Nat) (hn : n + 1 ≤ 64) {s q1 q2 d d1 d2 s1 s2 y : Nat} (i4 : q1 ≤ 1)
    (i5 : 2 * d + s / 2 ^ 63 = q1 * y + d1) (i6 : s1 = 2 * s % 2 ^ 64 + q1) (j4 : q2 < 2 ^ n)
    (j5 : 2 ^ n * d1 + s1 / 2 ^ (64 - n) = q2 * y + d2) (j6 : s2 = 2 ^ n * s1 % 2 ^ 64 + q2) :
    q1 * 2 ^ n + q2 < 2 ^ (n + 1) ∧
    2 ^ (n + 1) * d + s / 2 ^ (64 - (n + 1)) = (q1 * 2 ^ n + q2) * y + d2 ∧
    s2 = 2 ^ (n + 1) * s % 2 ^ 64 + (q1 * 2 ^ n + q2) := by
  have hPQ : 2 ^ n * 2 ^ (64 - (n + 1)) = 2 ^ 63 := by rw [← Nat.pow_add]; congr 1; omega
  have hQ : 2 ^ (64 - n) = 2 * 2 ^ (64 - (n + 1)) := by rw [← Nat.pow_succ']; congr 1; omega
  have hQ0 : 0 < 2 ^ (64 - (n + 1)) := Nat.two_pow_pos _
  have hP0 : 0 < 2 ^ n := Nat.two_pow_pos _
  rw [hQ] at j5
  rw [Nat.pow_succ']
  generalize 2 ^ (64 - (n + 1)) = Q at *
  generalize 2 ^ n = P at *
  have e64 : 2 ^ 64 = 2 * (P * Q) := by rw [hPQ]
  have hs := Nat.div_add_mod s (2 ^ 63)
  have e1 : 2 * s % 2 ^ 64 = 2 * (s % 2 ^ 63) := by omega
  rw [e1] at i6
  generalize s / 2 ^ 63 = c at *
  generalize s % 2 ^ 63 = r at *
  subst i6 j6
  have a1 : s / Q = P * c + r / Q := by
    rw [← hs, ← hPQ, Nat.mul_comm P Q, Nat.mul_assoc, Nat.mul_add_div hQ0]
  have a2 : (2 * r + q1) / (2 * Q) = r / Q := by rw [← Nat.div_div_eq_div_mul]; congr 1; omega
  rw [a2] at j5
  refine ⟨?_, ?_, ?_⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp i4 with h | h <;> subst h <;> omega
  · rw [a1, Nat.add_mul, Nat.add_assoc _ (q2 * y), ← j5]
    have := congrArg (P * ·) i5
    simp only [Nat.mul_add] at this
    have e2 : q1 * P * y = P * (q1 * y) := by rw [Nat.mul_comm q1 P, Nat.mul_assoc]
    have e3 : 2 * P * d = P * (2 * d) := by rw [Nat.mul_comm 2 P, Nat.mul_assoc]
    omega
  · have b1 : 2 * P * s % 2 ^ 64 = P * (2 * (r % Q)) := by
      have e : 2 * P * s = 2 * (P * Q) * (P * c) + P * (2 * r + 0) := by
        have a : 2 * P * (P * Q * c) = 2 * (P * Q) * (P * c) := by ac_rfl
        have b : 2 * P * r = P * (2 * r + 0) := by rw [Nat.add_zero]; ac_rfl
        rw [← hs, ← hPQ, Nat.mul_add, a, b]
      rw [e, e64, Nat.mul_add_mod, show 2 * (P * Q) = P * (2 * Q) by ac_rfl, Nat.mul_mod_mul_left,
        mod_two_mul _ _ _ hQ0 (by omega), Nat.add_zero]
    have b2 : P * (2 * r + q1) % 2 ^ 64 = P * (2 * (r % Q)) + P * q1 := by
      rw [e64, show 2 * (P * Q) = P * (2 * Q) by ac_rfl, Nat.mul_mod_mul_left, mod_two_mul _ _ _ hQ0 i4, Nat.mul_add]
    rw [b1, b2, Nat.mul_comm q1 P]; omega

/-- `n` steps. -/
theorem divSteps_steps {b : XReg} (hb : b ≠ TS ∧ b ≠ TD ∧ b ≠ T1 ∧ b ≠ T2) (n : Nat) (hn : n ≤ 64) {a : AState}
    (h : (a.reg TD).toNat < (a.reg b).toNat) :
    ∃ a', Steps A Rd Wr (divSteps (.reg b) n) a a' ∧ Keep [TS, TD, T1, T2] a a' ∧
      (a'.reg TD).toNat < (a.reg b).toNat ∧ ∃ q : Nat, q < 2 ^ n ∧
      2 ^ n * (a.reg TD).toNat + (a.reg TS).toNat / 2 ^ (64 - n) = q * (a.reg b).toNat + (a'.reg TD).toNat ∧
      (a'.reg TS).toNat = 2 ^ n * (a.reg TS).toNat % 2 ^ 64 + q := by
  induction n generalizing a with
  | zero =>
    have := (a.reg TS).isLt
    exact ⟨a, rfl, Keep.refl .., h, 0, by simp, by simp; omega, by simp; omega⟩
  | succ n ih =>
    obtain ⟨a1, i1, i2, i3, q1, i4, i5, i6⟩ := divStep_steps (A := A) (Rd := Rd) (Wr := Wr) hb h
    have eb : a1.reg b = a.reg b := i2.reg _ (by simpa using hb)
    obtain ⟨a2, j1, j2, j3, q2, j4, j5, j6⟩ := ih (by omega) (a := a1) (by rw [eb]; exact i3)
    rw [eb] at j3 j5
    exact ⟨a2, i1.append j1, i2.trans j2, j3, q1 * 2 ^ n + q2, div_nums n hn i4 i5 i6 j4 j5 j6⟩

theorem div64_code {b : XReg} (hb : b ≠ TS ∧ b ≠ TD ∧ b ≠ T1 ∧ b ≠ T2) {a : AState}
    (h : (a.reg (gpr .rdx)).toNat < (a.reg b).toNat) {c} (hc : divCode .W64 (.reg b) = some c) :
    let n := (a.reg (gpr .rdx)).toNat * 2 ^ 64 + (a.reg (gpr .rax)).toNat
    ∃ a', Steps A Rd Wr c a a' ∧ Keep (gpr .rax :: gpr .rdx :: scr) a a' ∧
      a'.reg (gpr .rax) = BitVec.ofNat 64 (n / (a.reg b).toNat) ∧
      a'.reg (gpr .rdx) = BitVec.ofNat 64 (n % (a.reg b).toNat) := by
  intro n
  cases hc
  have mv (d n : XReg) (a : AState) : (M.alu .orr .W64 d .XZR (.reg n)).exec A a = a.set d (a.reg n) := by
    show a.set d _ = _
    simp [Alu.eval, AState.gw]
  let a1 := (a.set TS (a.reg (gpr .rax))).set TD (a.reg (gpr .rdx))
  have s1 : Steps A Rd Wr [.alu .orr .W64 TS .XZR (.reg (gpr .rax)), .alu .orr .W64 TD .XZR (.reg (gpr .rdx))] a a1 := by
    refine steps_exec rfl ?_
    rw [mv]
    refine ⟨_, rfl, ?_⟩
    show a1 = (M.alu .orr .W64 TD .XZR (.reg (gpr .rdx))).exec A _
    rw [mv, set_other _ _ (by decide)]
  have r1 : a1.reg b = a.reg b := by rw [set_other _ _ hb.2.1, set_other _ _ hb.1]
  have r2 : a1.reg TD = a.reg (gpr .rdx) := set_same ..
  have r3 : a1.reg TS = a.reg (gpr .rax) := by rw [set_other _ _ (by decide), set_same]
  obtain ⟨a2, i1, i2, i3, q, i4, i5, i6⟩ := divSteps_steps (A := A) (Rd := Rd) (Wr := Wr) hb 64 (by omega) (a := a1)
    (by rw [r1, r2]; exact h)
  rw [r1] at i3 i5
  rw [r2, r3] at i5
  have hq : (a2.reg TS).toNat = q := by rw [i6]; omega
  have hd := (Nat.div_mod_unique (Nat.zero_lt_of_lt i3)).mpr
    ⟨show (a2.reg TD).toNat + (a.reg b).toNat * q = n by
      show _ = (a.reg (gpr .rdx)).toNat * 2 ^ 64 + (a.reg (gpr .rax)).toNat
      rw [Nat.mul_comm (a.reg b).toNat q]
      simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one] at i5
      omega, i3⟩
  refine ⟨_, (s1.append i1).append (steps_exec rfl (steps_one _ rfl)), ?_, ?_, ?_⟩
  · refine (((Keep.set _ _ _ (by simp)).trans (Keep.set _ _ _ (by simp))).trans (i2.mono (by simp))).trans ?_
    exact (Keep.set _ _ _ (by simp)).trans (Keep.set _ _ _ (by simp))
  · rw [mv, mv, set_other _ _ (by decide), set_same, hd.1, ← hq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [mv, mv, set_same, set_other _ _ (by decide), hd.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem div32_code {b : XReg} (hb : b ≠ TS ∧ b ≠ TD ∧ b ≠ T1 ∧ b ≠ T2) {a : AState}
    (h0 : ((a.reg b).setWidth 32).toNat ≠ 0) {c} (hc : divCode .W32 (.reg b) = some c) :
    let n := ((a.reg (gpr .rdx)).setWidth 32).toNat * 2 ^ 32 + ((a.reg (gpr .rax)).setWidth 32).toNat
    ∃ a', Steps A Rd Wr c a a' ∧ Keep (gpr .rax :: gpr .rdx :: scr) a a' ∧
      a'.reg (gpr .rax) = (BitVec.ofNat 32 (n / ((a.reg b).setWidth 32).toNat)).setWidth 64 ∧
      a'.reg (gpr .rdx) = (BitVec.ofNat 32 (n % ((a.reg b).setWidth 32).toNat)).setWidth 64 := by
  intro n
  cases hc
  have mv (d n : XReg) (a : AState) :
      (M.alu .orr .W32 d .XZR (.reg n)).exec A a = a.set d (((a.reg n).setWidth 32).setWidth 64) := by
    show a.set d _ = _
    simp [Alu.eval, AState.gw]
  have e1 (a : AState) : (M.lsli .W64 TS (.reg (gpr .rdx)) 32).exec A a = a.set TS ((a.reg (gpr .rdx)) <<< 32) := by
    show a.set TS _ = _
    simp [AState.gw]
    rfl
  have e2 (a : AState) : (M.alu .orr .W64 TS (.reg TS) (.reg TD)).exec A a = a.set TS (a.reg TS ||| a.reg TD) := by
    show a.set TS _ = _
    simp [Alu.eval, AState.gw]
  have e3 (a : AState) : (M.alu .udiv .W64 T1 (.reg TS) (.reg TD)).exec A a = a.set T1 (a.reg TS / a.reg TD) := by
    show a.set T1 _ = _
    simp [Alu.eval, AState.gw]
  have e4 (a : AState) : (M.msub .W32 (gpr .rdx) (.reg T1) (.reg TD) (.reg TS)).exec A a =
      a.set (gpr .rdx) (((a.reg TS).setWidth 32 - (a.reg T1).setWidth 32 * (a.reg TD).setWidth 32).setWidth 64) := rfl
  refine ⟨_, steps_exec rfl (steps_exec rfl (steps_exec rfl (steps_exec rfl (steps_exec rfl (steps_exec rfl
    (steps_one _ rfl)))))), ?_, ?_⟩
  · exact (((((Keep.set _ _ _ (by simp)).trans (Keep.set _ _ _ (by simp))).trans (Keep.set _ _ _ (by simp))).trans
      (Keep.set _ _ _ (by simp))).trans (Keep.set _ _ _ (by simp))).trans
      ((Keep.set _ _ _ (by simp)).trans (Keep.set _ _ _ (by simp)))
  simp only [mv, e1, e2, e3, e4, set_same, set_other _ _ hb.1, set_other _ _ hb.2.1, set_other _ _ hb.2.2.1,
    set_other _ _ (show TS ≠ TD by decide), set_other _ _ (show TS ≠ T1 by decide), 
    set_other _ _ (show TD ≠ TS by decide), set_other _ _ (show TD ≠ T1 by decide),
    set_other _ _ (show gpr .rax ≠ TS by decide), set_other _ _ (show T1 ≠ gpr .rdx by decide),
    set_other _ _ (show gpr .rdx ≠ gpr .rax by decide)]
  have hn : (a.reg (gpr .rdx) <<< 32 ||| ((a.reg (gpr .rax)).setWidth 32).setWidth 64).toNat = n := by
    show _ = ((a.reg (gpr .rdx)).setWidth 32).toNat * 2 ^ 32 + ((a.reg (gpr .rax)).setWidth 32).toNat
    generalize a.reg (gpr .rdx) = x
    generalize a.reg (gpr .rax) = y
    have : x <<< 32 ||| (y.setWidth 32).setWidth 64 = x.setWidth 32 ++ y.setWidth 32 := by bv_decide
    rw [this, BitVec.toNat_append, Nat.shiftLeft_eq, Nat.or_comm, ← Nat.shiftLeft_eq, Nat.or_comm,
      Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _)]
  generalize a.reg (gpr .rdx) <<< 32 ||| ((a.reg (gpr .rax)).setWidth 32).setWidth 64 = u at hn ⊢
  generalize (a.reg b).setWidth 32 = y at h0 ⊢
  have hd := Nat.div_add_mod n y.toNat
  generalize hq : n / y.toNat = q at *
  have hr := Nat.mod_lt n (Nat.pos_of_ne_zero h0)
  generalize n % y.toNat = r at *
  have h1 : u / y.setWidth 64 = BitVec.ofNat 64 q := by
    apply BitVec.eq_of_toNat_eq
    have := y.isLt
    have hu := u.isLt
    rw [BitVec.toNat_udiv, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hn, Nat.mod_eq_of_lt (by omega), hq, Nat.mod_eq_of_lt]
    rw [← hq]; exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) (by omega)
  rw [h1]
  refine ⟨congrArg (BitVec.setWidth 64) (by simp), congrArg (BitVec.setWidth 64) ?_⟩
  have hu : u = BitVec.ofNat 64 n := by rw [← hn]; simp
  have k1 (m : Nat) : (BitVec.ofNat 64 m).setWidth 32 = BitVec.ofNat 32 m := by simp
  have k2 : (y.setWidth 64).setWidth 32 = y := by simp
  show (u.setWidth 32 - (BitVec.ofNat 64 q).setWidth 32 * (y.setWidth 64).setWidth 32 : BitVec 32) = BitVec.ofNat 32 r
  rw [hu, ← hd, k1, k1, k2, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.mul_comm,
    BitVec.add_comm, BitVec.add_sub_cancel]

theorem setw32 (s : XData) (q : Reg64) (v : BitVec Width.W32.bits) :
    (s.setReg (.low q .W32) v) = { s with regs := s.regs.set64 q (v.setWidth 64) } := by rfl

theorem setw64 (s : XData) (q : Reg64) (v : BitVec 64) :
    (s.setReg (.low q .W64) v) = { s with regs := s.regs.set64 q (v.setWidth 64) } := by
  rw [BitVec.setWidth_eq]; rfl

/-- The number that `div` divides. -/
def dvd (s : XData) (w : Width) : Nat :=
  (s.regs.get (.low .rdx w)).toNat * 2 ^ w.bits + (s.regs.get (.low .rax w)).toNat

theorem div_next [Labels] {Rd Wr Ex post} {w : Width} (hw : isWide w = true) {r : Reg64} {s : XData} {p nx jmp}
    (h : AllP Rd Wr Ex post (Operation.interp (.div (.reg (.low r w))) p s nx jmp)) :
    (s.regs.get (.low r w)).toNat ≠ 0 ∧ dvd s w / (s.regs.get (.low r w)).toNat < 2 ^ w.bits ∧
    ∀ st, AllP Rd Wr Ex post (nx { s with
      regs := (s.regs.set64 .rax ((BitVec.ofNat w.bits (dvd s w / (s.regs.get (.low r w)).toNat)).setWidth 64)).set64 .rdx
        ((BitVec.ofNat w.bits (dvd s w % (s.regs.get (.low r w)).toNat)).setWidth 64), status := st }) := by
  have e : ∀ K, RegOrMem.interp (w := w) (.reg (.low r w)) s p K = K (s.regs.get (.low r w)) s := fun K => rfl
  simp only [Operation.interp] at h
  rw [e] at h
  have e0 (v : w.type) : v.toNat = 0 → v = 0 := fun e => BitVec.eq_of_toNat_eq (by simpa using e)
  have e0 := e0 (s.regs.get (.low r w))
  cases w
  · cases hw
  · cases hw
  · have hn : dvd s .W32 = (s.regs.get (.low .rdx .W32)).toNat * 2 ^ Width.W32.bits + (s.regs.get (.low .rax .W32)).toNat := rfl
    simp only at h
    rw [← hn] at h
    generalize dvd s .W32 = n at *
    generalize (s.regs.get (.low r .W32)) = y at *
    generalize n / y.toNat = q at *
    generalize n % y.toNat = m at *
    clear hn e
    split at h
    · exact h.elim
    rename_i h1
    simp only [Bool.or_eq_true, not_or, beq_iff_eq, bne_iff_ne, ne_eq, Decidable.not_not] at h1
    refine ⟨fun h => h1.1 (e0 h), ?_, fun st => ?_⟩
    · have := (BitVec.ofNat Width.W32.bits q).isLt; rw [h1.2] at this; exact this
    have h := h st
    simp only [setw32] at h
    exact h
  · have hn : dvd s .W64 = (s.regs.get (.low .rdx .W64)).toNat * 2 ^ Width.W64.bits + (s.regs.get (.low .rax .W64)).toNat := rfl
    simp only at h
    rw [← hn] at h
    generalize dvd s .W64 = n at *
    generalize (s.regs.get (.low r .W64)) = y at *
    generalize n / y.toNat = q at *
    generalize n % y.toNat = m at *
    clear hn e
    split at h
    · exact h.elim
    rename_i h1
    simp only [Bool.or_eq_true, not_or, beq_iff_eq, bne_iff_ne, ne_eq, Decidable.not_not] at h1
    refine ⟨fun h => h1.1 (e0 h), ?_, fun st => ?_⟩
    · have := (BitVec.ofNat Width.W64.bits q).isLt; rw [h1.2] at this; exact this
    have h := h st
    simp only [setw64] at h
    exact h

theorem div_sim {lab : String → Bool} {A : String → Int64} {Rd Wr : Nat → Prop} {w : Width} {r : Reg64} {f live : Live} {c}
    (hl : live = .none) (hc : divCode w (.reg (gpr r)) = some c)
    {s : XData} {a : AState} (hr : Rel f s a) (hx : XRuns A lab Rd Wr (.div (.reg (.low r w))) s) :
    Sim A lab Rd Wr live (.div (.reg (.low r w))) c s a := by
  have hb : gpr r ≠ TS ∧ gpr r ≠ TD ∧ gpr r ≠ T1 ∧ gpr r ≠ T2 :=
    ⟨gpr_ne r (by simp), gpr_ne r (by simp), gpr_ne r (by simp), gpr_ne r (by simp)⟩
  have hw : isWide w = true := by cases w <;> first | rfl | cases hc
  obtain ⟨L, hL, Ex, post, p, nx, jmp, hx⟩ := hx
  obtain ⟨h0, h1, _⟩ := div_next hw hx
  have fin : ∃ b, Steps A Rd Wr c a b ∧ Keep (gpr .rax :: gpr .rdx :: scr) a b ∧
      b.reg (gpr .rax) = (BitVec.ofNat w.bits (dvd s w / (s.regs.get (.low r w)).toNat)).setWidth 64 ∧
      b.reg (gpr .rdx) = (BitVec.ofNat w.bits (dvd s w % (s.regs.get (.low r w)).toNat)).setWidth 64 := by
    have g (q : Reg64) : (a.reg (gpr q)).setWidth w.bits = s.regs.get (.low q w) := hr.get q w
    cases w
    · cases hw
    · cases hw
    · have := div32_code (A := A) (Rd := Rd) (Wr := Wr) hb (a := a) (by rw [show (a.reg (gpr r)).setWidth 32 = _ from g r]; exact h0) hc
      rw [show (a.reg (gpr r)).setWidth 32 = _ from g r, show (a.reg (gpr .rdx)).setWidth 32 = _ from g .rdx,
        show (a.reg (gpr .rax)).setWidth 32 = _ from g .rax] at this
      exact this
    · have g (q : Reg64) : a.reg (gpr q) = s.regs.get (.low q .W64) := (BitVec.setWidth_eq _).symm.trans (g q)
      have := div64_code (A := A) (Rd := Rd) (Wr := Wr) hb (a := a) (by
        rw [g, g]
        rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero h0)] at h1
        unfold dvd at h1
        generalize (s.regs.get (.low r .W64)).toNat = y at *
        generalize (s.regs.get (.low .rdx .W64)).toNat = d at *
        generalize (s.regs.get (.low .rax .W64)).toNat = e at *
        have h1 : d * 2 ^ 64 + e < 2 ^ 64 * y := h1
        omega) hc
      rw [g, g, g] at this
      obtain ⟨b, i1, i2, i3, i4⟩ := this
      refine ⟨b, i1, i2, i3.trans (BitVec.setWidth_eq _).symm, i4.trans (BitVec.setWidth_eq _).symm⟩
  obtain ⟨b, i1, i2, i3, i4⟩ := fin
  exact ⟨_, b, i1, reg_rel2 hr (r := .rax) (q := .rdx) (by decide) i2 i3 i4 (live_none hl s.status _),
    fun hL Rd Wr Ex post p nx jmp hx => (div_next hw hx).2.2 _⟩

end X86Arm
