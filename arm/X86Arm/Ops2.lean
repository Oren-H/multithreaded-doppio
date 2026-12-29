import X86Arm.Ops

/-!
# More instructions: `inc` and `dec` with a live carry, `neg`, `not`, shifts
-/

namespace X86Arm

open Kraken (Labels label!)
open Kraken.AArch64 (XReg XRegOrXzr RegWidth MemWidth)
open Kraken.X64 (Reg64 Reg Width AddrExpr RegOrMem Operand Operation Effects undefined ShiftCountExpr)

attribute [local instance] addr64

variable {A : String → Int64} {lab : String → Bool} {Rd Wr : Nat → Prop}

theorem incC_sim {d : RegOrMem .W64} {f live : Live} {c} (hf : f.cf = true)
    (h : unary lab d (stepKeepC .add live) = some c) {s : XData} {a : AState} (hr : Rel f s a)
    (hx : XRuns A lab Rd Wr (.inc d) s) : Sim A lab Rd Wr live (.inc d) c s a := by
  refine unary_sim h hr hx (inc_un (unary_ok h) s) fun k r b hk hb ho hv => ?_
  have hv : (b.reg r).setWidth 64 = rmVal A s d := hv
  rw [BitVec.setWidth_eq] at hv
  rw [← hv]
  exact stepKeepC_comp (.inl rfl) hf (resReg_ne d).1 hk hb ho rfl rfl rfl

theorem decC_sim {d : RegOrMem .W64} {f live : Live} {c} (hf : f.cf = true)
    (h : unary lab d (stepKeepC .sub live) = some c) {s : XData} {a : AState} (hr : Rel f s a)
    (hx : XRuns A lab Rd Wr (.dec d) s) : Sim A lab Rd Wr live (.dec d) c s a := by
  refine unary_sim h hr hx (dec_un (unary_ok h) s) fun k r b hk hb ho hv => ?_
  have hv : (b.reg r).setWidth 64 = rmVal A s d := hv
  rw [BitVec.setWidth_eq] at hv
  rw [← hv]
  exact stepKeepC_comp (.inr rfl) hf (resReg_ne d).1 hk hb ho rfl rfl rfl

def negSt {n : Nat} (b : BitVec n) : Kraken.X64.StatusFlags :=
  .from_result (-b) { cf := b != 0, af := (b.take 4) != 0, of := (-b).signed != - b.signed }

theorem neg_sim {w : Width} {d : RegOrMem w} {f live : Live} {c} (hw : isWide w = true)
    (h : unary lab d (fun x a => some [.subs (rw w) (.reg x) .XZR a]) = some c)
    {s : XData} {a : AState} (hr : Rel f s a) (hx : XRuns A lab Rd Wr (.neg d) s) :
    Sim A lab Rd Wr live (.neg d) c s a := by
  have hd := unary_ok h
  have hu : Un A lab (.neg d) d s (-(rmVal A s d)) (negSt (rmVal A s d)) := by
    intro L hL Rd Wr Ex post p next jmp h
    simp only [Operation.interp, allP_rm hL hd, allP_set hL hd, rmWr_status] at h
    exact h
  refine unary_sim h hr hx hu fun k r b hk hb ho hv => ?_
  cases hk
  rw [← hv]
  refine .wide hw (steps_one _ rfl) ?_ ((Keep.flags ..).trans (Keep.set _ _ _ (by simp))) ?_
  · refine (set_same ..).trans ?_
    cases w
    · cases hw
    · cases hw
    · exact congrArg (BitVec.setWidth 64) (BitVec.zero_sub (x := (b.reg r).setWidth 32))
    · exact congrArg (BitVec.setWidth 64) (BitVec.zero_sub (x := (b.reg r).setWidth 64))
  · have hfl : ((M.subs (rw w) (.reg (resReg d)) .XZR (.reg r)).exec A b).fl =
        subFl 0 ((b.reg r).setWidth w.bits) := by
      refine Eq.trans ?_ (arm_subs 0 ((b.reg r).setWidth w.bits))
      cases w <;> first
        | (cases hw; done)
        | (show Kraken.AArch64.StatusFlags.subs _ _ _ = _
           simp only [AState.gw, get_reg, get_xzr]; rfl)
    rw [hfl]
    generalize (b.reg r).setWidth w.bits = x
    refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
    · show (!(0#w.bits).ult x) = !(x != 0#w.bits)
      congr 1
      rw [Bool.eq_iff_iff]
      simp [BitVec.ult, BitVec.toNat_eq]; omega
    · show (0#w.bits - x == 0) = (-x == 0); rw [BitVec.zero_sub]
    · show (0#w.bits - x).msb = (-x).msb; rw [BitVec.zero_sub]
    · show (0#w.bits).ssubOverflow x = ((-x).signed != -x.signed)
      rw [← sub_signed, BitVec.zero_sub]
      simp [BitVec.signed]

theorem not_sim {w : Width} {d : RegOrMem w} {f live : Live} {c} (hl : live.sub f = true)
    (h : unary lab d (fun x a => some (loadImm T1 (-1) ++ [.alu .eor (rw w) x a (.reg T1)])) = some c)
    {s : XData} {a : AState} (hr : Rel f s a) (hx : XRuns A lab Rd Wr (.not d) s) :
    Sim A lab Rd Wr live (.not d) c s a := by
  have hd := unary_ok h
  have hu : Un A lab (.not d) d s (~~~(rmVal A s d)) s.status := by
    intro L hL Rd Wr Ex post p next jmp h
    simp only [Operation.interp, allP_rm hL hd, allP_set hL hd] at h
    exact h
  refine unary_sim h hr hx hu fun k r b hk hb ho hv => ?_
  cases hk
  have h1 : (b.set T1 (-1)).reg r = b.reg r := set_other _ _ (by simpa using ho.1)
  refine ⟨_, (loadImm_steps T1 _ b).append (steps_one _ rfl), ?_,
    (Keep.set _ _ _ (by simp)).trans (Keep.set _ _ _ (by simp)), hb.fl.sub hl⟩
  have := alu_res (A := A) .xor w (resReg d) (b := .reg r) (x := .reg T1) (a := b.set T1 (-1)) (u := rmVal A s d)
    (v := (-1#64).setWidth w.bits) ((congrArg _ h1).trans hv) (by rw [get_reg, set_same]; rfl)
  have e : ~~~(rmVal A s d) = Bin.val .xor (rmVal A s d) ((-1#64).setWidth w.bits) := by
    rw [show ((-1#64).setWidth w.bits) = BitVec.allOnes w.bits by cases w <;> decide]
    exact (BitVec.xor_allOnes (x := rmVal A s d)).symm
  rw [e]; exact this

/-! ## Shifts -/

/-- The masked shift count. -/
def cnt (s : XData) (w : Width) : ShiftCountExpr → Nat
  | .cl => ((s.regs.get64 .rcx).take 8).toNat &&& (match w with | .W64 => 0x3f | _ => 0x1f)
  | .imm8 (.int64 v) => (v.toBitVec.take 8).toNat &&& (match w with | .W64 => 0x3f | _ => 0x1f)
  | _ => 0

def CntOk : ShiftCountExpr → Prop
  | .cl => True
  | .imm8 (.int64 _) => True
  | _ => False

theorem cnt_eq [Labels] {c : ShiftCountExpr} (hc : CntOk c) (s : XData) (p : Std.Rco Int64) (w : Width) :
    c.interpMasked s p w = cnt s w c := by
  match c, hc with
  | .cl, _ => cases w <;> rfl
  | .imm8 (.int64 v), _ => cases w <;> rfl

def Sh.val : Sh → {n : Nat} → BitVec n → Nat → BitVec n
  | .shl, _, x, k => x <<< k
  | .shr, _, x, k => x >>> k
  | .sar, _, x, k => x.sshiftRight k

def Sh.op (o : Sh) {w : Width} (d : RegOrMem w) (c : ShiftCountExpr) : XOp w :=
  match o with | .shl => .shl d c | .shr => .shr d c | .sar => .sar d c

/-- The flags after a shift, with `false` for those that are open. -/
def Sh.st (o : Sh) {n : Nat} (a : BitVec n) (k : Nat) (old : Kraken.X64.StatusFlags) : Kraken.X64.StatusFlags :=
  if k = 0 then old else
  let v := o.val a k
  match o with
  | .shl => .from_result v { cf := if k < n then (a <<< (k - 1)).msb else false, af := false, of := if k == 1 then v.msb != a.msb else false }
  | .shr => .from_result v { cf := if k < n then a.getLsbD (k - 1) else false, af := false, of := if k == 1 then a.msb else false }
  | .sar => .from_result v { cf := (a.sshiftRight (k - 1)).getLsbD 0, af := false, of := false }

theorem shift_un (o : Sh) {w : Width} {d : RegOrMem w} {c : ShiftCountExpr} (hd : RmOk lab d) (hc : CntOk c) (s : XData) :
    Un A lab (o.op d c) d s (o.val (rmVal A s d) (cnt s w c)) (o.st (rmVal A s d) (cnt s w c) s.status) := by
  intro L hL Rd Wr Ex post p next jmp h
  cases o
  all_goals
    simp only [Sh.op, Operation.interp, allP_rm hL hd, cnt_eq hc] at h
    generalize cnt s w c = k at *
    obtain ⟨q1, h⟩ := h
    split at h
    · rename_i hk
      have hk : k = 0 := by simpa using hk
      subst hk
      rw [allP_set hL hd] at h
      refine ⟨q1, h.1, ?_⟩
      simpa [Sh.val, Sh.st] using h.2
    · rename_i hk
      have hk : k ≠ 0 := by simpa using hk
      simp only [Sh.val, Sh.st, if_neg hk]
      by_cases h1 : k < w.bits <;> by_cases h2 : (k == 1) = true
      all_goals
        simp only [h1, h2, if_true, if_false, allP_undef, allP_set hL hd, rmWr_status, Bool.false_eq_true] at h ⊢
        first
        | exact ⟨q1, (h false false false).1, (h false false false).2⟩
        | exact ⟨q1, (h false false).1, (h false false).2⟩
        | exact ⟨q1, (h false).1, (h false).2⟩



theorem take8_and63 (x : BitVec 64) : (x.take 8).toNat &&& 0x3f = x.toNat % 64 := by
  rw [take_eq, BitVec.toNat_setWidth, show (0x3f : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega

theorem take8_and31 (x : BitVec 64) : (x.take 8).toNat &&& 0x1f = x.toNat % 32 := by
  rw [take_eq, BitVec.toNat_setWidth, show (0x1f : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega

theorem unary_some {w : Width} {d : RegOrMem w} {K c} (h : unary lab d K = some c) :
    ∃ r k, K (resReg d) (.reg r) = some k := by
  simp only [unary, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨l, h1, k, h2, _⟩ := h
  exact ⟨_, _, h2⟩

theorem shiftCode_ok {o : Sh} {w live c x a k} (h : shiftCode o w live c x a = some k) : CntOk c := by
  unfold shiftCode at h
  split at h
  · cases h
  split at h
  · trivial
  · trivial
  · cases h

theorem immShift_comp (o : Sh) {w : Width} (hw : isWide w = true) {live : Live} (hc : live.cf = false)
    (hof : live.of = false) {n : Nat} (hn : 0 < n ∧ n < (rw w).bits) (h0 : n ≠ 0) {d : RegOrMem w} {r : XReg}
    {b : AState} {x : w.type} (hx : (b.reg r).setWidth w.bits = x) {st} :
    Comp A Rd Wr (o.imm (rw w) (resReg d) (.reg r) ⟨n, hn.2⟩ :: if live = .none then [] else flagsOf w (resReg d))
      (resReg d) (o.val x n) live (o.st x n st) b := by
  have hs : ∃ b1, Steps A Rd Wr [o.imm (rw w) (resReg d) (.reg r) ⟨n, hn.2⟩] b b1 ∧
      b1.reg (resReg d) = (o.val x n).setWidth 64 ∧ Keep [resReg d] b b1 := by
    subst hx
    cases o
    all_goals
      refine ⟨_, steps_one _ rfl, ?_, Keep.set _ _ _ (by simp)⟩
      refine (set_same ..).trans ?_
      cases w <;> first | (cases hw; done) | rfl
  obtain ⟨b1, i1, i2, i3⟩ := hs
  split
  · rename_i hl
    exact .wide hw i1 i2 (i3.mono (by simp)) (live_none hl ..)
  · obtain ⟨b2, j1, j2, j3⟩ := flagsOf_steps (A := A) (Rd := Rd) (Wr := Wr) w (d := resReg d) (a := b1)
      (v := o.val x n) (by rw [i2]; cases w <;> simp)
    refine .wide hw (i1.append j1) ?_ ((i3.mono (by simp)).trans (j2.mono (by simp))) ?_
    · rw [j2.reg _ (by simpa using (resReg_ne d).1)]; exact i2
    · rw [j3]
      refine ⟨fun h => by simp [hc] at h, fun _ => ?_, fun _ => ?_, fun h => by simp [hof] at h⟩
      · simp only [Sh.st, if_neg h0]; cases o <;> rfl
      · simp only [Sh.st, if_neg h0]; cases o <;> rfl

theorem shift_sim (o : Sh) {w : Width} {d : RegOrMem w} {c : ShiftCountExpr} {f live : Live} {k}
    (h : unary lab d (shiftCode o w live c) = some k) {s : XData} {a : AState} (hr : Rel f s a)
    (hx : XRuns A lab Rd Wr (o.op d c) s) : Sim A lab Rd Wr live (o.op d c) k s a := by
  obtain ⟨_, _, h'⟩ := unary_some h
  refine unary_sim h hr hx (shift_un o (unary_ok h) (shiftCode_ok h') s) fun k r b hk hb ho hv => ?_
  clear h h'
  rw [← hv]
  unfold shiftCode at hk
  split at hk
  · cases hk
  rename_i hg
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, Bool.not_eq_true] at hg
  obtain ⟨⟨hw, hc⟩, hof⟩ := hg
  split at hk
  · split at hk
    · cases hk
    rename_i hl
    have hl : live = .none := by simpa using hl
    cases hk
    refine .wide hw (steps_one _ rfl) ?_ (Keep.set _ _ _ (by simp)) (live_none hl ..)
    refine (set_same ..).trans ?_
    have hc : (b.reg (gpr .rcx)) = s.regs.get64 .rcx := hb.reg .rcx
    cases w
    · cases hw
    · cases hw
    · refine congrArg (BitVec.setWidth 64) ?_
      have e : (((b.reg (gpr .rcx)).setWidth 32 : BitVec 32)).toNat % 32 = cnt s .W32 .cl := by
        rw [hc]; refine Eq.trans ?_ (take8_and31 _).symm
        rw [BitVec.toNat_setWidth]; omega
      cases o
      · exact congrArg ((b.reg r).setWidth 32 <<< ·) e
      · exact congrArg ((b.reg r).setWidth 32 >>> ·) e
      · exact congrArg (((b.reg r).setWidth 32).sshiftRight ·) e
    · refine congrArg (BitVec.setWidth 64) ?_
      have e : (((b.reg (gpr .rcx)).setWidth 64 : BitVec 64)).toNat % 64 = cnt s .W64 .cl := by
        rw [hc]; refine Eq.trans ?_ (take8_and63 _).symm
        rw [BitVec.toNat_setWidth]; omega
      cases o
      · exact congrArg ((b.reg r).setWidth 64 <<< ·) e
      · exact congrArg ((b.reg r).setWidth 64 >>> ·) e
      · exact congrArg (((b.reg r).setWidth 64).sshiftRight ·) e
  · rename_i v
    dsimp only at hk
    split at hk
    · rename_i hn
      cases hk
      have e : cnt s w (.imm8 (.int64 v)) = v.toBitVec.toNat := by
        obtain ⟨_, h2⟩ := hn
        cases w
        · cases hw
        · cases hw
        · refine (take8_and31 _).trans (Nat.mod_eq_of_lt h2)
        · refine (take8_and63 _).trans (Nat.mod_eq_of_lt h2)
      rw [e]
      have h0 : v.toBitVec.toNat ≠ 0 := by omega
      exact immShift_comp o hw hc hof hn h0 rfl
    · cases hk
  · cases hk

end X86Arm
