import X86Arm.Compute

/-!
# One x86-64 instruction against its translation

`trOp_sim`: from related states, if the x86-64 instruction runs without a fault, then its translation runs without a
fault, and the states after them are related.
-/

namespace X86Arm

open Kraken (Labels label!)
open Kraken.AArch64 (XReg XRegOrXzr RegWidth MemWidth)
open Kraken.X64 (Reg64 Reg Width AddrExpr RegOrMem Operand Operation Effects undefined)

attribute [local instance] addr64

variable {A : String → Int64} {lab : String → Bool} {Rd Wr : Nat → Prop}

/-- `op` goes from `s` to `s'`, wherever it lies and whatever follows. -/
def XNext (A : String → Int64) (lab : String → Bool) {w : Width} (op : XOp w) (s s' : XData) : Prop :=
  ∀ [L : Labels], Agree A lab L → ∀ (Rd Wr : Nat → Prop) (Ex : Std.Rco Int64 → Prop)
    (post : Kraken.X64.MachineState → Prop) (p : Std.Rco Int64) (next : XData → Effects) (jmp : Int64 → XData → Effects),
    AllP Rd Wr Ex post (op.interp p s next jmp) → AllP Rd Wr Ex post (next s')

/-- The instruction runs from `s` without a fault. -/
def XRuns (A : String → Int64) (lab : String → Bool) (Rd Wr : Nat → Prop) {w : Width} (op : XOp w) (s : XData) : Prop :=
  ∃ (L : Labels) (_ : Agree A lab L) (Ex : Std.Rco Int64 → Prop) (post : Kraken.X64.MachineState → Prop)
    (p : Std.Rco Int64) (next : XData → Effects) (jmp : Int64 → XData → Effects),
    AllP Rd Wr Ex post (op.interp p s next jmp)

/-- **The simulation of one instruction.** -/
def Sim (A : String → Int64) (lab : String → Bool) (Rd Wr : Nat → Prop) (live : Live) {w : Width} (op : XOp w)
    (c : List M) (s : XData) (a : AState) : Prop :=
  ∃ s' a', Steps A Rd Wr c a a' ∧ Rel live s' a' ∧ XNext A lab op s s'

theorem allP_undef {Ex : Std.Rco Int64 → Prop} {post : Kraken.X64.MachineState → Prop} {α : Type}
    [Kraken.NondetSupportingType α] (k : α → Effects) :
    AllP Rd Wr Ex post (undefined k) ↔ ∀ v, AllP Rd Wr Ex post (k v) := Iff.rfl

/-! ## The operations with two operands -/

def Bin.op (o : Bin) {w : Width} (d : RegOrMem w) (s : Operand w) : XOp w :=
  match o with
  | .add => .add d s | .sub => .sub d s | .and => .and d s | .or => .or d s | .xor => .xor d s

/-- The auxiliary carry; for a logical operation it is open, so any value will do. -/
def Bin.af (o : Bin) {n : Nat} (b a : BitVec n) : Bool :=
  match o with
  | .add => ((a + b).take 4).unsigned != (a.take 4).unsigned + (b.take 4).unsigned
  | .sub => ((b - a).take 4).unsigned != (b.take 4).unsigned - (a.take 4).unsigned
  | _ => false

theorem bin_next (o : Bin) [L : Labels] (hL : Agree A lab L) {w : Width} {d : RegOrMem w} {x : Operand w}
    (hd : RmOk lab d) (hx : OpOk lab x) {s : XData} {Ex : Std.Rco Int64 → Prop}
    {post : Kraken.X64.MachineState → Prop} {p : Std.Rco Int64} {next : XData → Effects}
    {jmp : Int64 → XData → Effects} (h : AllP Rd Wr Ex post ((o.op d x).interp p s next jmp)) :
    OpRd A Rd s x ∧ RmRd A Rd s d ∧ RmWr A Wr s d ∧ AllP Rd Wr Ex post (next (rmSet A
      { s with status := o.flags (rmVal A s d) (opVal A s x) (o.af (rmVal A s d) (opVal A s x)) } d
      (o.val (rmVal A s d) (opVal A s x)))) := by
  cases o
  case add =>
    simp only [Bin.op, Operation.interp, allP_op hL hx, allP_rm hL hd, allP_set hL hd, rmWr_status] at h
    exact h
  case sub =>
    simp only [Bin.op, Operation.interp, allP_op hL hx, allP_rm hL hd, allP_set hL hd, rmWr_status] at h
    exact h
  all_goals
    simp only [Bin.op, Operation.interp, allP_op hL hx, allP_rm hL hd, allP_set hL hd, rmWr_status, allP_undef] at h
    exact ⟨h.2.1, h.1, (h.2.2 false).1, (h.2.2 false).2⟩

theorem binary_sim (o : Bin) {w : Width} {d : RegOrMem w} {x : Operand w} {f live : Live} {c : List M}
    (h : binary lab o live d x = some c) {s : XData} {a : AState} (hr : Rel f s a)
    (hx : XRuns A lab Rd Wr (o.op d x) s) : Sim A lab Rd Wr live (o.op d x) c s a := by
  simp only [binary, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨l, h1, ⟨c1, x1⟩, h2, k, h3, e, h4, rfl⟩ := h
  have hd := fetch_ok h1
  have hs := fetchSrc_ok h2
  obtain ⟨L, hL, Ex, post, p, next, jmp, hx⟩ := hx
  obtain ⟨q1, q2, q3, _⟩ := bin_next o hL hd hs hx
  obtain ⟨a1, k1, k2, k3, k4, k5⟩ := fetchSrc_steps (Wr := Wr) h2 hr q1
  have hr1 := hr.keep (k3.mono (by simp)) k4
  obtain ⟨a2, j1, j2⟩ := dst_steps h1 h4 hr1 q2 q3
    (st := o.flags (rmVal A s d) (opVal A s x) (o.af (rmVal A s d) (opVal A s x)))
    (v := o.val (rmVal A s d) (opVal A s x)) (live := live) (k := k) (by
      intro b hb _ hv
      refine binCode_comp h3 (resReg_ne d).1 (.dst (fetch_base h1)) (.src k5) hv ?_ _
      rw [k5.keep hb]; exact k2)
  refine ⟨_, a2, ?_, j2, fun hL Rd Wr Ex post p next jmp h => (bin_next o hL hd hs h).2.2.2⟩
  simpa using k1.append j1

/-! ## Comparisons -/

theorem Rel.status {f live : Live} {s : XData} {a b : AState} (h : Rel f s a) (hk : Keep scr a b)
    {st : Kraken.X64.StatusFlags} (hf : FRel live st b.fl) : Rel live { s with status := st } b :=
  ⟨fun r => (hk.reg _ (gpr_scr r)).trans (h.reg r), hk.mem.trans h.mem, hf⟩


theorem cmp_sim {w : Width} {d : RegOrMem w} {x : Operand w} {f live : Live} {l : Loc} {c1 x1}
    (h1 : fetch lab TD d = some l) (h2 : fetchSrc lab x = some (c1, x1)) {s : XData} {a : AState} (hr : Rel f s a)
    (hx : XRuns A lab Rd Wr (.cmp d x) s) :
    Sim A lab Rd Wr live (.cmp d x) (c1 ++ l.code ++ cmpCode w (.reg l.reg) x1) s a := by
  have hd := fetch_ok h1
  have hs := fetchSrc_ok h2
  obtain ⟨L, hL, Ex, post, p, next, jmp, hx⟩ := hx
  simp only [Operation.interp, allP_op hL hs, allP_rm hL hd] at hx
  obtain ⟨q1, q2, _⟩ := hx
  obtain ⟨a1, k1, k2, k3, k4, k5⟩ := fetchSrc_steps (Wr := Wr) h2 hr q2
  have hr1 := hr.keep (k3.mono (by simp)) k4
  obtain ⟨a2, j1, j2, j3, j4, j5, _⟩ := fetch_steps (Wr := Wr) h1 (by decide) hr1 q1 (by simp)
  have hr2 := hr1.keep (j3.mono (by simp)) j4
  obtain ⟨a3, i1, i2, i3⟩ := cmpCode_steps (A := A) (Rd := Rd) (Wr := Wr) w (x := .reg l.reg) (.src k5) j2
    ((congrArg _ (k5.keep j3)).trans k2)
  refine ⟨{ s with status := Bin.flags .sub (rmVal A s d) (opVal A s x) (Bin.af .sub (rmVal A s d) (opVal A s x)) },
    a3, (k1.append j1).append i1, hr2.status (i2.mono (by simp)) (i3 ▸ frel_sub live _ _ _), ?_⟩
  · intro L hL Rd Wr Ex post p next jmp h
    simp only [Operation.interp, allP_op hL hs, allP_rm hL hd] at h
    exact h.2.2

theorem test_sim {w : Width} {d : RegOrMem w} {x : Operand w} {f live : Live} {l : Loc} {c1 x1}
    (h1 : fetch lab TD d = some l) (h2 : fetchSrc lab x = some (c1, x1)) {s : XData} {a : AState} (hr : Rel f s a)
    (hx : XRuns A lab Rd Wr (.test d x) s) :
    Sim A lab Rd Wr live (.test d x) (c1 ++ l.code ++ testCode w live (.reg l.reg) x1) s a := by
  have hd := fetch_ok h1
  have hs := fetchSrc_ok h2
  obtain ⟨L, hL, Ex, post, p, next, jmp, hx⟩ := hx
  simp only [Operation.interp, allP_op hL hs, allP_rm hL hd] at hx
  obtain ⟨q1, q2, _⟩ := hx
  obtain ⟨a1, k1, k2, k3, k4, k5⟩ := fetchSrc_steps (Wr := Wr) h2 hr q2
  have hr1 := hr.keep (k3.mono (by simp)) k4
  obtain ⟨a2, j1, j2, j3, j4, j5, _⟩ := fetch_steps (Wr := Wr) h1 (by decide) hr1 q1 (by simp)
  have hr2 := hr1.keep (j3.mono (by simp)) j4
  have j2' : (a2.get (.reg l.reg)).setWidth w.bits = rmVal A s d := j2
  have i2 : (a2.get x1).setWidth w.bits = opVal A s x := (congrArg _ (k5.keep j3)).trans k2
  suffices ∃ a3, Steps A Rd Wr (testCode w live (.reg l.reg) x1) a2 a3 ∧ Keep scr a2 a3 ∧
      FRel live (Bin.flags .and (rmVal A s d) (opVal A s x) false) a3.fl by
    obtain ⟨a3, i1, i2, i3⟩ := this
    refine ⟨{ s with status := Bin.flags .and (rmVal A s d) (opVal A s x) false }, a3, (k1.append j1).append i1,
      hr2.status i2 i3, ?_⟩
    intro L hL Rd Wr Ex post p next jmp h
    simp only [Operation.interp, allP_op hL hs, allP_rm hL hd, allP_undef] at h
    exact h.2.2 false
  unfold testCode
  split
  · rename_i hw
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw
    refine ⟨_, ⟨_, rfl, rfl⟩, Keep.flags .., ?_⟩
    rw [← j2', ← i2]
    cases w <;> first
      | (cases hw.1; done)
      | exact ⟨fun h => by simp [hw.2] at h, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · have hr := alu_res (A := A) .and w TD j2' i2
    obtain ⟨a3, m1, m2, m3⟩ := flagsOf_steps (A := A) (Rd := Rd) (Wr := Wr) w hr.low
    exact ⟨a3, ⟨_, rfl, m1⟩, (Keep.set _ _ _ (by simp)).trans (m2.mono (by simp)), m3 ▸ frel_log live _ _⟩

/-! ## Operations with a carry -/

/-- The AArch64 flags of an addition with a carry, as the x86-64 flags are written; `a` is the source. -/
theorem adc_fl (w : RegWidth) (b a : BitVec w.bits) (c : Bool) :
    adcFlags b a c = (let v := a + b + BitVec.ofNat w.bits c.toNat
      ⟨v.msb, v == 0, v.unsigned != a.unsigned + b.unsigned + (c.toNat : Int),
        v.signed != a.signed + b.signed + (c.toNat : Int)⟩) := by
  rw [← adc_flags]
  have e : (if c = true then 1 else 0 : Int) = (c.toNat : Int) := by cases c <;> rfl
  simp only [e, BitVec.add_comm b a, Int.add_comm b.unsigned, Int.add_comm b.signed]
  rfl

theorem sbc_fl (w : RegWidth) (b a : BitVec w.bits) (c : Bool) :
    sbcFlags b a (!c) = (let v := b - a - BitVec.ofNat w.bits c.toNat
      ⟨v.msb, v == 0, !(v.unsigned != b.unsigned - a.unsigned - (c.toNat : Int)),
        v.signed != b.signed - a.signed - (c.toNat : Int)⟩) := by
  rw [← sbc_flags]
  have e : (if (!c) = true then 0 else 1 : Int) = (c.toNat : Int) := by cases c <;> rfl
  simp only [e, Bool.not_not]
  simp only [Kraken.AArch64.StatusFlags.from_result, Kraken.AArch64.StatusFlags.mk.injEq]
  refine ⟨trivial, rfl, ?_, trivial⟩
  have h1 := b.isLt
  have h2 := a.isLt
  rw [Bool.eq_iff_iff]
  cases w <;> cases c <;> simp [BitVec.toNat_sub, BitVec.unsigned] at * <;> omega

theorem steps_one {a : AState} (m : M) (hm : m.isAlu = true) : Steps A Rd Wr [m] a (m.exec A a) := steps_exec hm rfl

theorem Opnd.keep {x} (h : Opnd x) {S : List XReg} {a b : AState} (hk : Keep S a b) (hS : ∀ r ∈ S, r = T1 ∨ r = T2) :
    b.get x = a.get x :=
  hk.get fun r hr => by rcases hS r hr with rfl | rfl <;> first | exact h.1 | exact h.2

/-- `flipC` where it is needed. -/
theorem flip_gen {live : Live} (hl : live.addOk = true) {st : Kraken.X64.StatusFlags} {s : AState}
    (hz : s.fl.z = st.zf) (hn : s.fl.n = st.sf) (hv : s.fl.v = st.of) (hc : s.fl.c = st.cf) :
    ∃ t, Steps A Rd Wr (if live.cf = true then flipC else []) s t ∧ Keep [T1] s t ∧ FRel live st t.fl := by
  by_cases h : live.cf = true
  · rw [if_pos h]
    obtain ⟨t, h1, h2, h3⟩ := flipC_steps (A := A) (Rd := Rd) (Wr := Wr) s
    simp only [Live.addOk, h, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hl
    obtain ⟨⟨l1, l2⟩, l3⟩ := hl
    exact ⟨t, h1, h2, fun _ => by rw [h3, hc], fun h => by simp [l1] at h, fun h => by simp [l2] at h,
      fun h => by simp [l3] at h⟩
  · rw [if_neg h]
    exact ⟨s, rfl, Keep.refl .., fun h' => absurd h' h, fun _ => hz, fun _ => hn, fun _ => hv⟩

/-- The AArch64 flags after an addition and after a subtraction, from those of x86-64. -/
def addF (st : Kraken.X64.StatusFlags) : Kraken.AArch64.StatusFlags := ⟨st.sf, st.zf, st.cf, st.of⟩
def subF (st : Kraken.X64.StatusFlags) : Kraken.AArch64.StatusFlags := ⟨st.sf, st.zf, !st.cf, st.of⟩

/-- The x86-64 flags of an addition with a carry. -/
def adcSt {n : Nat} (b a : BitVec n) (c : Bool) : Kraken.X64.StatusFlags :=
  let v := a + b + BitVec.ofNat n c.toNat
  .from_result v {
    cf := v.unsigned != a.unsigned + b.unsigned + (c.toNat : Int)
    af := (v.take 4).unsigned != (a.take 4).unsigned + (b.take 4).unsigned + (c.toNat : Int)
    of := v.signed != a.signed + b.signed + (c.toNat : Int) }

def sbbSt {n : Nat} (b a : BitVec n) (c : Bool) : Kraken.X64.StatusFlags :=
  let v := b - a - BitVec.ofNat n c.toNat
  .from_result v {
    cf := v.unsigned != b.unsigned - a.unsigned - (c.toNat : Int)
    af := (v.take 4).unsigned != (b.take 4).unsigned - (a.take 4).unsigned - (c.toNat : Int)
    of := v.signed != b.signed - a.signed - (c.toNat : Int) }

/-- The frame of the operations with a source and a destination that are not in `Bin`. -/
theorem two_steps {w : Width} {d : RegOrMem w} {x : Operand w} {f live : Live} {l : Loc} {c1 x1 k e}
    (h1 : fetch lab TD d = some l) (h2 : fetchSrc lab x = some (c1, x1)) (h4 : writeBack d l.mem = some e)
    {s : XData} {a : AState} (hr : Rel f s a) (q1 : OpRd A Rd s x) (q2 : RmRd A Rd s d) (q3 : RmWr A Wr s d)
    {v : w.type} {st : Kraken.X64.StatusFlags}
    (hk : ∀ b, FRel f s.status b.fl → Opnd (.reg l.reg) → Opnd x1 → (b.get (.reg l.reg)).setWidth w.bits = rmVal A s d →
      (b.get x1).setWidth w.bits = opVal A s x → Comp A Rd Wr k (resReg d) v live st b) :
    ∃ a', Steps A Rd Wr (c1 ++ l.code ++ k ++ e) a a' ∧ Rel live (rmSet A { s with status := st } d v) a' := by
  obtain ⟨a1, k1, k2, k3, k4, k5⟩ := fetchSrc_steps (Wr := Wr) h2 hr q1
  have hr1 := hr.keep (k3.mono (by simp)) k4
  obtain ⟨a2, j1, j2⟩ := dst_steps h1 h4 hr1 q2 q3 (st := st) (v := v) (live := live) (k := k) (by
      intro b hb hf hv
      refine hk b (hf ▸ hr1.fl) (.dst (fetch_base h1)) (.src k5) hv ?_
      rw [k5.keep hb]; exact k2)
  exact ⟨a2, by simpa using k1.append j1, j2⟩

theorem adc_sim {w : Width} {d : RegOrMem w} {x : Operand w} {f live : Live} {l : Loc} {c1 x1 e}
    (hc : f.cf = true) (hw : isWide w = true) (hl : live.addOk = true)
    (h1 : fetch lab TD d = some l) (h2 : fetchSrc lab x = some (c1, x1)) (h4 : writeBack d l.mem = some e)
    {s : XData} {a : AState} (hr : Rel f s a) (hx : XRuns A lab Rd Wr (.adc d x) s) :
    Sim A lab Rd Wr live (.adc d x) (c1 ++ l.code ++ flipC ++ [.adcs (rw w) (.reg (resReg d)) (.reg l.reg) x1] ++
      (if live.cf then flipC else []) ++ e) s a := by
  have hd := fetch_ok h1
  have hs := fetchSrc_ok h2
  have next : ∀ [L : Labels], Agree A lab L → ∀ (Rd Wr : Nat → Prop) (Ex : Std.Rco Int64 → Prop)
      (post : Kraken.X64.MachineState → Prop) (p : Std.Rco Int64) (next : XData → Effects) (jmp : Int64 → XData → Effects),
      AllP Rd Wr Ex post (Operation.interp (.adc d x) p s next jmp) → OpRd A Rd s x ∧ RmRd A Rd s d ∧ RmWr A Wr s d ∧
        AllP Rd Wr Ex post (next (rmSet A { s with status := adcSt (rmVal A s d) (opVal A s x) s.status.cf } d
          (opVal A s x + rmVal A s d + BitVec.ofNat w.bits s.status.cf.toNat))) := by
    intro L hL Rd Wr Ex post p next jmp h
    simp only [Operation.interp, allP_op hL hs, allP_rm hL hd, allP_set hL hd, rmWr_status] at h
    exact h
  obtain ⟨L, hL, Ex, post, p, nx, jmp, hx⟩ := hx
  obtain ⟨q1, q2, q3, _⟩ := next hL _ _ _ _ _ _ _ hx
  obtain ⟨a', i1, i2⟩ := two_steps (live := live) (k := flipC ++ [.adcs (rw w) (.reg (resReg d)) (.reg l.reg) x1] ++
      (if live.cf then flipC else [])) h1 h2 h4 hr q1 q2 q3
    (v := opVal A s x + rmVal A s d + BitVec.ofNat w.bits s.status.cf.toNat)
    (st := adcSt (rmVal A s d) (opVal A s x) s.status.cf) (by
      intro b hf o1 o2 v1 v2
      obtain ⟨b1, m1, m2, m3⟩ := flipC_steps (A := A) (Rd := Rd) (Wr := Wr) b
      rw [hf.c hc, Bool.not_not] at m3
      rw [← o1.keep m2 (by simp)] at v1
      rw [← o2.keep m2 (by simp)] at v2
      rw [← v1, ← v2, ← m3]
      have hfl : ((M.adcs (rw w) (.reg (resReg d)) (.reg l.reg) x1).exec A b1).fl =
          addF (adcSt ((b1.get (.reg l.reg)).setWidth w.bits) ((b1.get x1).setWidth w.bits) b1.fl.c) := by
        cases w <;> first | (cases hw; done) | exact adc_fl _ _ _ _
      obtain ⟨b2, n1, n2, n3⟩ := flip_gen (A := A) (Rd := Rd) (Wr := Wr) hl
        (st := adcSt ((b1.get (.reg l.reg)).setWidth w.bits) ((b1.get x1).setWidth w.bits) b1.fl.c)
        (s := (M.adcs (rw w) (.reg (resReg d)) (.reg l.reg) x1).exec A b1)
        (by rw [hfl]; rfl) (by rw [hfl]; rfl) (by rw [hfl]; rfl) (by rw [hfl]; rfl)
      refine ⟨b2, (m1.append (steps_one _ rfl)).append n1, ?_, ?_, n3⟩
      · rw [n2.reg _ (by simpa using (resReg_ne d).1)]
        have : ((M.adcs (rw w) (.reg (resReg d)) (.reg l.reg) x1).exec A b1).reg (resReg d) = _ := set_same ..
        rw [this]
        cases w <;> first | (cases hw; done) | exact congrArg (fun y => ((y + BitVec.ofNat _ _) : BitVec _).setWidth 64) (BitVec.add_comm _ _)
      · exact ((m2.mono (by simp)).trans ((Keep.flags ..).trans (Keep.set _ _ _ (by simp)))).trans (n2.mono (by simp)))
  refine ⟨_, a', by simpa using i1, i2, fun hL Rd Wr Ex post p nx jmp h => (next hL _ _ _ _ _ _ _ h).2.2.2⟩

theorem sbb_sim {w : Width} {d : RegOrMem w} {x : Operand w} {f live : Live} {l : Loc} {c1 x1 e}
    (hc : f.cf = true) (hw : isWide w = true)
    (h1 : fetch lab TD d = some l) (h2 : fetchSrc lab x = some (c1, x1)) (h4 : writeBack d l.mem = some e)
    {s : XData} {a : AState} (hr : Rel f s a) (hx : XRuns A lab Rd Wr (.sbb d x) s) :
    Sim A lab Rd Wr live (.sbb d x) (c1 ++ l.code ++ [.sbcs (rw w) (.reg (resReg d)) (.reg l.reg) x1] ++ e) s a := by
  have hd := fetch_ok h1
  have hs := fetchSrc_ok h2
  have next : ∀ [L : Labels], Agree A lab L → ∀ (Rd Wr : Nat → Prop) (Ex : Std.Rco Int64 → Prop)
      (post : Kraken.X64.MachineState → Prop) (p : Std.Rco Int64) (next : XData → Effects) (jmp : Int64 → XData → Effects),
      AllP Rd Wr Ex post (Operation.interp (.sbb d x) p s next jmp) → OpRd A Rd s x ∧ RmRd A Rd s d ∧ RmWr A Wr s d ∧
        AllP Rd Wr Ex post (next (rmSet A { s with status := sbbSt (rmVal A s d) (opVal A s x) s.status.cf } d
          (rmVal A s d - opVal A s x - BitVec.ofNat w.bits s.status.cf.toNat))) := by
    intro L hL Rd Wr Ex post p next jmp h
    simp only [Operation.interp, allP_op hL hs, allP_rm hL hd, allP_set hL hd, rmWr_status] at h
    exact h
  obtain ⟨L, hL, Ex, post, p, nx, jmp, hx⟩ := hx
  obtain ⟨q1, q2, q3, _⟩ := next hL _ _ _ _ _ _ _ hx
  obtain ⟨a', i1, i2⟩ := two_steps (live := live) (k := [.sbcs (rw w) (.reg (resReg d)) (.reg l.reg) x1])
      h1 h2 h4 hr q1 q2 q3
    (v := rmVal A s d - opVal A s x - BitVec.ofNat w.bits s.status.cf.toNat)
    (st := sbbSt (rmVal A s d) (opVal A s x) s.status.cf) (by
      intro b hf _ _ v1 v2
      have hcf := hf.c hc
      rw [← v1, ← v2]
      have hfl : ((M.sbcs (rw w) (.reg (resReg d)) (.reg l.reg) x1).exec A b).fl =
          subF (sbbSt ((b.get (.reg l.reg)).setWidth w.bits) ((b.get x1).setWidth w.bits) s.status.cf) := by
        have := fun w' => sbc_fl w' (b.gw w' (.reg l.reg)) (b.gw w' x1) s.status.cf
        rw [← hcf] at this
        cases w <;> first | (cases hw; done) | exact this _
      refine ⟨_, ⟨_, rfl, rfl⟩, ?_, (Keep.flags ..).trans (Keep.set _ _ _ (by simp)), ?_⟩
      · have : ((M.sbcs (rw w) (.reg (resReg d)) (.reg l.reg) x1).exec A b).reg (resReg d) = _ := set_same ..
        rw [this, hcf, Bool.not_not]
        cases w <;> first | (cases hw; done) | exact congrArg (BitVec.setWidth 64) rfl
      · rw [hfl]; exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)
  exact ⟨_, a', i1, i2, fun hL Rd Wr Ex post p nx jmp h => (next hL _ _ _ _ _ _ _ h).2.2.2⟩

/-! ## Operations with one operand -/

theorem unary_steps {w : Width} {d : RegOrMem w} {K : XReg → XRegOrXzr → Option (List M)} {f live : Live} {c}
    (h : unary lab d K = some c) {s : XData} {a : AState} (hr : Rel f s a) (q2 : RmRd A Rd s d) (q3 : RmWr A Wr s d)
    {v : w.type} {st : Kraken.X64.StatusFlags}
    (hk : ∀ k r b, K (resReg d) (.reg r) = some k → Rel f s b → Opnd (.reg r) →
      (b.reg r).setWidth w.bits = rmVal A s d → Comp A Rd Wr k (resReg d) v live st b) :
    ∃ a', Steps A Rd Wr c a a' ∧ Rel live (rmSet A { s with status := st } d v) a' := by
  simp only [unary, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨l, h1, k, h3, e, h4, rfl⟩ := h
  exact dst_steps h1 h4 hr q2 q3 (st := st) (v := v) (live := live) (k := k) fun b hb hf hv =>
    hk k l.reg b h3 (hr.keep (hb.mono (by simp)) hf) (.dst (fetch_base h1)) hv

theorem unary_ok {w : Width} {d : RegOrMem w} {K c} (h : unary lab d K = some c) : RmOk lab d := by
  simp only [unary, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨l, h1, _⟩ := h
  exact fetch_ok h1

/-- What an operation with one operand gives: the value `v`, and flags `st`. -/
def Un (A : String → Int64) (lab : String → Bool) {w : Width} (op : XOp w) (d : RegOrMem w) (s : XData) (v : w.type)
    (st : Kraken.X64.StatusFlags) : Prop :=
  ∀ [L : Labels], Agree A lab L → ∀ (Rd Wr : Nat → Prop) (Ex : Std.Rco Int64 → Prop)
    (post : Kraken.X64.MachineState → Prop) (p : Std.Rco Int64) (next : XData → Effects) (jmp : Int64 → XData → Effects),
    AllP Rd Wr Ex post (op.interp p s next jmp) → RmRd A Rd s d ∧ RmWr A Wr s d ∧
      AllP Rd Wr Ex post (next (rmSet A { s with status := st } d v))

theorem unary_sim {w : Width} {op : XOp w} {d : RegOrMem w} {K : XReg → XRegOrXzr → Option (List M)} {f live : Live} {c}
    (h : unary lab d K = some c) {s : XData} {a : AState} (hr : Rel f s a) (hx : XRuns A lab Rd Wr op s)
    {v : w.type} {st : Kraken.X64.StatusFlags} (hu : Un A lab op d s v st)
    (hk : ∀ k r b, K (resReg d) (.reg r) = some k → Rel f s b → Opnd (.reg r) →
      (b.reg r).setWidth w.bits = rmVal A s d → Comp A Rd Wr k (resReg d) v live st b) :
    Sim A lab Rd Wr live op c s a := by
  obtain ⟨L, hL, Ex, post, p, nx, jmp, hx⟩ := hx
  obtain ⟨q1, q2, _⟩ := hu hL _ _ _ _ _ _ _ hx
  obtain ⟨a', i1, i2⟩ := unary_steps h hr q1 q2 hk
  exact ⟨_, a', i1, i2, fun hL Rd Wr Ex post p nx jmp h => (hu hL _ _ _ _ _ _ _ h).2.2⟩

theorem Comp.wide {k : List M} {d : XReg} {w : Width} (hw : isWide w = true) {v : w.type} {live : Live} {st} {a b : AState}
    (h1 : Steps A Rd Wr k a b) (h2 : b.reg d = v.setWidth 64) (h3 : Keep [d, TD, T1, T2] a b) (h4 : FRel live st b.fl) :
    Comp A Rd Wr k d v live st a := ⟨b, h1, by rw [Res, if_pos hw]; exact h2, h3, h4⟩

theorem one_signed (w : Width) (hw : isWide w = true) : (1 : BitVec w.bits).signed = 1 := by
  cases w <;> first | (cases hw; done) | decide

def incSt {n : Nat} (a : BitVec n) (c : Bool) : Kraken.X64.StatusFlags :=
  let v := a + 1
  .from_result v {
    cf := c
    af := (v.take 4).unsigned != (a.take 4).unsigned + 1
    of := v.signed != a.signed + 1 }

def decSt {n : Nat} (a : BitVec n) (c : Bool) : Kraken.X64.StatusFlags :=
  let v := a - 1
  .from_result v {
    cf := c
    af := (v.take 4).unsigned != (a.take 4).unsigned - 1
    of := v.signed != a.signed - 1 }

theorem inc_un {w : Width} {d : RegOrMem w} (hd : RmOk lab d) (s : XData) :
    Un A lab (.inc d) d s (rmVal A s d + 1) (incSt (rmVal A s d) s.status.cf) := by
  intro L hL Rd Wr Ex post p next jmp h
  simp only [Operation.interp, allP_rm hL hd, allP_set hL hd, rmWr_status] at h
  exact h

theorem dec_un {w : Width} {d : RegOrMem w} (hd : RmOk lab d) (s : XData) :
    Un A lab (.dec d) d s (rmVal A s d - 1) (decSt (rmVal A s d) s.status.cf) := by
  intro L hL Rd Wr Ex post p next jmp h
  simp only [Operation.interp, allP_rm hL hd, allP_set hL hd, rmWr_status] at h
  exact h

theorem movz1 (a : AState) : (M.movz T1 1 0).exec A a = a.set T1 1 := by
  rw [exec_movz]; exact congrArg _ (by decide)

theorem inc_sim {w : Width} {d : RegOrMem w} {f live : Live} {c} (hw : isWide w = true) (hl : live.cf = false)
    (h : unary lab d (fun x a => some [.movz T1 1 0, .adds (rw w) (.reg x) a (.reg T1)]) = some c)
    {s : XData} {a : AState} (hr : Rel f s a) (hx : XRuns A lab Rd Wr (.inc d) s) :
    Sim A lab Rd Wr live (.inc d) c s a := by
  refine unary_sim h hr hx (inc_un (unary_ok h) s) fun k r b hk hb ho hv => ?_
  cases hk
  rw [← hv]
  refine .wide hw (steps_exec rfl (steps_one _ rfl)) ?_
    ((Keep.set _ _ _ (by simp)).trans ((Keep.flags ..).trans (Keep.set _ _ _ (by simp)))) ?_
  · have h1 : (b.set T1 1).reg r = b.reg r := set_other _ _ (by simpa using ho.1)
    rw [movz1]
    refine (set_same ..).trans ?_
    cases w <;> first
      | (cases hw; done)
      | (simp only [AState.gw, get_reg, h1, set_same]; rfl)
  · have h1 : (b.set T1 1).reg r = b.reg r := set_other _ _ (by simpa using ho.1)
    rw [movz1]
    have h2 := one_signed w hw
    have hfl : ((M.adds (rw w) (.reg (resReg d)) (.reg r) (.reg T1)).exec A (b.set T1 1)).fl =
        addFl ((b.reg r).setWidth w.bits) 1 := by
      refine Eq.trans ?_ (arm_adds ((b.reg r).setWidth w.bits) 1)
      cases w <;> first
        | (cases hw; done)
        | (show Kraken.AArch64.StatusFlags.adds _ _ _ = _
           simp only [AState.gw, get_reg, h1, set_same]; rfl)
    rw [hfl]
    refine ⟨fun h => by simp [hl] at h, fun _ => rfl, fun _ => rfl, fun _ => ?_⟩
    show _ = (_ != _ + 1)
    rw [← h2, add_signed]; rfl

theorem dec_sim {w : Width} {d : RegOrMem w} {f live : Live} {c} (hw : isWide w = true) (hl : live.cf = false)
    (h : unary lab d (fun x a => some [.movz T1 1 0, .subs (rw w) (.reg x) a (.reg T1)]) = some c)
    {s : XData} {a : AState} (hr : Rel f s a) (hx : XRuns A lab Rd Wr (.dec d) s) :
    Sim A lab Rd Wr live (.dec d) c s a := by
  refine unary_sim h hr hx (dec_un (unary_ok h) s) fun k r b hk hb ho hv => ?_
  cases hk
  rw [← hv]
  refine .wide hw (steps_exec rfl (steps_one _ rfl)) ?_
    ((Keep.set _ _ _ (by simp)).trans ((Keep.flags ..).trans (Keep.set _ _ _ (by simp)))) ?_
  · have h1 : (b.set T1 1).reg r = b.reg r := set_other _ _ (by simpa using ho.1)
    rw [movz1]
    refine (set_same ..).trans ?_
    cases w <;> first
      | (cases hw; done)
      | (simp only [AState.gw, get_reg, h1, set_same]; rfl)
  · have h1 : (b.set T1 1).reg r = b.reg r := set_other _ _ (by simpa using ho.1)
    rw [movz1]
    have h2 := one_signed w hw
    have hfl : ((M.subs (rw w) (.reg (resReg d)) (.reg r) (.reg T1)).exec A (b.set T1 1)).fl =
        subFl ((b.reg r).setWidth w.bits) 1 := by
      refine Eq.trans ?_ (arm_subs ((b.reg r).setWidth w.bits) 1)
      cases w <;> first
        | (cases hw; done)
        | (show Kraken.AArch64.StatusFlags.subs _ _ _ = _
           simp only [AState.gw, get_reg, h1, set_same]; rfl)
    rw [hfl]
    refine ⟨fun h => by simp [hl] at h, fun _ => rfl, fun _ => rfl, fun _ => ?_⟩
    show _ = (_ != _ - 1)
    rw [← h2, sub_signed]; rfl

theorem keepC_flags (V : BitVec 64) (c : Bool) :
    adcFlags V ((if c = true then 0#64 else 1#64) - 1#64) c = ⟨V.msb, V == 0, c, false⟩ := by
  have hV := V.isLt
  cases c
  · simp only [adcFlags, Kraken.AArch64.StatusFlags.mk.injEq]
    refine ⟨by simp, by simp, ?_, by simp⟩
    simp; omega
  · have h : V + (0#64 - 1#64) + BitVec.ofNat 64 true.toNat = V := by
      show V + (0#64 - 1#64) + 1#64 = V
      exact sub_one_add_one V
    simp only [adcFlags, if_true, h, Kraken.AArch64.StatusFlags.mk.injEq, true_and]
    refine ⟨?_, ?_⟩
    · simp; try omega
    · simp only [decide_eq_false_iff_not, ne_eq, Decidable.not_not]
      rw [show (0#64 - 1#64).toInt = -1 by decide]
      simp; try omega

theorem stepKeepC_comp {op : Alu} (hop : op = .add ∨ op = .sub) {live f : Live} (hf : f.cf = true) {x : XReg}
    (hx : x ≠ T1) {r : XReg} {k} (h : stepKeepC op live x (.reg r) = some k) {b : AState} {s : XData} (hb : Rel f s b)
    (ho : Opnd (.reg r)) {st : Kraken.X64.StatusFlags} (h1 : st.cf = s.status.cf)
    (h2 : st.zf = (op.eval (b.reg r) 1#64 == 0)) (h3 : st.sf = (op.eval (b.reg r) 1#64).msb) :
    Comp A Rd Wr k x (w := .W64) (op.eval (b.reg r) 1#64) live st b := by
  unfold stepKeepC at h
  split at h
  · cases h
  rename_i hof
  cases h
  have e1 : (b.set T1 1).reg r = b.reg r := set_other _ _ (by simpa using ho.1)
  have hv : (M.alu op .W64 x (.reg r) (.reg T1)).exec A (b.set T1 1) =
      (b.set T1 1).set x (op.eval (b.reg r) 1#64) := by
    show (b.set T1 1).set x _ = _
    rcases hop with rfl | rfl <;> simp only [AState.gw, get_reg, e1, set_same, Alu.eval] <;> simp
  have hb1 : (M.alu op .W64 x (.reg r) (.reg T1)).exec A ((M.movz T1 1 0).exec A b) =
      (b.set T1 1).set x (op.eval (b.reg r) 1#64) := by rw [movz1]; exact hv
  have hk1 : Keep [x, TD, T1, T2] b ((b.set T1 1).set x (op.eval (b.reg r) 1#64)) :=
    (Keep.set _ _ _ (by simp)).trans (Keep.set _ _ _ (by simp))
  split
  · have hs : Steps A Rd Wr ([M.movz T1 1 0, .alu op .W64 x (.reg r) (.reg T1)] ++ [.csetn T1 .CS, .subi T1 T1 1 false,
        .adcs .W64 .XZR (.reg x) (.reg T1)]) b ((M.adcs .W64 .XZR (.reg x) (.reg T1)).exec A
        ((M.subi T1 T1 1 false).exec A ((M.csetn T1 .CS).exec A ((b.set T1 1).set x (op.eval (b.reg r) 1#64))))) := by
      refine steps_exec rfl (steps_exec rfl ?_)
      rw [hb1]
      exact steps_exec rfl (steps_exec rfl (steps_one _ rfl))
    refine .wide rfl hs ?_ (hk1.trans ?_) ?_
    all_goals
      generalize op.eval (b.reg r) 1#64 = V at *
    · exact (set_other _ _ hx).trans ((set_other _ _ hx).trans ((set_same ..).trans (by simp)))
    · exact ((Keep.set _ _ _ (by simp)).trans (Keep.set _ _ _ (by simp))).trans (Keep.flags ..)
    · have hfl : adcFlags V ((if b.fl.c = true then 0#64 else 1#64) - 1#64) b.fl.c =
          ⟨V.msb, V == 0, b.fl.c, false⟩ := by
        exact keepC_flags V b.fl.c
      have hfin : (M.exec A (((((b.set T1 1).set x V).set T1 (if b.fl.c = true then 0 else 1)).set T1
          ((((b.set T1 1).set x V).set T1 (if b.fl.c = true then 0 else 1)).reg T1 - shImm 1 false)))
          (.adcs .W64 .XZR (.reg x) (.reg T1))).fl = ⟨V.msb, V == 0, b.fl.c, false⟩ := by
        rw [← hfl]
        show adcFlags _ _ _ = _
        simp only [AState.gw, get_reg, set_same, set_other _ _ hx, set_fl]
        cases b.fl.c <;> simp [shImm]
      refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun h => absurd h hof⟩
      · exact (congrArg _ hfin).trans ((hb.fl.c hf).trans (by rw [h1]))
      · exact (congrArg _ hfin).trans h2.symm
      · exact (congrArg _ hfin).trans h3.symm
  · rename_i hzs
    simp only [Bool.or_eq_true, not_or] at hzs
    refine .wide rfl (steps_exec rfl (steps_one _ rfl)) ?_ (hb1 ▸ hk1) ?_
    · rw [hb1]; simp
    · rw [hb1]
      exact ⟨fun h => (hb.fl.c hf).trans (by rw [h1]), fun h => absurd h hzs.1, fun h => absurd h hzs.2,
        fun h => absurd h hof⟩

end X86Arm
