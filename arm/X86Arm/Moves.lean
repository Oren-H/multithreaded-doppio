import X86Arm.Ops2

/-!
# Moves, `lea`, the stack, and the other instructions that write registers
-/

namespace X86Arm

open Kraken (Labels label!)
open Kraken.AArch64 (XReg XRegOrXzr RegWidth MemWidth)
open Kraken.X64 (Reg64 Reg Width AddrExpr RegOrMem Operand Operation Effects undefined ShiftCountExpr)

attribute [local instance] addr64

variable {A : String → Int64} {lab : String → Bool} {Rd Wr : Nat → Prop}

theorem rel_reg {f live : Live} {s : XData} {a b : AState} (hr : Rel f s a) {r : Reg64}
    (hk : Keep (gpr r :: scr) a b) {w : Width} (hw : isWide w = true) {v : w.type} (hv : b.reg (gpr r) = v.setWidth 64)
    {st : Kraken.X64.StatusFlags} (hf : FRel live st b.fl) :
    Rel live (rmSet A { s with status := st } (.reg (.low r w)) v) b := by
  refine ⟨fun q => ?_, hk.mem.trans hr.mem, hf⟩
  have h2 : ((rmSet A { s with status := st } (.reg (.low r w)) v).regs.get64 q) =
      if q = r then v.setWidth 64 else s.regs.get64 q := by
    cases w
    · cases hw
    · cases hw
    · exact xget_set ..
    · refine (xget_set ..).trans ?_
      simp
  rw [h2]
  split
  · subst q; exact hv
  · rename_i hq
    refine (hk.reg _ ?_).trans (hr.reg q)
    have := gpr_scr q
    simp only [List.mem_cons, not_or] at this ⊢
    exact ⟨fun h => hq (gpr_inj.mp h), this⟩

/-- An instruction that computes a register. -/
theorem reg_sim {f live : Live} {s : XData} {a b : AState} (hr : Rel f s a) {r : Reg64} {w : Width} {op : XOp w}
    {w' : Width} (hw : isWide w' = true) {c} (hs : Steps A Rd Wr c a b) (hk : Keep (gpr r :: scr) a b) {v : w'.type}
    (hv : b.reg (gpr r) = v.setWidth 64) {st : Kraken.X64.StatusFlags} (hf : FRel live st b.fl)
    (hn : XNext A lab op s (rmSet A { s with status := st } (.reg (.low r w')) v)) : Sim A lab Rd Wr live op c s a :=
  ⟨_, b, hs, rel_reg hr hk hw hv hf, hn⟩

theorem mid_of {f} {s : XData} {a b : AState} (hr : Rel f s a) {w : Width} {d : RegOrMem w}
    (hk : Keep (resReg d :: scr) a b) : Mid s d b := by
  refine ⟨fun r hq => ?_, hk.mem.trans hr.mem⟩
  refine (hk.reg _ ?_).trans (hr.reg r)
  have := gpr_scr r
  simp only [List.mem_cons, not_or] at this ⊢
  exact ⟨hq, this⟩

/-! ## `mov` -/

theorem orr_res (w : Width) (d : XReg) {x : XRegOrXzr} {a : AState} {v : w.type}
    (hv : (a.get x).setWidth w.bits = v) : Res w v (((M.alu .orr (rw w) d .XZR x).exec A a).reg d) := by
  have := alu_res (A := A) .or w d (b := .XZR) (u := 0) (by simp) hv
  simpa [Bin.val, Bin.alu] using this

theorem movReg_ok {w : Width} {r : Reg w} {x : Operand w} {c} (h : movReg lab r x = some c) :
    OpOk lab x ∧ ∃ q, r = .low q w := by
  have any : ∀ q, movReg.movAny lab (w := w) q x = some c → OpOk lab x := by
    intro q h
    simp only [movReg.movAny, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨c1, x1⟩, h1, _⟩ := h
    exact fetchSrc_ok h1
  unfold movReg at h
  split at h
  · split at h
    · exact ⟨trivial, _, rfl⟩
    · exact ⟨any _ h, _, rfl⟩
  · exact ⟨any _ h, _, rfl⟩
  · cases h

theorem movReg_sim {w : Width} {r : Reg w} {x : Operand w} {f live : Live} {c} (hl : live.sub f = true)
    (h : movReg lab r x = some c) {s : XData} {a : AState} (hr : Rel f s a) (hx : XRuns A lab Rd Wr (.mov (.reg r) x) s) :
    Sim A lab Rd Wr live (.mov (.reg r) x) c s a := by
  obtain ⟨hs, q, rfl⟩ := movReg_ok h
  have next : XNext A lab (.mov (.reg (.low q w)) x) s (rmSet A { s with status := s.status } (.reg (.low q w)) (opVal A s x)) := by
    intro L hL Rd Wr Ex post p next jmp h
    simp only [Operation.interp, allP_op hL hs] at h
    exact h.2
  obtain ⟨L, hL, Ex, post, p, nx, jmp, hx⟩ := hx
  simp only [Operation.interp, allP_op hL hs] at hx
  have q1 := hx.1
  have any : movReg.movAny lab (w := w) q x = some c → Sim A lab Rd Wr live (.mov (.reg (.low q w)) x) c s a := by
    intro h
    simp only [movReg.movAny, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨⟨c1, x1⟩, h1, e, h2, rfl⟩ := h
    obtain ⟨a1, k1, k2, k3, k4, k5⟩ := fetchSrc_steps (Wr := Wr) h1 hr q1
    have hk : Keep (resReg (.reg (.low q w) : RegOrMem w) :: scr) a
        ((M.alu .orr (rw w) (resReg (.reg (.low q w) : RegOrMem w)) .XZR x1).exec A a1) :=
      (k3.mono (by simp)).trans (Keep.set _ _ _ (by simp))
    obtain ⟨a3, i1, i2⟩ := writeBack_steps (A := A) (Rd := Rd) (Wr := Wr) (live := live) h2 (mid_of hr hk)
      (fun _ h => by cases h) trivial (orr_res w _ k2) ((k4 ▸ hr.fl.sub hl :))
    exact ⟨_, a3, (k1.append (steps_one _ rfl)).append i1, i2, next⟩
  unfold movReg at h
  split at h
  · rename_i h1 h2
    split at h
    · rename_i hw
      cases h2; cases h1
      cases h
      exact reg_sim (hr := hr) hw (loadImm_steps _ _ _) (Keep.set _ _ _ (by simp)) (set_same ..) (hr.fl.sub hl) next
    · cases h2; cases h1; exact any h
  · rename_i h1 _
    cases h1; exact any h
  · cases h

theorem movMem_sim {w : Width} {d : AddrExpr} {x : Operand w} {f live : Live} {c1 x1 e b o} (hl : live.sub f = true)
    (h1 : fetchSrc lab x = some (c1, x1)) (h2 : addrMem lab w d = some (e, b, o)) {s : XData} {a : AState}
    (hr : Rel f s a) (hx : XRuns A lab Rd Wr (.mov (.mem d) x) s) :
    Sim A lab Rd Wr live (.mov (.mem d) x) (c1 ++ e ++ [.st (memW w) x1 b o]) s a := by
  have hs := fetchSrc_ok h1
  have hd : RmOk lab (.mem d : RegOrMem w) := addrMem_ok h2
  obtain ⟨L, hL, Ex, post, p, nx, jmp, hx⟩ := hx
  simp only [Operation.interp, allP_op hL hs, allP_set hL hd] at hx
  obtain ⟨q1, ⟨q2, q3⟩, _⟩ := hx
  obtain ⟨a1, k1, k2, k3, k4, k5⟩ := fetchSrc_steps (Wr := Wr) h1 hr q1
  have hr1 := hr.keep (k3.mono (by simp)) k4
  obtain ⟨a2, j1, j2, j3, j4, j5⟩ := addrMem_steps (A := A) (Rd := Rd) (Wr := Wr) h2 hr1.reg
  have hr2 := hr1.keep (j3.mono (by simp)) j4
  have hv : (a2.get x1).setWidth w.bits = opVal A s x := (congrArg _ (k5.keep (j3.mono (by simp)))).trans k2
  refine ⟨rmSet A s (.mem d) (opVal A s x), _, (k1.append j1).append ⟨_, ⟨?_, ?_, rfl⟩, rfl⟩, ⟨hr2.reg, ?_, hr2.fl.sub hl⟩, ?_⟩
  · rw [j2, memW_bytes]; exact q2
  · rw [j2, memW_bytes, hr2.mem]; exact q3
  · show Mem.storeInt a2.mem _ _ _ = Mem.storeInt s.dmem _ _ _
    rw [j2, memW_bytes, hr2.mem, ← hv]
    cases w <;> rfl
  · intro L hL Rd Wr Ex post p next jmp h
    simp only [Operation.interp, allP_op hL hs, allP_set hL hd] at h
    exact h.2.2

/-! ## Extensions -/

theorem movzx_sim {w w' : Width} {r : Reg64} {x : RegOrMem w'} {f live : Live} {l : Loc} {half : Bool}
    (hl : live.sub f = true) (hw : isWide w = true) (hh : w' = if half then .W16 else .W8)
    (h1 : fetch lab TS x = some l) {s : XData} {a : AState} (hr : Rel f s a)
    (hx : XRuns A lab Rd Wr (.movzx (.reg (.low r w)) x) s) :
    Sim A lab Rd Wr live (.movzx (.reg (.low r w)) x) (l.code ++ [.uxt (gpr r) (.reg l.reg) half]) s a := by
  have hs := fetch_ok h1
  have next : XNext A lab (.movzx (.reg (.low r w)) x) s
      (rmSet A { s with status := s.status } (.reg (.low r w)) ((rmVal A s x).zeroExtend w.bits)) := by
    intro L hL Rd Wr Ex post p next jmp h
    simp only [Operation.interp, allP_rm hL hs] at h
    exact h.2
  obtain ⟨L, hL, Ex, post, p, nx, jmp, hx⟩ := hx
  simp only [Operation.interp, allP_rm hL hs] at hx
  obtain ⟨a1, k1, k2, k3, k4, k5, _⟩ := fetch_steps (Wr := Wr) h1 (by decide) hr hx.1 (by simp)
  refine reg_sim hr hw (k1.append (steps_one _ rfl)) ((k3.mono (by simp)).trans (Keep.set _ _ _ (by simp)))
    ?_ (k4 ▸ hr.fl.sub hl :) next
  refine (set_same ..).trans ?_
  rw [← k2, get_reg]
  generalize a1.reg l.reg = y
  subst hh
  cases half <;> cases w <;> first
    | (cases hw; done)
    | (show y &&& 0xff#64 = ((y.setWidth 8).setWidth 32).setWidth 64; bv_decide)
    | (show y &&& 0xff#64 = ((y.setWidth 8).setWidth 64).setWidth 64; bv_decide)
    | (show y &&& 0xffff#64 = ((y.setWidth 16).setWidth 32).setWidth 64; bv_decide)
    | (show y &&& 0xffff#64 = ((y.setWidth 16).setWidth 64).setWidth 64; bv_decide)

theorem movsx_sim {r : Reg64} {x : RegOrMem .W32} {f live : Live} {l : Loc}
    (hl : live.sub f = true) (h1 : fetch lab TS x = some l) {s : XData} {a : AState} (hr : Rel f s a)
    (hx : XRuns A lab Rd Wr (w := .W64) (.movsx (.reg (.low r .W64)) x) s) :
    Sim A lab Rd Wr live (w := .W64) (.movsx (.reg (.low r .W64)) x) (l.code ++ [.sxtw (gpr r) (.reg l.reg)]) s a := by
  have hs := fetch_ok h1
  have next : XNext A lab (w := .W64) (.movsx (.reg (.low r .W64)) x) s
      (rmSet A { s with status := s.status } (.reg (.low r .W64)) ((rmVal A s x).signExtend 64)) := by
    intro L hL Rd Wr Ex post p next jmp h
    simp only [Operation.interp, allP_rm hL hs] at h
    exact h.2
  obtain ⟨L, hL, Ex, post, p, nx, jmp, hx⟩ := hx
  simp only [Operation.interp, allP_rm hL hs] at hx
  obtain ⟨a1, k1, k2, k3, k4, k5, _⟩ := fetch_steps (Wr := Wr) h1 (by decide) hr hx.1 (by simp)
  refine reg_sim hr rfl (k1.append (steps_one _ rfl)) ((k3.mono (by simp)).trans (Keep.set _ _ _ (by simp)))
    ?_ (k4 ▸ hr.fl.sub hl :) next
  refine (set_same ..).trans ?_
  rw [← k2, get_reg]
  exact (BitVec.setWidth_eq _).symm

/-! ## `lea` -/

theorem lea64_sim {r : Reg64} {m : AddrExpr} {f live : Live} {c} (hl : live.sub f = true)
    (h : addrReg lab (gpr r) m = some c) {s : XData} {a : AState} (hr : Rel f s a) :
    Sim A lab Rd Wr live (w := .W64) (.lea (.low r .W64) m) c s a := by
  have hm := addrReg_ok h
  obtain ⟨a1, k1, k2, k3, k4⟩ := addrReg_steps (A := A) (Rd := Rd) (Wr := Wr) h (gpr_ne r (by simp)) hr.reg
  refine reg_sim hr (r := r) (w' := .W64) rfl k1 (k3.mono (by simp)) (v := ea A s.regs m) (st := s.status) (by rw [k2]; simp) (k4 ▸ hr.fl.sub hl) ?_
  intro L hL Rd Wr Ex post p next jmp h
  simp only [Operation.interp] at h
  rw [← ea_eq hL hm s.regs p]
  exact h

theorem lea32_sim {r : Reg64} {m : AddrExpr} {f live : Live} {c} (hl : live.sub f = true)
    (h : addrReg lab TA m = some c) {s : XData} {a : AState} (hr : Rel f s a) :
    Sim A lab Rd Wr live (w := .W32) (.lea (.low r .W32) m) (c ++ [.alu .orr .W32 (gpr r) .XZR (.reg TA)]) s a := by
  have hm := addrReg_ok h
  obtain ⟨a1, k1, k2, k3, k4⟩ := addrReg_steps (A := A) (Rd := Rd) (Wr := Wr) h (by decide) hr.reg
  refine reg_sim hr (r := r) (w' := .W32) rfl (k1.append (steps_one _ rfl)) ((k3.mono (by simp)).trans (Keep.set _ _ _ (by simp)))
    (v := (ea A s.regs m).setWidth 32) (st := s.status) ?_ (k4 ▸ hr.fl.sub hl :) ?_
  · exact orr_res .W32 _ (by rw [get_reg, k2])
  · intro L hL Rd Wr Ex post p next jmp h
    simp only [Operation.interp] at h
    rw [← ea_eq hL hm s.regs p]
    have e : ((m.interp s.regs p).zeroExtend 64).setWidth 32 = (m.interp s.regs p).zeroExtend 32 := by
      show ((m.interp s.regs p : BitVec 64).setWidth 64).setWidth 32 = (m.interp s.regs p : BitVec 64).setWidth 32
      simp
    rw [e]
    exact h

/-! ## The stack -/

theorem push_sim {x : Operand .W64} {f live : Live} {c1 x1} (hl : live.sub f = true)
    (h1 : fetchSrc lab x = some (c1, x1)) (hsp : x1 ≠ .reg (gpr .rsp)) {s : XData} {a : AState}
    (hr : Rel f s a) (hx : XRuns A lab Rd Wr (.push x) s) :
    Sim A lab Rd Wr live (.push x) (c1 ++ [.push x1 (gpr .rsp)]) s a := by
  have hs := fetchSrc_ok h1
  obtain ⟨L, hL, Ex, post, p, nx, jmp, hx⟩ := hx
  simp only [Operation.interp, allP_op hL hs, allP_store] at hx
  obtain ⟨q1, ⟨q2, q3⟩, _⟩ := hx
  obtain ⟨a1, k1, k2, k3, k4, k5⟩ := fetchSrc_steps (Wr := Wr) h1 hr q1
  have hr1 := hr.keep (k3.mono (by simp)) k4
  have k2 : a1.get x1 = opVal A s x := (BitVec.setWidth_eq _).symm.trans k2
  let ad : BitVec 64 := s.regs.get64 .rsp - 8
  refine ⟨{ s with regs := s.regs.set64 .rsp ad, dmem := Mem.storeInt s.dmem ad 8 (opVal A s x).toInt }, _,
    k1.append ⟨_, ⟨?_, ?_, rfl⟩, rfl⟩, ⟨fun q => ?_, ?_, hr1.fl.sub hl⟩, ?_⟩
  · rw [hr1.reg]; exact q2
  · rw [hr1.reg, hr1.mem]; exact q3
  · show (a1.set (gpr .rsp) _).reg (gpr q) = (s.regs.set64 .rsp ad).get64 q
    rw [xget_set, hr1.reg]
    split
    · subst q; exact set_same ..
    · rename_i hq; rw [set_other _ _ fun h => hq (gpr_inj.mp h)]; exact hr1.reg q
  · show Mem.storeInt a1.mem _ _ _ = _
    rw [hr1.reg, hr1.mem, k2]
  · intro L hL Rd Wr Ex post p next jmp h
    simp only [Operation.interp, allP_op hL hs, allP_store] at h
    exact h.2.2

theorem pop_sim {r : Reg64} {f live : Live} (hl : live.sub f = true) (hsp : r ≠ .rsp) {s : XData} {a : AState}
    (hr : Rel f s a) (hx : XRuns A lab Rd Wr (w := .W64) (.pop (.reg (.low r .W64))) s) :
    Sim A lab Rd Wr live (w := .W64) (.pop (.reg (.low r .W64))) [.pop (gpr r) (gpr .rsp)] s a := by
  obtain ⟨L, hL, Ex, post, p, nx, jmp, hx⟩ := hx
  simp only [Operation.interp, allP_load] at hx
  obtain ⟨⟨q2, q3⟩, _⟩ := hx
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp q3
  let ad : BitVec 64 := s.regs.get64 .rsp
  refine ⟨{ s with regs := (s.regs.set64 .rsp (ad + 8)).set64 r (memVal s.dmem ad .W64) }, _,
    ⟨_, ⟨?_, v, ?_, rfl⟩, rfl⟩, ⟨fun q => ?_, hr.mem, hr.fl.sub hl⟩, ?_⟩
  · rw [hr.reg]; exact q2
  · rw [hr.reg, hr.mem]; exact hv
  · show ((a.set (gpr .rsp) _).set (gpr r) _).reg (gpr q) = ((s.regs.set64 .rsp (ad + 8)).set64 r _).get64 q
    rw [xget_set, xget_set, hr.reg]
    split
    · subst q; rw [set_same]
      have hv : Mem.loadInt s.dmem ad 8 = some v := hv
      simp [memVal, hv]
    · rename_i hq
      rw [set_other _ _ fun h => hq (gpr_inj.mp h)]
      split
      · subst q; exact set_same ..
      · rename_i hq; rw [set_other _ _ fun h => hq (gpr_inj.mp h)]; exact hr.reg q
  · intro L hL Rd Wr Ex post p next jmp h
    simp only [Operation.interp, allP_load] at h
    exact h.2

/-! ## The others -/

theorem xchg_sim {r q : Reg64} {f live : Live} (hl : live.sub f = true) {s : XData} {a : AState}
    (hr : Rel f s a) :
    Sim A lab Rd Wr live (w := .W64) (.xchg (.reg (.low r .W64)) (.low q .W64))
      [.alu .orr .W64 TD .XZR (.reg (gpr r)), .alu .orr .W64 (gpr r) .XZR (.reg (gpr q)),
        .alu .orr .W64 (gpr q) .XZR (.reg TD)] s a := by
  have mv (d n : XReg) (a : AState) : (M.alu .orr .W64 d .XZR (.reg n)).exec A a = a.set d (a.reg n) := by
    show a.set d _ = _
    simp [Alu.eval, AState.gw]
  refine ⟨(s.setReg (.low r .W64) (s.regs.get (.low q .W64))).setReg (.low q .W64) (s.regs.get (.low r .W64)), _,
    steps_exec rfl (steps_exec rfl (steps_one _ rfl)), ⟨fun x => ?_, hr.mem, hr.fl.sub hl⟩, ?_⟩
  · rw [mv, mv, mv]
    have n1 : TD ≠ gpr r := fun h => gpr_ne r (x := TD) (by simp) h.symm
    have n2 := gpr_ne q (x := TD) (by simp)
    rw [set_other _ _ n1, set_same, set_other _ _ n2, hr.reg, hr.reg]
    show _ = ((s.regs.set64 r (s.regs.get (.low q .W64))).set64 q (s.regs.get (.low r .W64))).get64 x
    have g (y : Reg64) : s.regs.get (.low y .W64) = s.regs.get64 y := (get_low ..).trans (BitVec.setWidth_eq _)
    rw [xget_set, xget_set, g, g]
    split
    · subst x; exact set_same ..
    · rename_i hx
      rw [set_other _ _ fun h => hx (gpr_inj.mp h)]
      split
      · subst x; exact set_same ..
      · rename_i hx
        rw [set_other _ _ fun h => hx (gpr_inj.mp h), set_other _ _ (gpr_ne x (by simp))]
        exact hr.reg x
  · intro L hL Rd Wr Ex post p next jmp h
    exact h

theorem nop_sim {w : Width} {op : XOp w} {f live : Live} (hl : live.sub f = true) {s : XData} {a : AState}
    (hr : Rel f s a) (hn : XNext A lab op s s) : Sim A lab Rd Wr live op [.nop] s a :=
  ⟨s, a, ⟨_, rfl, rfl⟩, ⟨hr.reg, hr.mem, hr.fl.sub hl⟩, hn⟩

theorem invert_eq {cc u c} (h : cond cc = some (u, c)) (y : Kraken.AArch64.StatusFlags) :
    c.invert.interp y = !c.interp y := by
  cases cc <;> cases h <;> simp [Kraken.AArch64.CondCode.invert, Kraken.AArch64.CondCode.interp] <;>
    cases y.n <;> cases y.z <;> cases y.c <;> cases y.v <;> rfl

theorem setcc_sim {cc : Kraken.X64.CondCode} {r : Reg64} {u c} {f live : Live} (h : cond cc = some (u, c))
    (hu : u.sub f = true) (hl : live.sub f = true) {s : XData} {a : AState} (hr : Rel f s a) :
    Sim A lab Rd Wr live (w := .W8) (.setcc cc (.reg (.low r .W8))) [.csetn TD c.invert, .bfi (gpr r) (.reg TD) false] s a := by
  have h1 : Steps A Rd Wr [.csetn TD c.invert] a ((M.csetn TD c.invert).exec A a) := steps_one _ rfl
  have hk : Keep scr a ((M.csetn TD c.invert).exec A a) := Keep.set _ _ _ (by simp)
  obtain ⟨a2, i1, i2⟩ := writeBack_steps (A := A) (Rd := Rd) (Wr := Wr) (live := live) (d := (.reg (.low r .W8) : RegOrMem .W8))
    (m := none) (e := [.bfi (gpr r) (.reg TD) false]) rfl (mid_of hr (hk.mono (by simp))) (fun _ h => by cases h) trivial
    (v := BitVec.ofNat 8 (cc.interp s.status).toNat) (by
      show (((M.csetn TD c.invert).exec A a).reg TD).setWidth 8 = _
      simp only [M.exec, set_same, invert_eq h, cond_eq h hr.fl hu]
      cases cc.interp s.status <;> rfl) (hr.fl.sub hl)
  exact ⟨_, a2, h1.append i1, i2, fun hL Rd Wr Ex post p next jmp h => h⟩

theorem cmovcc_sim {w : Width} {cc : Kraken.X64.CondCode} {r : Reg64} {x : RegOrMem w} {u c} {f live : Live} {l : Loc}
    (h : cond cc = some (u, c)) (hu : u.sub f = true) (hl : live.sub f = true) (hw : isWide w = true)
    (h1 : fetch lab TS x = some l) {s : XData} {a : AState} (hr : Rel f s a)
    (hx : XRuns A lab Rd Wr (.cmovcc cc (.low r w) x) s) :
    Sim A lab Rd Wr live (.cmovcc cc (.low r w) x)
      (l.code ++ [.csel (rw w) (gpr r) (.reg l.reg) (.reg (gpr r)) c]) s a := by
  have hs := fetch_ok h1
  have next : XNext A lab (.cmovcc cc (.low r w) x) s (rmSet A { s with status := s.status } (.reg (.low r w))
      (if cc.interp s.status then rmVal A s x else s.regs.get (.low r w))) := by
    intro L hL Rd Wr Ex post p next jmp h
    simp only [Operation.interp, allP_rm hL hs] at h
    exact h.2
  obtain ⟨L, hL, Ex, post, p, nx, jmp, hx⟩ := hx
  simp only [Operation.interp, allP_rm hL hs] at hx
  obtain ⟨a1, k1, k2, k3, k4, k5, _⟩ := fetch_steps (Wr := Wr) h1 (by decide) hr hx.1 (by simp)
  have hr1 := hr.keep (k3.mono (by simp)) k4
  refine reg_sim hr (r := r) hw (k1.append (steps_one _ rfl)) ((k3.mono (by simp)).trans (Keep.set _ _ _ (by simp)))
    ?_ (hr1.fl.sub hl) next
  refine (set_same ..).trans ?_
  rw [cond_eq h hr1.fl hu, ← k2, ← hr1.get r w]
  cases w <;> first | (cases hw; done) | rfl

theorem bswap_sim {w : Width} {r : Reg64} {f live : Live} (hl : live.sub f = true) (hw : isWide w = true) {s : XData}
    {a : AState} (hr : Rel f s a) :
    Sim A lab Rd Wr live (.bswap (.low r w)) [.rev (rw w) (gpr r) (.reg (gpr r))] s a := by
  cases w
  · cases hw
  · cases hw
  · refine reg_sim hr (r := r) hw (steps_one _ rfl) (Keep.set _ _ _ (by simp))
      (v := revBytes .W32 ((a.reg (gpr r)).setWidth 32)) (set_same ..) (hr.fl.sub hl) ?_
    intro L hL Rd Wr Ex post p next jmp h
    rw [show (a.reg (gpr r)).setWidth 32 = s.regs.get (.low r .W32) from hr.get r .W32]
    simp only [Operation.interp] at h
    refine cast (congrArg (fun v => AllP Rd Wr Ex post (next (s.setReg (.low r .W32) v))) ?_) h
    generalize s.regs.get (.low r .W32) = y
    exact BitVec.setWidth_eq _
  · refine reg_sim hr (r := r) hw (steps_one _ rfl) (Keep.set _ _ _ (by simp))
      (v := revBytes .W64 ((a.reg (gpr r)).setWidth 64)) (set_same ..) (hr.fl.sub hl) ?_
    intro L hL Rd Wr Ex post p next jmp h
    rw [show (a.reg (gpr r)).setWidth 64 = s.regs.get (.low r .W64) from hr.get r .W64]
    simp only [Operation.interp] at h
    refine cast (congrArg (fun v => AllP Rd Wr Ex post (next (s.setReg (.low r .W64) v))) ?_) h
    generalize s.regs.get (.low r .W64) = y
    exact BitVec.setWidth_eq _

end X86Arm
