import ConLecheX86.F2.Prove.Kept.PairGet

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Kept (PairImg PairCells PairOK TowerCell)
open ConLecheX86.Prove.Kept.PmGet (key_eq adr_ex idx0 idxc set_lt towerQ ne_of_beq)
open ConLecheX86.Prove.Kept.PmGetL (base9 base9_eq key_ne wayP_missK wayP_hit wayP_missV getP_w0 getP_w1 getP_miss lo_small le1_of gt1_of)

namespace ConLecheX86.F2.Prove.Kept.PairGetL

open ConLecheX86.F2.Prove.Kept.PairHome ConLecheX86.F2.Prove.Kept.PairFar ConLecheX86.F2.Prove.Kept.PairTwo
open ConLecheX86.F2.Prove.Kept.PairGet (key_ne_mark farW_le stk48)

def b0 : Program := ⸨prog|
pm_get_l:
  cmpq $0, 536(%r14)
  je pm_get_l__miss
  movq %rsi, %r8
  shlq $32, %r8
  orq %rdi, %r8
  imulq $-1640531535, %r8, %rax
  shrq $27, %rax
  andq 592(%r14), %rax
  addq 896(%r14), %rax
  movzbl 1240(%r14), %ecx
  movl 3860(%r14), %r9d
  shlq $24, %r9
  leaq 2(%r9,%rcx), %r9
  shlq $8, %r9
  cmpq %r8, 0(%rax)
  jne pm_get_l__way1
  movq 8(%rax), %r10
  subq %r9, %r10
  cmpq $1, %r10
  ja pm_get_l__way1
  leal 1(%r10), %eax
  retq⸩

def b1 : Program := ⸨prog|
pm_get_l__way1:
  cmpq %r8, 16(%rax)
  jne pm_get_l__mark
  movq 24(%rax), %r10
  subq %r9, %r10
  cmpq $1, %r10
  ja pm_get_l__miss
  leal 1(%r10), %eax
  retq⸩

def b2 : Program := ⸨prog|
pm_get_l__mark:
  cmpq $-1, 16(%rax)
  jne pm_get_l__miss
  addl $2, %ecx
  subq $8, %rsp
  callq pm_far
  addq $8, %rsp
  movl %ecx, %eax
  retq⸩

def b3 : Program := ⸨prog|
pm_get_l__miss:
  xorl %eax, %eax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3

/-! ## The look's value -/

/-- The sets answer: that is the look's answer. -/
theorem getP_sets {x : Two} {e : Bool} {a b v : Nat} (h : x.p.getP e x.h.num a b = v) (hv : v ≠ 0) : x.getP e a b = v := by
  unfold Two.getP
  rw [ite_eq_right (fun hc => hv (h.symm.trans hc.1)), h]

/-- The sets do not answer and there is no mark. -/
theorem getP_none {x : Two} {e : Bool} {a b : Nat} (h : x.p.getP e x.h.num a b = 0) (hm : ¬ x.Marked a b) : x.getP e a b = 0 := by
  unfold Two.getP
  rw [ite_eq_right (fun hc => hm hc.2), h]

/-- The sets do not answer and the second way is the mark: the second home's answer. -/
theorem getP_far {x : Two} {e : Bool} {a b : Nat} (h : x.p.getP e x.h.num a b = 0) (hm : x.Marked a b) : x.getP e a b = farW x.m[(((a, b), 2 + e.toNat) : Key)]? := by
  unfold Two.getP
  rw [ite_eq_left ⟨h, hm⟩]

/-- The value byte of a way, and its two bytes above the tag. -/
theorem LowOK.vals {v : BitVec 64} (h : LowOK v) : (X86WP.Heap.fld v.toNat 0 8 = 0 ∨ X86WP.Heap.fld v.toNat 0 8 = 1) ∧ X86WP.Heap.fld v.toNat 16 16 = 0 := by
  obtain ⟨r, tag, ht, hv⟩ := h
  have := r.toNat_le
  simp only [X86WP.Heap.fld, Nat.pow_zero, Nat.div_one]
  lia

variable [XHost]

/-- The cells of a call, opened: the room of the second home's number apart. -/
theorem cells_eq (S : BitVec 64) (g : GetLArgs) : g.cells S = ((((S + 600#64) ↦₆₄ BitVec.ofNat 64 (59 - g.x.p.lg)) ∗ ((S + 896#64) ↦₆₄ g.x.p.base) ∗
    (g.x.p.base ↦₆₄* g.x.p.ws) ∗ ((S + 592#64) ↦₆₄ BitVec.ofNat 64 ((2 ^ g.x.p.lg - 1) * 32))) ∗
      ((S + 3860#64) ↦₃₂ BitVec.ofNat 32 g.x.h.num) ∗ (((S + 3856#64) ↦₃₂ BitVec.ofNat 32 g.x.h.room) ∗ ((S + 3864#64) ↦₆₄ g.x.h.base) ∗ (g.x.h.base ↦₆₄* g.x.h.ws)) ∗
      ((S + 1240#64) ↦₆₄ BitVec.ofNat 64 g.e.toNat) ∗ ((S + 536#64) ↦₆₄ g.ovl)) := by
  unfold GetLArgs.cells Two.Cells PairCells HCells TowerCell
  ac_rfl

inductive Cut | entry | mark

/-- At `pm_get_l__mark`: the sets do not answer, the second way has another key; `rax` is the set, `r8` the pair's word, `ecx` the tower. -/
def AtMark (g : GetLArgs) (s : MachineData) : Prop :=
  g.x.OK ∧ g.a < 2 ^ 32 - 1 ∧ g.b < 2 ^ 32 ∧ g.ovl ≠ 0#64 ∧ g.x.p.getP g.e g.x.h.num g.a g.b = 0 ∧ s.regs.r8.toBitVec = PairImg.key g.a g.b ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 g.e.toNat ∧
    s.regs.rax.toBitVec.toNat = g.x.p.base.toNat + 32 * g.x.p.set g.a g.b

def cuts (g : GetLArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pm_get_l" | .mark => "pm_get_l__mark"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ getLC.args g s ∧ getLC.acc g s ∧ StackOK 48 s ∧ Kraken.X64.Stack.EntryAligned s
    | .mark => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ AtMark g s ∧ getLC.acc g s ∧ StackOK 48 s ∧ Kraken.X64.Stack.EntryAligned s
  mem _ := fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 48) 48 ∗ (g.cells t.regs.r14.toBitVec ∗ R))
  meas
    | .entry => fun _ => 1
    | .mark => fun _ => 0

/-- A return: what the contract's outcome asks, from the result and the memory. -/
theorem pg_ret {g : GetLArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : st.regs.rax.toBitVec.toNat = g.ans)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 48#64) 48 ∗ (g.cells t.regs.r14.toBitVec ∗ R)) :
    getLC.Outcome 48 g R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left ?_))) hm
  exact SepProp.pure_intro hres

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (g : GetLArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts g R ra t).Region (getLC.Outcome 48 g R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hdi, ha0, ha1, hsi, hb⟩, hacc, hstk, hal⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have ha : g.a < 2 ^ 32 := by lia
  have hsi' : s.regs.rsi.toBitVec.toNat % 2 ^ 32 = g.b := by rw [hsi]; exact Nat.mod_eq_of_lt hb
  have hS : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hacc.1.1
  have hB : RdOK g.x.p.base (8 * g.x.p.ws.length) := RdOK.of_wr hacc.2
  have hrs : RdOK s.regs.rsp.toBitVec 8 := hstk.ret (by decide)
  have hpk := hok.pair
  have hlg := hpk.lg_le
  have hlen := hpk.len
  have hwrap := hpk.wrap
  have hg := hok.rel.num_lt
  have hset := set_lt g.x.p g.a g.b hlg
  have hj : 4 * g.x.p.set g.a g.b + 3 < g.x.p.ws.length := by rw [hlen]; unfold PairImg.n; lia
  rw [cells_eq, ← h14]
  xrun hk
  ·
    have hn0 : g.ovl ≠ 0#64 := by
      have h : (g.ovl == 0#64) = false := by assumption
      exact ne_of_beq h
    have hans : g.ans = g.x.getP g.e g.a g.b := by unfold GetLArgs.ans; rw [ite_eq_right hn0]
    rw [key_eq hdi ha hsi', towerQ, base9_eq hg]
    obtain ⟨o, hO, hr⟩ := adr_ex g.x.p g.a g.b hlg (by lia)
    rw [hO]; clear hO
    generalize g.x.p.base + o = r at hr ⊢
    have hw32 : g.x.p.base.toNat + 32 * g.x.p.set g.a g.b + 32 < 2 ^ 64 := by lia
    have i0 : (r - g.x.p.base).toNat / 8 = 4 * g.x.p.set g.a g.b := by rw [idx0 hr hw32]; lia
    have i8 : (r + 8#64 - g.x.p.base).toNat / 8 = 4 * g.x.p.set g.a g.b + 1 := by rw [idxc 8 (by decide) hr hw32]; lia
    have i16 : (r + 16#64 - g.x.p.base).toNat / 8 = 4 * g.x.p.set g.a g.b + 2 := by rw [idxc 16 (by decide) hr hw32]; lia
    have i24 : (r + 24#64 - g.x.p.base).toNat / 8 = 4 * g.x.p.set g.a g.b + 2 + 1 := by rw [idxc 24 (by decide) hr hw32]; lia
    have v0 := LowOK.vals (hok.ways (2 * g.x.p.set g.a g.b) (by have := hset; unfold PairImg.n; lia))
    have v1 := LowOK.vals (hok.ways (2 * g.x.p.set g.a g.b + 1) (by have := hset; unfold PairImg.n; lia))
    rw [show 2 * (2 * g.x.p.set g.a g.b) + 1 = 4 * g.x.p.set g.a g.b + 1 by lia] at v0
    rw [show 2 * (2 * g.x.p.set g.a g.b + 1) + 1 = 4 * g.x.p.set g.a g.b + 2 + 1 by lia] at v1
    have K0 : (g.x.p.ws.getD ((r - g.x.p.base).toNat / 8) 0#64 == PairImg.key g.a g.b) = false → g.x.p.wayReadP (4 * g.x.p.set g.a g.b) g.e g.x.h.num g.a g.b = none :=
      fun h => wayP_missK (by rw [i0] at h; exact ne_of_beq h)
    have T0 : (1#64).ult (g.x.p.ws.getD ((r + 8#64 - g.x.p.base).toNat / 8) 0#64 - base9 g.e g.x.h.num) = true → g.x.p.wayReadP (4 * g.x.p.set g.a g.b) g.e g.x.h.num g.a g.b = none :=
      fun h => wayP_missV hg v0.1 v0.2 (by rw [i8] at h; exact gt1_of h)
    have K1 : (g.x.p.ws.getD ((r + 16#64 - g.x.p.base).toNat / 8) 0#64 == PairImg.key g.a g.b) = false → g.x.p.wayReadP (4 * g.x.p.set g.a g.b + 2) g.e g.x.h.num g.a g.b = none :=
      fun h => wayP_missK (by rw [i16] at h; exact ne_of_beq h)
    have T1 : (1#64).ult (g.x.p.ws.getD ((r + 24#64 - g.x.p.base).toNat / 8) 0#64 - base9 g.e g.x.h.num) = true → g.x.p.wayReadP (4 * g.x.p.set g.a g.b + 2) g.e g.x.h.num g.a g.b = none :=
      fun h => wayP_missV hg v1.1 v1.2 (by rw [i24] at h; exact gt1_of h)
    have H1 : g.x.p.ws.getD ((r + 16#64 - g.x.p.base).toNat / 8) 0#64 = PairImg.key g.a g.b → (1#64).ult (g.x.p.ws.getD ((r + 24#64 - g.x.p.base).toNat / 8) 0#64 - base9 g.e g.x.h.num) = false →
        g.x.p.wayReadP (4 * g.x.p.set g.a g.b) g.e g.x.h.num g.a g.b = none →
          (BitVec.setWidth 64 (BitVec.setWidth 32 (g.x.p.ws.getD ((r + 24#64 - g.x.p.base).toNat / 8) 0#64 - base9 g.e g.x.h.num + 1#64))).toNat = g.ans := by
      intro h1 h2 h0
      rw [i16] at h1
      rw [i24] at h2 ⊢
      rw [lo_small (le1_of h2), hans, getP_sets (getP_w1 h0 (wayP_hit hg h1 v1.1 v1.2 (le1_of h2))) (Nat.succ_ne_zero _)]; rfl
    have M1 : g.x.p.ws.getD ((r + 16#64 - g.x.p.base).toNat / 8) 0#64 = PairImg.key g.a g.b → ¬ g.x.Marked g.a g.b :=
      fun h1 h2 => by rw [i16] at h1; exact key_ne_mark ha1 (h1.symm.trans h2)
    xrun hk
    ·
      rename_i hk0 ht0
      rw [i0] at hk0
      rw [i8] at ht0
      xend
      refine pg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ (by rw [cells_eq, ← hsp, ← h14]; exact hm)
      show (BitVec.setWidth 64 (BitVec.setWidth 32 (g.x.p.ws.getD ((r + 8#64 - g.x.p.base).toNat / 8) 0#64 - base9 g.e g.x.h.num + 1#64))).toNat = _
      rw [i8, lo_small (le1_of ht0), hans, getP_sets (getP_w0 (wayP_hit hg hk0 v0.1 v0.2 (le1_of ht0))) (Nat.succ_ne_zero _)]; rfl
    · rename_i hk0 hk1
      xcut .mark
      · exact ⟨hsp, hsaved, hdf, hkept, ⟨hok, ha1, hb, hn0, getP_miss (K0 hk0) (K1 hk1), rfl, rfl, hr⟩, hacc, hstk, hal⟩
      · rw [cells_eq, ← h14]; exact hm
      all_goals decide
    · rename_i hk0 hk1 ht1
      xend
      refine pg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ (by rw [cells_eq, ← hsp, ← h14]; exact hm)
      exact H1 hk1 ht1 (K0 hk0)
    · rename_i hk0 hk1 ht1 _
      xend
      refine pg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ (by rw [cells_eq, ← hsp, ← h14]; exact hm)
      rw [hans]
      exact (getP_none (getP_miss (K0 hk0) (T1 ht1)) (M1 hk1)).symm
    · rename_i hk0 ht0 hk1
      xcut .mark
      · exact ⟨hsp, hsaved, hdf, hkept, ⟨hok, ha1, hb, hn0, getP_miss (T0 ht0) (K1 hk1), rfl, rfl, hr⟩, hacc, hstk, hal⟩
      · rw [cells_eq, ← h14]; exact hm
      all_goals decide
    · rename_i hk0 ht0 hk1 ht1
      xend
      refine pg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ (by rw [cells_eq, ← hsp, ← h14]; exact hm)
      exact H1 hk1 ht1 (T0 ht0)
    · rename_i hk0 ht0 hk1 ht1 _
      xend
      refine pg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ (by rw [cells_eq, ← hsp, ← h14]; exact hm)
      rw [hans]
      exact (getP_none (getP_miss (T0 ht0) (T1 ht1)) (M1 hk1)).symm
  ·
    have hn0 : g.ovl = 0#64 := by assumption
    xend
    refine pg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ (by rw [cells_eq, ← hsp, ← h14]; exact hm)
    show (0#64 : BitVec 64).toNat = _
    unfold GetLArgs.ans; rw [ite_eq_left hn0]; rfl

omit [XHost] in
/-- The tower's byte and 2: a phase entry's tag. -/
theorem tag2 (e : Bool) : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 e.toNat) + 2#32)).toNat % 2 ^ 8 = 2 + e.toNat := by cases e <;> rfl

set_option maxHeartbeats 1000000 in
theorem r_mark {k : Nat} (hk : XInfixAt code k) (hf : farC.Meets 32 (Kraken.Labels.label! "pm_far")) (g : GetLArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts g R ra t).Region (getLC.Outcome 48 g R ra t) .mark := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, ha1, hb, hn0, hget, h8, hcx, hr⟩, hacc, hstk, hal⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have ha : g.a < 2 ^ 32 := by lia
  have hans : g.ans = g.x.getP g.e g.a g.b := by unfold GetLArgs.ans; rw [ite_eq_right hn0]
  have hS : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hacc.1.1
  have hB : RdOK g.x.p.base (8 * g.x.p.ws.length) := RdOK.of_wr hacc.2
  have hrs : RdOK s.regs.rsp.toBitVec 8 := hstk.ret (by decide)
  obtain ⟨hstr, hstw⟩ := id hstk
  have hpk := hok.pair
  have hlen := hpk.len
  have hwrap := hpk.wrap
  have hset := set_lt g.x.p g.a g.b hpk.lg_le
  have hj : 4 * g.x.p.set g.a g.b + 3 < g.x.p.ws.length := by rw [hlen]; unfold PairImg.n; lia
  have hw32 : g.x.p.base.toNat + 32 * g.x.p.set g.a g.b + 32 < 2 ^ 64 := by lia
  have i16 : (s.regs.rax.toBitVec + 16#64 - g.x.p.base).toNat / 8 = 4 * g.x.p.set g.a g.b + 2 := by rw [idxc 16 (by decide) hr hw32]; lia
  rw [cells_eq, ← h14, show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 48#64 from rfl, stk48]
  xrun hk
  ·
    rename_i hk1
    rw [i16] at hk1
    have hM : g.x.Marked g.a g.b := hk1
    xcallHe hf with (⟨g.x.h, g.x.m, ((g.a, g.b), 2 + g.e.toNat)⟩ : WayArgs) (frame := F)
    case hd => decide
    case hmem =>
      simp only [farC, HCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      have e1 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e2 : s.regs.rsp.toBitVec - 16#64 - 32#64 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [e1, e2]
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; have h := hal; unfold Kraken.X64.Stack.EntryAligned at h; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      refine ⟨hok.rel, ⟨ha, hb, ?_⟩, h8, ?_⟩
      · show 2 + g.e.toNat < 256
        have := g.e.toNat_le; lia
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec + 2#32)).toNat % 2 ^ 8 = 2 + g.e.toNat
        rw [hcx]; exact tag2 g.e
    case hend => intro _ _ _ h; exact h.elim
    case hacc => exact hacc.1
    case hstk =>
      simp only [Reg64s.get64]
      refine ⟨hstr.within ?_, hstw.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hret =>
      intro s' hs'
      obtain ⟨hrcx, -⟩ := hs'
      have hrcx : s'.regs.rcx.toBitVec = BitVec.ofNat 64 (farW g.x.m[(((g.a, g.b), 2 + g.e.toNat) : Key)]?) := hrcx
      simp only [farC, callEntry, afterCall, Reg64s.get64, Reg64s.set64, MachineData.noMem]
      xrun hk
      xend
      refine pg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept ?_ ?_
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rcx.toBitVec)).toNat = _
        rw [hans, getP_far hget hM, hrcx]
        have := farW_le g.x.m[(((g.a, g.b), 2 + g.e.toNat) : Key)]?
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
      · rw [cells_eq, ← hsp, ← h14, stk48]
        simp only [HCells] at hm
        xsep hm
  ·
    rename_i hk1 _
    xend
    refine pg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ (by rw [cells_eq, ← hsp, ← h14, stk48]; exact hm)
    rw [hans]
    refine (getP_none hget (fun hM => ?_)).symm
    rw [i16] at hk1
    exact absurd hM (ne_of_beq hk1)

/-- **`pm_get_l` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem getL_meets_code {k : Nat} (hk : XInfixAt code k) (hf : farC.Meets 32 (Kraken.Labels.label! "pm_far")) : getLC.Meets 48 (Kraken.Labels.label! "pm_get_l") := by
  intro g R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts g R ra t).runs_label (fun | .entry => r_entry hk g R ra t | .mark => r_mark hk hf g R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk, hal⟩ hmem

end ConLecheX86.F2.Prove.Kept.PairGetL
