import ConLecheX86.F2.Prove.Kept.PairTwoC
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Kept (PairImg PairCells PairOK TowerCell)
open ConLecheX86.Prove.Kept.PmGet (key_eq adr_ex idx0 idxc set_lt towerQ tb_eq tb_ne ne_of_beq byte1 way_hit way_missK way_missT get_w0 get_w1 get_miss)

namespace ConLecheX86.F2.Prove.Kept.PairGet

open ConLecheX86.F2.Prove.Kept.PairHome ConLecheX86.F2.Prove.Kept.PairFar ConLecheX86.F2.Prove.Kept.PairTwo

def b0 : Program := ⸨prog|
pm_get:
  movq %rsi, %rdx
  shlq $32, %rdx
  orq %rdi, %rdx
  imulq $-1640531535, %rdx, %rax
  shrq $27, %rax
  andq 592(%r14), %rax
  addq 896(%r14), %rax
  movzbl 1240(%r14), %ecx
  cmpq %rdx, 0(%rax)
  jne pm_get__way1
  cmpb %cl, 9(%rax)
  jne pm_get__way1
  movzbl 8(%rax), %eax
  addl $1, %eax
  retq⸩

def b1 : Program := ⸨prog|
pm_get__way1:
  cmpq %rdx, 16(%rax)
  jne pm_get__mark
  cmpb %cl, 25(%rax)
  jne pm_get__miss
  movzbl 24(%rax), %eax
  addl $1, %eax
  retq⸩

def b2 : Program := ⸨prog|
pm_get__mark:
  cmpq $-1, 16(%rax)
  jne pm_get__miss
  movq %rdx, %r8
  subq $8, %rsp
  callq pm_far
  addq $8, %rsp
  movl %ecx, %eax
  retq⸩

def b3 : Program := ⸨prog|
pm_get__miss:
  xorl %eax, %eax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3

/-! ## The look's value -/

/-- No pair of handles has the mark's word. -/
theorem key_ne_mark {a b : Nat} (ha : a < 2 ^ 32 - 1) : PairImg.key a b ≠ markW := by
  intro h
  have h1 := congrArg (fun w : BitVec 64 => w.toNat % 2 ^ 32) h
  have h2 : markW.toNat % 2 ^ 32 = 2 ^ 32 - 1 := by decide
  simp only [PairImg.key, BitVec.toNat_ofNat] at h1
  rw [h2] at h1
  lia

/-- The sets answer: that is the look's answer. -/
theorem get_sets {x : Two} {e : Bool} {a b v : Nat} (h : x.p.get e a b = v) (hv : v ≠ 0) : x.get e a b = v := by
  unfold Two.get
  rw [ite_eq_right (fun hc => hv (h.symm.trans hc.1)), h]

/-- The sets do not answer and there is no mark. -/
theorem get_none {x : Two} {e : Bool} {a b : Nat} (h : x.p.get e a b = 0) (hm : ¬ x.Marked a b) : x.get e a b = 0 := by
  unfold Two.get
  rw [ite_eq_right (fun hc => hm hc.2), h]

/-- The sets do not answer and the second way is the mark: the second home's answer. -/
theorem get_far {x : Two} {e : Bool} {a b : Nat} (h : x.p.get e a b = 0) (hm : x.Marked a b) : x.get e a b = farW x.m[(((a, b), e.toNat) : Key)]? := by
  unfold Two.get
  rw [ite_eq_left ⟨h, hm⟩]

theorem farW_le (o : Option Bool) : farW o ≤ 2 := by
  cases o with
  | none => exact Nat.zero_le _
  | some r => cases r <;> decide

variable [XHost]

inductive Cut | entry | mark

/-- At `pm_get__mark`: the sets do not answer, the second way has another key; `rax` is the set, `rdx` the pair's word, `ecx` the tower. -/
def AtMark (g : GetArgs) (s : MachineData) : Prop :=
  g.x.OK ∧ g.a < 2 ^ 32 - 1 ∧ g.b < 2 ^ 32 ∧ g.x.p.get g.e g.a g.b = 0 ∧ s.regs.rdx.toBitVec = PairImg.key g.a g.b ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 g.e.toNat ∧
    s.regs.rax.toBitVec.toNat = g.x.p.base.toNat + 32 * g.x.p.set g.a g.b

def cuts (g : GetArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pm_get" | .mark => "pm_get__mark"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ getC.args g s ∧ getC.acc g s ∧ StackOK 48 s ∧ Kraken.X64.Stack.EntryAligned s
    | .mark => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ AtMark g s ∧ getC.acc g s ∧ StackOK 48 s ∧ Kraken.X64.Stack.EntryAligned s
  mem _ := fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 48) 48 ∗ (getC.pre g t.noMem ∗ R))
  meas
    | .entry => fun _ => 1
    | .mark => fun _ => 0

/-- A return: what the contract's outcome asks, from the result and the memory. -/
theorem pg_ret {g : GetArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : st.regs.rax.toBitVec.toNat = g.x.get g.e g.a g.b)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 48#64) 48 ∗
      ((g.x.Cells t.regs.r14.toBitVec ∗ TowerCell t.regs.r14.toBitVec g.e) ∗ R)) :
    getC.Outcome 48 g R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left ?_))) hm
  exact SepProp.pure_intro hres

omit [XHost] in
/-- A call with 8 bytes of room in front of it: the reservation of 48 bytes is the callee's 32, its return cell, the room. -/
theorem stk48 (r : BitVec 64) : memRegion (r - 48#64) 48 = (memRegion (r - 48#64) 32 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8) := by
  have e1 := memRegion_split (r - 48#64) 32 16 (by decide)
  have e2 := memRegion_split (r - 16#64) 8 8 (by decide)
  rw [show r - 48#64 + BitVec.ofNat 64 32 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e1
  rw [show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e2
  rw [show (48 : Nat) = 32 + 16 from rfl, e1, show (16 : Nat) = 8 + 8 from rfl, e2]

theorem getC_pre (g : GetArgs) (t : MachineData) : getC.pre g t = (((((t.regs.r14.toBitVec + 600#64) ↦₆₄ BitVec.ofNat 64 (59 - g.x.p.lg)) ∗ ((t.regs.r14.toBitVec + 896#64) ↦₆₄ g.x.p.base) ∗
    (g.x.p.base ↦₆₄* g.x.p.ws) ∗ ((t.regs.r14.toBitVec + 592#64) ↦₆₄ BitVec.ofNat 64 ((2 ^ g.x.p.lg - 1) * 32))) ∗ HCells t.regs.r14.toBitVec g.x.h) ∗
      ((t.regs.r14.toBitVec + 1240#64) ↦₆₄ BitVec.ofNat 64 g.e.toNat)) := rfl

/-- `pg_ret` with the cells opened. -/
theorem pg_ret' {g : GetArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : st.regs.rax.toBitVec.toNat = g.x.get g.e g.a g.b)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 48#64) 48 ∗ (getC.pre g t ∗ R)) :
    getC.Outcome 48 g R ra t ⟨st, ra⟩ := pg_ret hrsp hdf hsaved hkept hres hm

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (g : GetArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts g R ra t).Region (getC.Outcome 48 g R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hdi, ha1, hsi⟩, hacc, hstk, hal⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have ha : g.a < 2 ^ 32 := by lia
  have hb : g.b < 2 ^ 32 := hsi ▸ Nat.mod_lt _ (by decide)
  have hS : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hacc.1.1
  have hB : RdOK g.x.p.base (8 * g.x.p.ws.length) := RdOK.of_wr hacc.2
  have hrs : RdOK s.regs.rsp.toBitVec 8 := hstk.ret (by decide)
  have hpk := hok.pair
  have hlg := hpk.lg_le
  have hlen := hpk.len
  have hwrap := hpk.wrap
  have hset := set_lt g.x.p g.a g.b hlg
  have hj : 4 * g.x.p.set g.a g.b + 3 < g.x.p.ws.length := by rw [hlen]; unfold PairImg.n; lia
  rw [getC_pre]
  simp only [MachineData.noMem]
  rw [← h14]
  xrun hk
  rw [key_eq hdi ha hsi, towerQ]
  obtain ⟨o, hO, hr⟩ := adr_ex g.x.p g.a g.b hlg (by lia)
  rw [hO]; clear hO
  generalize g.x.p.base + o = r at hr ⊢
  have hw32 : g.x.p.base.toNat + 32 * g.x.p.set g.a g.b + 32 < 2 ^ 64 := by lia
  have i0 : (r - g.x.p.base).toNat / 8 = 4 * g.x.p.set g.a g.b := by rw [idx0 hr hw32]; lia
  have i8 : (r + 8#64 - g.x.p.base).toNat / 8 = 4 * g.x.p.set g.a g.b + 1 := by rw [idxc 8 (by decide) hr hw32]; lia
  have i9d : (r + 9#64 - g.x.p.base).toNat / 8 = 4 * g.x.p.set g.a g.b + 1 := by rw [idxc 9 (by decide) hr hw32]; lia
  have i9m : (r + 9#64 - g.x.p.base).toNat % 8 = 1 := by rw [idxc 9 (by decide) hr hw32]; lia
  have i16 : (r + 16#64 - g.x.p.base).toNat / 8 = 4 * g.x.p.set g.a g.b + 2 := by rw [idxc 16 (by decide) hr hw32]; lia
  have i24 : (r + 24#64 - g.x.p.base).toNat / 8 = 4 * g.x.p.set g.a g.b + 2 + 1 := by rw [idxc 24 (by decide) hr hw32]; lia
  have i25d : (r + 25#64 - g.x.p.base).toNat / 8 = 4 * g.x.p.set g.a g.b + 2 + 1 := by rw [idxc 25 (by decide) hr hw32]; lia
  have i25m : (r + 25#64 - g.x.p.base).toNat % 8 = 1 := by rw [idxc 25 (by decide) hr hw32]; lia
  have K0 : (g.x.p.ws.getD ((r - g.x.p.base).toNat / 8) 0#64 == PairImg.key g.a g.b) = false → g.x.p.wayRead (4 * g.x.p.set g.a g.b) g.e g.a g.b = none :=
    fun h => way_missK (by rw [i0] at h; exact ne_of_beq h)
  have T0 : (BitVec.setWidth 8 (g.x.p.ws.getD ((r + 9#64 - g.x.p.base).toNat / 8) 0#64 >>> (8 * ((r + 9#64 - g.x.p.base).toNat % 8))) ==
      BitVec.setWidth 8 (BitVec.ofNat 64 g.e.toNat)) = false → g.x.p.wayRead (4 * g.x.p.set g.a g.b) g.e g.a g.b = none :=
    fun h => way_missT (by rw [i9d, i9m] at h; exact tb_ne h)
  have K1 : (g.x.p.ws.getD ((r + 16#64 - g.x.p.base).toNat / 8) 0#64 == PairImg.key g.a g.b) = false → g.x.p.wayRead (4 * g.x.p.set g.a g.b + 2) g.e g.a g.b = none :=
    fun h => way_missK (by rw [i16] at h; exact ne_of_beq h)
  have T1 : (BitVec.setWidth 8 (g.x.p.ws.getD ((r + 25#64 - g.x.p.base).toNat / 8) 0#64 >>> (8 * ((r + 25#64 - g.x.p.base).toNat % 8))) ==
      BitVec.setWidth 8 (BitVec.ofNat 64 g.e.toNat)) = false → g.x.p.wayRead (4 * g.x.p.set g.a g.b + 2) g.e g.a g.b = none :=
    fun h => way_missT (by rw [i25d, i25m] at h; exact tb_ne h)
  have H1 : g.x.p.ws.getD ((r + 16#64 - g.x.p.base).toNat / 8) 0#64 = PairImg.key g.a g.b →
      BitVec.setWidth 8 (g.x.p.ws.getD ((r + 25#64 - g.x.p.base).toNat / 8) 0#64 >>> (8 * ((r + 25#64 - g.x.p.base).toNat % 8))) = BitVec.setWidth 8 (BitVec.ofNat 64 g.e.toNat) →
      g.x.p.wayRead (4 * g.x.p.set g.a g.b) g.e g.a g.b = none → g.x.p.get g.e g.a g.b = X86WP.Heap.fld (g.x.p.ws.getD ((r + 24#64 - g.x.p.base).toNat / 8) 0#64).toNat 0 8 + 1 :=
    fun h1 h2 h0 => by rw [i16] at h1; rw [i25d, i25m] at h2; rw [i24]; exact get_w1 h0 (way_hit h1 ((tb_eq _ _).mp h2))
  have M1 : g.x.p.ws.getD ((r + 16#64 - g.x.p.base).toNat / 8) 0#64 = PairImg.key g.a g.b → ¬ g.x.Marked g.a g.b :=
    fun h1 h2 => by rw [i16] at h1; exact key_ne_mark ha1 (h1.symm.trans h2)
  xrun hk
  ·
    rename_i hk0 ht0
    rw [i0] at hk0
    rw [i9d, i9m] at ht0
    xend
    refine pg_ret' (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ (by rw [getC_pre, ← hsp, ← h14]; exact hm)
    show (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 (g.x.p.ws.getD ((r + 8#64 - g.x.p.base).toNat / 8) 0#64)) + 1#32)).toNat = _
    rw [i8, byte1, get_sets (get_w0 (way_hit hk0 ((tb_eq _ _).mp ht0))) (Nat.succ_ne_zero _)]
  ·
    rename_i hk0 hk1
    xcut .mark
    · exact ⟨hsp, hsaved, hdf, hkept, ⟨hok, ha1, hb, get_miss (K0 hk0) (K1 hk1), rfl, rfl, hr⟩, hacc, hstk, hal⟩
    · rw [getC_pre]; simp only [MachineData.noMem]; rw [← h14]; exact hm
    all_goals decide
  ·
    rename_i hk0 hk1 ht1
    xend
    refine pg_ret' (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ (by rw [getC_pre, ← hsp, ← h14]; exact hm)
    show (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 (g.x.p.ws.getD ((r + 24#64 - g.x.p.base).toNat / 8) 0#64)) + 1#32)).toNat = _
    rw [byte1, get_sets (H1 hk1 ht1 (K0 hk0)) (Nat.succ_ne_zero _)]
  ·
    rename_i hk0 hk1 ht1 _
    xend
    refine pg_ret' (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ (by rw [getC_pre, ← hsp, ← h14]; exact hm)
    exact (get_none (get_miss (K0 hk0) (T1 ht1)) (M1 hk1)).symm
  ·
    rename_i hk0 ht0 hk1
    xcut .mark
    · exact ⟨hsp, hsaved, hdf, hkept, ⟨hok, ha1, hb, get_miss (T0 ht0) (K1 hk1), rfl, rfl, hr⟩, hacc, hstk, hal⟩
    · rw [getC_pre]; simp only [MachineData.noMem]; rw [← h14]; exact hm
    all_goals decide
  · rename_i hk0 ht0 hk1 ht1
    xend
    refine pg_ret' (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ (by rw [getC_pre, ← hsp, ← h14]; exact hm)
    show (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 (g.x.p.ws.getD ((r + 24#64 - g.x.p.base).toNat / 8) 0#64)) + 1#32)).toNat = _
    rw [byte1, get_sets (H1 hk1 ht1 (T0 ht0)) (Nat.succ_ne_zero _)]
  · rename_i hk0 ht0 hk1 ht1 _
    xend
    refine pg_ret' (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ (by rw [getC_pre, ← hsp, ← h14]; exact hm)
    exact (get_none (get_miss (T0 ht0) (T1 ht1)) (M1 hk1)).symm

set_option maxHeartbeats 1000000 in
theorem r_mark {k : Nat} (hk : XInfixAt code k) (hf : farC.Meets 32 (Kraken.Labels.label! "pm_far")) (g : GetArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts g R ra t).Region (getC.Outcome 48 g R ra t) .mark := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, ha1, hb, hget, hdx, hcx, hr⟩, hacc, hstk, hal⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have ha : g.a < 2 ^ 32 := by lia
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
  rw [getC_pre]
  simp only [MachineData.noMem]
  rw [← h14, show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 48#64 from rfl, stk48]
  xrun hk
  ·
    rename_i hk1
    rw [i16] at hk1
    have hM : g.x.Marked g.a g.b := hk1
    xcallHe hf with (⟨g.x.h, g.x.m, ((g.a, g.b), g.e.toNat)⟩ : WayArgs) (frame := F)
    case hd => decide
    case hmem =>
      simp only [farC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      have e1 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e2 : s.regs.rsp.toBitVec - 16#64 - 32#64 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [e1, e2]
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; have h := hal; unfold Kraken.X64.Stack.EntryAligned at h; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      refine ⟨hok.rel, ⟨ha, hb, ?_⟩, hdx, ?_⟩
      · exact Nat.lt_of_le_of_lt g.e.toNat_le (by decide)
      · show s.regs.rcx.toBitVec.toNat % 2 ^ 8 = g.e.toNat
        rw [hcx]; cases g.e <;> rfl
    case hend => intro _ _ _ h; exact h.elim
    case hacc => exact hacc.1
    case hstk =>
      simp only [Reg64s.get64]
      refine ⟨hstr.within ?_, hstw.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hret =>
      intro s' hs'
      obtain ⟨hrcx, -⟩ := hs'
      have hrcx : s'.regs.rcx.toBitVec = BitVec.ofNat 64 (farW g.x.m[(((g.a, g.b), g.e.toNat) : Key)]?) := hrcx
      simp only [farC, callEntry, afterCall, Reg64s.get64, Reg64s.set64, MachineData.noMem]
      xrun hk
      xend
      refine pg_ret' (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept ?_ ?_
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rcx.toBitVec)).toNat = _
        rw [get_far hget hM, hrcx]
        have := farW_le g.x.m[(((g.a, g.b), g.e.toNat) : Key)]?
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
      · rw [getC_pre, ← hsp, ← h14, stk48]
        xsep hm
  ·
    rename_i hk1 _
    xend
    refine pg_ret' (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ (by rw [getC_pre, ← hsp, ← h14, stk48]; exact hm)
    refine (get_none hget (fun hM => ?_)).symm
    rw [i16] at hk1
    exact absurd hM (ne_of_beq hk1)

/-- **`pm_get` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem get_meets_code {k : Nat} (hk : XInfixAt code k) (hf : farC.Meets 32 (Kraken.Labels.label! "pm_far")) : getC.Meets 48 (Kraken.Labels.label! "pm_get") := by
  intro g R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts g R ra t).runs_label (fun | .entry => r_entry hk g R ra t | .mark => r_mark hk hf g R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk, hal⟩ hmem

end ConLecheX86.F2.Prove.Kept.PairGet
