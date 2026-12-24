import ConLecheX86.F2.Prove.Env.PopLemmas
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Env.PopTo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env

open_if_ns ConLecheX86.F2.Prove.Env

theorem ogen_inc (g : Nat) : BitVec.ofNat 32 g + 1#32 = BitVec.ofNat 32 (g + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

def b0 : Program := ⸨prog|
ovl_pop_to:
  movq 536(%r14), %r9
  cmpq %rdi, %r9
  jbe ovl_pop_to__end
  movq 1448(%r14), %rsi
  movq %r9, %r11
  shlq $4, %r11
  addq 1400(%r14), %r11⸩

def b1 : Program := ⸨prog|
ovl_pop_to__loop:
  subq $16, %r11
  subq $1, %r9
  movq (%r11), %r8
  movl 8(%r11), %ecx
  andl $2097151, %ecx
  movq %r8, (%rsi,%rcx,8)
  cmpq %rdi, %r9
  jne ovl_pop_to__loop
  movq %r9, 536(%r14)
  addl $1, 528(%r14)
  addl $1, 3860(%r14)
  movl $0, 3856(%r14)⸩

def b2 : Program := ⸨prog|
ovl_pop_to__end:
  testq %r9, %r9
  jne ovl_pop_to__ret
  movq 1392(%r14), %rax
  movq %rax, 544(%r14)⸩

def b3 : Program := ⸨prog|
ovl_pop_to__ret:
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3

/-! ## The cut table -/

/-- OVLMAP while the loop is at entry `j` (pushes `0 .. j` still applied). -/
def loopImg (e : EnvImg) (j : Nat) : EnvImg := { e with mws := mapAt e (j + 1) }

inductive Cut | entry | loop (j : Nat)

variable [XHost]

/-- The access facts at the loop's cut: the state block and the store at `r15`/`r14`, the four areas, the return
cell. -/
def CutAcc (x : PopArgs) (s : MachineData) : Prop :=
  StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∧ EnvAcc x.e ∧ RdOK s.regs.rsp.toBitVec 8

def LoopRegs (x : PopArgs) (t : MachineData) (j : Nat) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rdi.toBitVec.toNat = x.k ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 (j + 1) ∧
  s.regs.r11.toBitVec = x.e.ob + BitVec.ofNat 64 (16 * (j + 1)) ∧ s.regs.rsi.toBitVec = x.e.mb ∧
  x.k < j + 1 ∧ j + 1 ≤ x.e.n

def cuts (x : PopArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ovl_pop_to" | .loop _ => "ovl_pop_to__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        ovlPopToC.args x s ∧ ovlPopToC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .loop j => fun s => LoopRegs x t j s ∧ CutAcc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (ovlPopToC.pre x t.noMem ∗ R))
    | .loop j => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗
          EnvCells s.regs.r14.toBitVec (loopImg x.e j) ∗
          ((s.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.g) ∗
          ((s.regs.r14.toBitVec + 3856#64) ↦₃₂ BitVec.ofNat 32 x.r) ∗ ((s.regs.r14.toBitVec + 3860#64) ↦₃₂ BitVec.ofNat 32 x.p)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop j => fun _ => j

theorem ovlPopToC_pre (x : PopArgs) (t : MachineData) :
    ovlPopToC.pre x t = StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      EnvCells t.regs.r14.toBitVec x.e ∗
      ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.g) ∗
      ((t.regs.r14.toBitVec + 3856#64) ↦₃₂ BitVec.ofNat 32 x.r) ∗ ((t.regs.r14.toBitVec + 3860#64) ↦₃₂ BitVec.ofNat 32 x.p) := rfl

/-! ## Machine words -/

omit [XHost] in
theorem ult_nat {r : BitVec 64} {k n : Nat} (hr : r.toNat = k) (hn : n < 2 ^ 64) :
    r.ult (BitVec.ofNat 64 n) = decide (k < n) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, hr]

omit [XHost] in
theorem ofNat_inj' {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

omit [XHost] in
theorem ne_of_beq_false {a b : BitVec 64} (h : (a == b) = false) : a ≠ b := by
  intro he; rw [he] at h; simp at h

omit [XHost] in
theorem bv_of_toNat {r : BitVec 64} {k : Nat} (hr : r.toNat = k) : r = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq; rw [hr, BitVec.toNat_ofNat]; have := r.isLt; omega

omit [XHost] in
theorem sub1_ofNat (j : Nat) : BitVec.ofNat 64 (j + 1) - 1#64 = BitVec.ofNat 64 j := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem shl4_ofNat (n : Nat) : BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

omit [XHost] in
theorem r11_step (ob : BitVec 64) (j : Nat) :
    ob + BitVec.ofNat 64 (16 * (j + 1)) - 16#64 = ob + BitVec.ofNat 64 (16 * j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem add_ofNat_mul_zero (b : BitVec 64) : b + BitVec.ofNat 64 (8 * 0) = b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mul_zero, Nat.zero_mod, Nat.add_zero]
  exact Nat.mod_eq_of_lt b.isLt

/-- A return of `ovl_pop_to`: the contract's outcome, from the view after the pop and the memory. -/
theorem pop_ret {x : PopArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hrep : EnvRep x.st x.V x.img x.e)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
        EnvCells t.regs.r14.toBitVec (popImg x.e x.k) ∗
        ((t.regs.r14.toBitVec + 528#64) ↦₃₂
          BitVec.ofNat 32 (if x.k < x.e.n then x.g + 1 else x.g)) ∗
        ((t.regs.r14.toBitVec + 3856#64) ↦₃₂ BitVec.ofNat 32 (if x.k < x.e.n then ConLecheX86.F2.Prove.Kept.PairHome.hBound else x.r)) ∗ ((t.regs.r14.toBitVec + 3860#64) ↦₃₂ BitVec.ofNat 32 (if x.k < x.e.n then x.p + 1 else x.p))) ∗ R)) :
    ovlPopToC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [ovlPopToC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left ?_)) hm
  exact SepProp.pure_intro (hrep.pop x.k)

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : PopArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (ovlPopToC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hrep, hdi⟩, ⟨hsacc, heacc⟩, hrS⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hsacc
  obtain ⟨hwE, hwO, hwM, hwR⟩ := heacc
  rw [ovlPopToC_pre]
  simp only [StoreCells2, HotCells, EnvCells]
  rw [← h14, ← h15]
  have hnle := hrep.n_le
  simp only [COVL] at hnle
  xrun hk
  ·
    have hlt : s.regs.rdi.toBitVec.ult (BitVec.ofNat 64 x.e.n) = true := by assumption
    rw [ult_nat hdi (by omega)] at hlt
    simp only [decide_eq_true_eq] at hlt
    have hn1 : 1 ≤ x.e.n := by omega
    xcut (.loop (x.e.n - 1))
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, ?_, ?_, rfl, by omega, by omega⟩,
        ⟨hwS, hwB, hwA, hwL, hwP⟩, ⟨hwE, hwO, hwM, hwR⟩, hrS⟩
      · show BitVec.ofNat 64 x.e.n = BitVec.ofNat 64 (x.e.n - 1 + 1)
        rw [Nat.sub_add_cancel hn1]
      · show x.e.ob + BitVec.ofNat 64 x.e.n <<< 4 = x.e.ob + BitVec.ofNat 64 (16 * (x.e.n - 1 + 1))
        rw [shl4_ofNat, Nat.sub_add_cancel hn1]
    · simp only [StoreCells2, HotCells, EnvCells, loopImg]
      rw [Nat.sub_add_cancel hn1, ← hrep.map]
      xsep hm
    · omega
  ·
    have hge : s.regs.rdi.toBitVec.ult (BitVec.ofNat 64 x.e.n) = false := by assumption
    have hnz : (BitVec.ofNat 64 x.e.n == 0#64) = false := by assumption
    rw [ult_nat hdi (by omega)] at hge
    simp only [decide_eq_false_iff_not] at hge
    have hN0 : x.e.n ≠ 0 := fun h0 => ne_of_beq_false hnz (by rw [h0])
    have hmin : min x.k x.e.n = x.e.n := by omega
    have hite : (if x.e.n = 0 then 0 else x.e.rt) = x.e.rt := by simp [hN0]
    have hnlt : ¬ (x.k < x.e.n) := by omega
    have hgen : (if x.k < x.e.n then x.g + 1 else x.g) = x.g := by simp [hnlt]
    have hroom : (if x.k < x.e.n then ConLecheX86.F2.Prove.Kept.PairHome.hBound else x.r) = x.r := by simp [hnlt]
    have hnum : (if x.k < x.e.n then x.p + 1 else x.p) = x.p := by simp [hnlt]
    xend
    refine pop_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩
      hkept hrep ?_
    show m ⊨ _
    rw [← hsp, ← h14, ← h15]
    simp only [StoreCells2, HotCells, EnvCells, popImg, hmin, ← hrep.map, hite, hgen, hroom, hnum]
    xsep hm
  ·
    have hge : s.regs.rdi.toBitVec.ult (BitVec.ofNat 64 x.e.n) = false := by assumption
    have hz : BitVec.ofNat 64 x.e.n = 0#64 := by assumption
    rw [ult_nat hdi (by omega)] at hge
    simp only [decide_eq_false_iff_not] at hge
    have hN0 : x.e.n = 0 := ofNat_inj' (by omega) (by decide) hz
    have hmin : min x.k x.e.n = x.e.n := by omega
    have hite : (if x.e.n = 0 then 0 else x.e.rt) = 0 := by simp [hN0]
    have hnlt : ¬ (x.k < x.e.n) := by omega
    have hgen : (if x.k < x.e.n then x.g + 1 else x.g) = x.g := by simp [hnlt]
    have hroom : (if x.k < x.e.n then ConLecheX86.F2.Prove.Kept.PairHome.hBound else x.r) = x.r := by simp [hnlt]
    have hnum : (if x.k < x.e.n then x.p + 1 else x.p) = x.p := by simp [hnlt]
    xend
    refine pop_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩
      hkept hrep ?_
    show m ⊨ _
    rw [← hsp, ← h14, ← h15]
    simp only [StoreCells2, HotCells, EnvCells, popImg, hmin, ← hrep.map, hite, hgen, hroom, hnum, ConLecheX86.F2.Prove.Kept.PairHome.bound_w, add_ofNat_mul_zero]
    xsep hm

theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : PopArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (j : Nat) (hrep : EnvRep x.st x.V x.img x.e) :
    (cuts x R ra t).Region (ovlPopToC.Outcome 0 x R ra t) (.loop j) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hr9, hr11, hrsi, hkj, hjn⟩, ⟨hwS, hwB, hwA, hwL, hwP⟩,
    ⟨hwE, hwO, hwM, hwR⟩, hrS⟩ := hpre
  have hnle := hrep.n_le
  have hol := hrep.ows_len
  have hml : (mapAt x.e (j + 1)).length = 2097152 := mapAt_length _ _
  simp only [COVL] at hnle hol
  have hr11n : s.regs.r11.toBitVec.toNat = (x.e.ob.toNat + 16 * (j + 1)) % 2 ^ 64 := by
    rw [hr11, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hrsin : s.regs.rsi.toBitVec.toNat = x.e.mb.toNat := by rw [hrsi]
  have hj : j < x.e.n := by omega
  obtain ⟨hslot, -, -⟩ := hrep.probe j hj
  rw [entSlot_eq] at hslot
  have hi0 : (s.regs.r11.toBitVec - 16#64 - x.e.ob).toNat / 8 = 2 * j := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hi1 : (s.regs.r11.toBitVec - 8#64 - x.e.ob).toNat / 8 = 2 * j + 1 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  simp only [StoreCells2, HotCells, EnvCells, loopImg]
  xstep 6
  rw [hi0, hi1, slot_mask _ hslot]
  have hsl : fld (x.e.ows.getD (2 * j + 1) 0#64) 0 32 < 2097152 := hslot
  have hmw : x.e.mws.length = 2097152 := hrep.mws_len
  have hst : (s.regs.rsi.toBitVec + BitVec.ofNat 64 (fld (x.e.ows.getD (2 * j + 1) 0#64) 0 32) * 8#64 -
      x.e.mb).toNat / 8 = fld (x.e.ows.getD (2 * j + 1) 0#64) 0 32 := by
    rw [hrsi]
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have := x.e.mb.isLt
    omega
  xstep 1
  rw [hst, ← entSlot_eq, ← entPrev_eq, mapAt_restore hrep hj]
  have hdi' := bv_of_toNat hdi
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  xrun hk
  ·
    have hne : (s.regs.r9.toBitVec - 1#64 == s.regs.rdi.toBitVec) = false := by assumption
    rw [hr9, sub1_ofNat, hdi'] at hne
    have hjk : j ≠ x.k := fun h => ne_of_beq_false hne (by rw [h])
    have hj1 : 1 ≤ j := by omega
    xcut (.loop (j - 1))
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, ?_, ?_, hrsi, by omega, by omega⟩,
        ⟨hwS, hwB, hwA, hwL, hwP⟩, ⟨hwE, hwO, hwM, hwR⟩, hrS⟩
      · show s.regs.r9.toBitVec - 1#64 = BitVec.ofNat 64 (j - 1 + 1)
        rw [hr9, sub1_ofNat, Nat.sub_add_cancel hj1]
      · show s.regs.r11.toBitVec - 16#64 = x.e.ob + BitVec.ofNat 64 (16 * (j - 1 + 1))
        rw [hr11, r11_step, Nat.sub_add_cancel hj1]
    · simp only [StoreCells2, HotCells, EnvCells, loopImg]
      rw [Nat.sub_add_cancel hj1]
      xsep hm
    · omega
  ·
    have heq : s.regs.r9.toBitVec - 1#64 = s.regs.rdi.toBitVec := by assumption
    have hnz : (s.regs.r9.toBitVec - 1#64 == 0#64) = false := by assumption
    rw [hr9, sub1_ofNat, hdi'] at heq
    rw [hr9, sub1_ofNat] at hnz
    have hjk : j = x.k := ofNat_inj' (by omega) (by omega) heq
    have hj0 : j ≠ 0 := fun h0 => ne_of_beq_false hnz (by rw [h0])
    subst hjk
    have hmin : min x.k x.e.n = x.k := by omega
    have hite : (if x.k = 0 then 0 else x.e.rt) = x.e.rt := by simp [hj0]
    have hlt : x.k < x.e.n := by omega
    have hgen : (if x.k < x.e.n then x.g + 1 else x.g) = x.g + 1 := by simp [hlt]
    have hroom : (if x.k < x.e.n then ConLecheX86.F2.Prove.Kept.PairHome.hBound else x.r) = ConLecheX86.F2.Prove.Kept.PairHome.hBound := by rw [if_pos hlt]
    have hnum : (if x.k < x.e.n then x.p + 1 else x.p) = x.p + 1 := by simp [hlt]
    xstep 1
    xend
    rw [hr9, sub1_ofNat] at hm
    rw [ogen_inc x.g, ogen_inc x.p] at hm
    refine pop_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩
      hkept hrep ?_
    show m ⊨ _
    rw [← hsp, ← h14, ← h15]
    simp only [StoreCells2, HotCells, EnvCells, popImg, hmin, hite, hgen, hroom, hnum, ConLecheX86.F2.Prove.Kept.PairHome.bound_w]
    xsep hm
  ·
    have heq : s.regs.r9.toBitVec - 1#64 = s.regs.rdi.toBitVec := by assumption
    have hz : s.regs.r9.toBitVec - 1#64 = 0#64 := by assumption
    rw [hr9, sub1_ofNat, hdi'] at heq
    rw [hr9, sub1_ofNat] at hz
    have hjk : j = x.k := ofNat_inj' (by omega) (by omega) heq
    have hj0 : j = 0 := ofNat_inj' (by omega) (by decide) hz
    subst hjk
    have hmin : min x.k x.e.n = x.k := by omega
    have hite : (if x.k = 0 then 0 else x.e.rt) = 0 := by simp [hj0]
    have hlt : x.k < x.e.n := by omega
    have hgen : (if x.k < x.e.n then x.g + 1 else x.g) = x.g + 1 := by simp [hlt]
    have hroom : (if x.k < x.e.n then ConLecheX86.F2.Prove.Kept.PairHome.hBound else x.r) = ConLecheX86.F2.Prove.Kept.PairHome.hBound := by rw [if_pos hlt]
    have hnum : (if x.k < x.e.n then x.p + 1 else x.p) = x.p + 1 := by simp [hlt]
    xstep 1
    xend
    rw [hr9, sub1_ofNat] at hm
    rw [ogen_inc x.g, ogen_inc x.p] at hm
    refine pop_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩
      hkept hrep ?_
    show m ⊨ _
    rw [← hsp, ← h14, ← h15]
    simp only [StoreCells2, HotCells, EnvCells, popImg, hmin, hite, hgen, hroom, hnum, ConLecheX86.F2.Prove.Kept.PairHome.bound_w, add_ofNat_mul_zero]
    xsep hm

/-- **`ovl_pop_to` meets its contract** on every host that holds its code, at every placement `k`: the
composition of the two regions. -/
theorem ovlPopTo_meets_code {k : Nat} (hk : XInfixAt code k) :
    ovlPopToC.Meets 0 (Kraken.Labels.label! "ovl_pop_to") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  have hrep : EnvRep x.st x.V x.img x.e := hargs.2.1
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop j => r_loop hk x R ra t j hrep)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

end ConLecheX86.F2.Prove.Env.PopTo

namespace ConLecheX86.F2.Prove.Env
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env

end ConLecheX86.F2.Prove.Env
