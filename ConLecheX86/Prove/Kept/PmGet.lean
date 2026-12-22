import ConLecheX86.Prove.Kept.PmGetC
import X86WP.Heap.FldSimp
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86Text.F8Tower1

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Kept.PmGet

def b0 : Program := ⸨prog|
pm_get:
  movq %rsi, %rdx
  shlq $32, %rdx
  orq %rdi, %rdx
  movabsq $11400714819323198485, %rax
  imulq %rdx, %rax
  movzbl 600(%r14), %ecx
  shrq %cl, %rax
  andq $-32, %rax
  addq 896(%r14), %rax
  movzbl 1240(%r14), %ecx
  cmpq %rdx, 0(%rax)
  jne pm_get__way1
  cmpb %cl, 9(%rax)
  jne pm_get__way1
  movzbl 8(%rax), %eax
  retq⸩

def b1 : Program := ⸨prog|
pm_get__way1:
  cmpq %rdx, 16(%rax)
  jne pm_get__miss
  cmpb %cl, 25(%rax)
  jne pm_get__miss
  movzbl 24(%rax), %eax
  retq⸩

def b2 : Program := ⸨prog|
pm_get__miss:
  xorl %eax, %eax
  retq⸩

def code : Program := b0 ++ b1 ++ b2

variable [XHost]

inductive Cut | entry

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pm_get"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        pmGetC.args x s ∧ pmGetC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (pmGetC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

/-- A return: what the contract's outcome asks, from the result and the memory. -/
theorem pg_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec.toNat = x.p.get x.e x.a x.b)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((PairCells t.regs.r14.toBitVec x.p ∗ TowerCell t.regs.r14.toBitVec x.e) ∗ R)) :
    pmGetC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [pmGetC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left ?_)) hm
  exact SepProp.pure_intro hres

omit [XHost] in
theorem key_eq {rsi rdi : BitVec 64} {a b : Nat} (hdi : rdi.toNat = a) (ha : a < 2 ^ 32)
    (hsi : rsi.toNat % 2 ^ 32 = b) : rsi <<< 32 ||| rdi = PairImg.key a b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, PairImg.key, BitVec.toNat_ofNat, hdi]
  have hb : b < 2 ^ 32 := hsi ▸ Nat.mod_lt _ (by decide)
  have h1 : rsi.toNat <<< 32 % 2 ^ 64 = 2 ^ 32 * b := by
    rw [Nat.shiftLeft_eq, ← hsi, Nat.mul_comm rsi.toNat]
    rw [show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by decide, Nat.mul_mod_mul_left]
  rw [h1, ← Nat.two_pow_add_eq_or_of_lt ha, Nat.mod_eq_of_lt (by omega)]
  omega

omit [XHost] in
theorem cnt_eq {lg : Nat} (hlg : lg ≤ 26) :
    (BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.setWidth 8 (BitVec.ofNat 64 (59 - lg)))))).toNat &&& 63 = 59 - lg := by
  rw [show (63 : Nat) = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  omega

omit [XHost] in
theorem and_m32 (y : BitVec 64) : (y &&& 18446744073709551584#64).toNat = 32 * (y.toNat / 32) := by
  rw [show (18446744073709551584#64 : BitVec 64) = BitVec.allOnes 64 <<< 5 by decide,
    ← BitVec.shiftLeft_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have := y.isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

omit [XHost] in
theorem off_eq {lg : Nat} (hlg : lg ≤ 26) (y : BitVec 64) :
    ((y >>> (59 - lg)) &&& 18446744073709551584#64).toNat = 32 * (y.toNat / 2 ^ (64 - lg)) := by
  rw [and_m32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  rw [show 2 ^ (64 - lg) = 2 ^ (59 - lg) * 32 by
    rw [show (32 : Nat) = 2 ^ 5 by decide, ← Nat.pow_add]; congr 1; omega]

omit [XHost] in
theorem set_lt (p : PairImg) (a b : Nat) (hlg : p.lg ≤ 26) : p.set a b < 2 ^ p.lg := by
  unfold PairImg.set
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
    show p.lg + (64 - p.lg) = 64 by omega]
  exact (HC * PairImg.key a b).isLt

omit [XHost] in
theorem towerQ (e : Bool) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.ofNat 64 e.toNat))) =
      BitVec.ofNat 64 e.toNat := by
  cases e <;> decide

omit [XHost] in
theorem idxc {r base : BitVec 64} {j : Nat} (c : Nat) (hc : c < 32)
    (hr : r.toNat = base.toNat + 32 * j) (hw : base.toNat + 32 * j + 32 < 2 ^ 64) :
    (r + BitVec.ofNat 64 c - base).toNat = 32 * j + c := by
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hr]
  have := base.isLt
  omega

omit [XHost] in
theorem idx0 {r base : BitVec 64} {j : Nat}
    (hr : r.toNat = base.toNat + 32 * j) (hw : base.toNat + 32 * j + 32 < 2 ^ 64) :
    (r - base).toNat = 32 * j := by
  rw [BitVec.toNat_sub, hr]
  have := base.isLt
  omega

omit [XHost] in
theorem tb_eq (w : BitVec 64) (e : Bool) :
    BitVec.setWidth 8 (w >>> (8 * 1)) = BitVec.setWidth 8 (BitVec.ofNat 64 e.toNat) ↔
      X86WP.Heap.fld w.toNat 8 8 = e.toNat := by
  rw [BitVec.toNat_eq]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    X86WP.Heap.fld, Nat.mul_one]
  have := Bool.toNat_le e
  constructor <;> intro h <;> omega

omit [XHost] in
theorem ne_of_beq {n : Nat} {w v : BitVec n} (h : (w == v) = false) : w ≠ v := fun h' => by
  rw [h', beq_self_eq_true] at h; exact Bool.noConfusion h

omit [XHost] in
theorem tb_ne {w : BitVec 64} {e : Bool}
    (h : (BitVec.setWidth 8 (w >>> (8 * 1)) == BitVec.setWidth 8 (BitVec.ofNat 64 e.toNat)) = false) :
    X86WP.Heap.fld w.toNat 8 8 ≠ e.toNat := fun h' => ne_of_beq h ((tb_eq w e).mpr h')

omit [XHost] in
theorem byte0 (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 w))).toNat = X86WP.Heap.fld w.toNat 0 8 := by
  simp only [BitVec.toNat_setWidth, X86WP.Heap.fld, Nat.pow_zero, Nat.div_one]
  omega

omit [XHost] in
theorem way_hit {p : PairImg} {o : Nat} {e : Bool} {a b : Nat} (hk : p.ws.getD o 0#64 = PairImg.key a b)
    (ht : X86WP.Heap.fld (p.ws.getD (o + 1) 0#64).toNat 8 8 = e.toNat) :
    p.wayRead o e a b = some (X86WP.Heap.fld (p.ws.getD (o + 1) 0#64).toNat 0 8) := by
  unfold PairImg.wayRead PairImg.word; rw [ite_eq_left ⟨hk, ht⟩]

omit [XHost] in
theorem way_missK {p : PairImg} {o : Nat} {e : Bool} {a b : Nat} (hk : p.ws.getD o 0#64 ≠ PairImg.key a b) :
    p.wayRead o e a b = none := by
  unfold PairImg.wayRead PairImg.word; rw [ite_eq_right (fun h => hk h.1)]

omit [XHost] in
theorem way_missT {p : PairImg} {o : Nat} {e : Bool} {a b : Nat}
    (ht : X86WP.Heap.fld (p.ws.getD (o + 1) 0#64).toNat 8 8 ≠ e.toNat) :
    p.wayRead o e a b = none := by
  unfold PairImg.wayRead PairImg.word; rw [ite_eq_right (fun h => ht h.2)]

omit [XHost] in
theorem get_w0 {p : PairImg} {e : Bool} {a b v : Nat} (h : p.wayRead (4 * p.set a b) e a b = some v) :
    p.get e a b = v := by
  unfold PairImg.get; rw [h]

omit [XHost] in
theorem get_w1 {p : PairImg} {e : Bool} {a b v : Nat} (h0 : p.wayRead (4 * p.set a b) e a b = none)
    (h : p.wayRead (4 * p.set a b + 2) e a b = some v) : p.get e a b = v := by
  unfold PairImg.get; rw [h0, h]

omit [XHost] in
theorem get_miss {p : PairImg} {e : Bool} {a b : Nat} (h0 : p.wayRead (4 * p.set a b) e a b = none)
    (h1 : p.wayRead (4 * p.set a b + 2) e a b = none) : p.get e a b = 0 := by
  unfold PairImg.get; rw [h0, h1]

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (pmGetC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hdi, ha, hsi⟩, ⟨hS, hB⟩, hrs⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [pmGetC_pre]
  simp only [PairCells, TowerCell]
  rw [← h14]
  have hlg := hok.lg_le
  have hlen := hok.len
  have hwrap := hok.wrap
  have hset := set_lt x.p x.a x.b hlg
  have hj : 4 * x.p.set x.a x.b + 3 < x.p.ws.length := by
    rw [hlen]; unfold PairImg.n; omega
  xrun hk
  rw [key_eq hdi ha hsi, cnt_eq hlg, towerQ]
  generalize hR : x.p.base + ((11400714819323198485#64 * PairImg.key x.a x.b) >>> (59 - x.p.lg) &&&
    18446744073709551584#64) = r
  have hr : r.toNat = x.p.base.toNat + 32 * x.p.set x.a x.b := by
    rw [← hR, BitVec.toNat_add, off_eq hlg]
    show (x.p.base.toNat + 32 * ((HC * PairImg.key x.a x.b).toNat / 2 ^ (64 - x.p.lg))) % 2 ^ 64 = _
    unfold PairImg.set
    rw [Nat.mod_eq_of_lt (by unfold PairImg.set at hj; omega)]
  clear hR
  have hw32 : x.p.base.toNat + 32 * x.p.set x.a x.b + 32 < 2 ^ 64 := by omega
  have i0 : (r - x.p.base).toNat / 8 = 4 * x.p.set x.a x.b := by rw [idx0 hr hw32]; omega
  have i8 : (r + 8#64 - x.p.base).toNat / 8 = 4 * x.p.set x.a x.b + 1 := by
    rw [idxc 8 (by decide) hr hw32]; omega
  have i9d : (r + 9#64 - x.p.base).toNat / 8 = 4 * x.p.set x.a x.b + 1 := by
    rw [idxc 9 (by decide) hr hw32]; omega
  have i9m : (r + 9#64 - x.p.base).toNat % 8 = 1 := by rw [idxc 9 (by decide) hr hw32]; omega
  have i16 : (r + 16#64 - x.p.base).toNat / 8 = 4 * x.p.set x.a x.b + 2 := by
    rw [idxc 16 (by decide) hr hw32]; omega
  have i24 : (r + 24#64 - x.p.base).toNat / 8 = 4 * x.p.set x.a x.b + 2 + 1 := by
    rw [idxc 24 (by decide) hr hw32]; omega
  have i25d : (r + 25#64 - x.p.base).toNat / 8 = 4 * x.p.set x.a x.b + 2 + 1 := by
    rw [idxc 25 (by decide) hr hw32]; omega
  have i25m : (r + 25#64 - x.p.base).toNat % 8 = 1 := by rw [idxc 25 (by decide) hr hw32]; omega
  xrun hk
  ·
    have hk0 : x.p.ws.getD ((r - x.p.base).toNat / 8) 0#64 = PairImg.key x.a x.b := by assumption
    have ht0 : BitVec.setWidth 8 (x.p.ws.getD ((r + 9#64 - x.p.base).toNat / 8) 0#64 >>>
        (8 * ((r + 9#64 - x.p.base).toNat % 8))) = BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) := by
      assumption
    rw [i0] at hk0
    rw [i9d, i9m] at ht0
    xend
    refine pg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ?_ ?_
    · show (BitVec.setWidth 64 (BitVec.setWidth 32
        (BitVec.setWidth 8 (x.p.ws.getD ((r + 8#64 - x.p.base).toNat / 8) 0#64)))).toNat = _
      rw [i8, byte0, get_w0 (way_hit hk0 ((tb_eq _ _).mp ht0))]
    · rw [hsp, h14] at hm; simp only [PairCells, TowerCell]; xsep hm
  ·
    have hk0 : (x.p.ws.getD ((r - x.p.base).toNat / 8) 0#64 == PairImg.key x.a x.b) = false := by
      assumption
    have hk1 : x.p.ws.getD ((r + 16#64 - x.p.base).toNat / 8) 0#64 = PairImg.key x.a x.b := by
      assumption
    have ht1 : BitVec.setWidth 8 (x.p.ws.getD ((r + 25#64 - x.p.base).toNat / 8) 0#64 >>>
        (8 * ((r + 25#64 - x.p.base).toNat % 8))) = BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) := by
      assumption
    rw [i0] at hk0
    rw [i16] at hk1
    rw [i25d, i25m] at ht1
    have h0 := way_missK (ne_of_beq hk0) (p := x.p) (e := x.e)
    xend
    refine pg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ?_ ?_
    · show (BitVec.setWidth 64 (BitVec.setWidth 32
        (BitVec.setWidth 8 (x.p.ws.getD ((r + 24#64 - x.p.base).toNat / 8) 0#64)))).toNat = _
      rw [i24, byte0, get_w1 h0 (way_hit hk1 ((tb_eq _ _).mp ht1))]
    · rw [hsp, h14] at hm; simp only [PairCells, TowerCell]; xsep hm
  ·
    have hk0 : (x.p.ws.getD ((r - x.p.base).toNat / 8) 0#64 == PairImg.key x.a x.b) = false := by
      assumption
    have hk1 : (x.p.ws.getD ((r + 16#64 - x.p.base).toNat / 8) 0#64 == PairImg.key x.a x.b) = false := by
      assumption
    rw [i0] at hk0
    rw [i16] at hk1
    have h0 := way_missK (ne_of_beq hk0) (p := x.p) (e := x.e)
    have h1 := way_missK (ne_of_beq hk1) (p := x.p) (e := x.e)
    xend
    refine pg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ?_ ?_
    · show (0#64 : BitVec 64).toNat = _
      rw [get_miss h0 h1] <;> rfl
    · rw [hsp, h14] at hm; simp only [PairCells, TowerCell]; xsep hm
  ·
    have hk0 : (x.p.ws.getD ((r - x.p.base).toNat / 8) 0#64 == PairImg.key x.a x.b) = false := by
      assumption
    have ht1 : (BitVec.setWidth 8 (x.p.ws.getD ((r + 25#64 - x.p.base).toNat / 8) 0#64 >>>
        (8 * ((r + 25#64 - x.p.base).toNat % 8))) == BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat)) = false := by
      assumption
    rw [i0] at hk0
    rw [i25d, i25m] at ht1
    have h0 := way_missK (ne_of_beq hk0) (p := x.p) (e := x.e)
    have h1 := way_missT (tb_ne ht1) (p := x.p) (a := x.a) (b := x.b)
    xend
    refine pg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ?_ ?_
    · show (0#64 : BitVec 64).toNat = _
      rw [get_miss h0 h1] <;> rfl
    · rw [hsp, h14] at hm; simp only [PairCells, TowerCell]; xsep hm
  ·
    have ht0 : (BitVec.setWidth 8 (x.p.ws.getD ((r + 9#64 - x.p.base).toNat / 8) 0#64 >>>
        (8 * ((r + 9#64 - x.p.base).toNat % 8))) == BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat)) = false := by
      assumption
    have hk1 : x.p.ws.getD ((r + 16#64 - x.p.base).toNat / 8) 0#64 = PairImg.key x.a x.b := by
      assumption
    have ht1 : BitVec.setWidth 8 (x.p.ws.getD ((r + 25#64 - x.p.base).toNat / 8) 0#64 >>>
        (8 * ((r + 25#64 - x.p.base).toNat % 8))) = BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) := by
      assumption
    rw [i9d, i9m] at ht0
    rw [i16] at hk1
    rw [i25d, i25m] at ht1
    have h0 := way_missT (tb_ne ht0) (p := x.p) (a := x.a) (b := x.b)
    xend
    refine pg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ?_ ?_
    · show (BitVec.setWidth 64 (BitVec.setWidth 32
        (BitVec.setWidth 8 (x.p.ws.getD ((r + 24#64 - x.p.base).toNat / 8) 0#64)))).toNat = _
      rw [i24, byte0, get_w1 h0 (way_hit hk1 ((tb_eq _ _).mp ht1))]
    · rw [hsp, h14] at hm; simp only [PairCells, TowerCell]; xsep hm
  ·
    have ht0 : (BitVec.setWidth 8 (x.p.ws.getD ((r + 9#64 - x.p.base).toNat / 8) 0#64 >>>
        (8 * ((r + 9#64 - x.p.base).toNat % 8))) == BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat)) = false := by
      assumption
    have hk1 : (x.p.ws.getD ((r + 16#64 - x.p.base).toNat / 8) 0#64 == PairImg.key x.a x.b) = false := by
      assumption
    rw [i9d, i9m] at ht0
    rw [i16] at hk1
    have h0 := way_missT (tb_ne ht0) (p := x.p) (a := x.a) (b := x.b)
    have h1 := way_missK (ne_of_beq hk1) (p := x.p) (e := x.e)
    xend
    refine pg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ?_ ?_
    · show (0#64 : BitVec 64).toNat = _
      rw [get_miss h0 h1] <;> rfl
    · rw [hsp, h14] at hm; simp only [PairCells, TowerCell]; xsep hm
  ·
    have ht0 : (BitVec.setWidth 8 (x.p.ws.getD ((r + 9#64 - x.p.base).toNat / 8) 0#64 >>>
        (8 * ((r + 9#64 - x.p.base).toNat % 8))) == BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat)) = false := by
      assumption
    have ht1 : (BitVec.setWidth 8 (x.p.ws.getD ((r + 25#64 - x.p.base).toNat / 8) 0#64 >>>
        (8 * ((r + 25#64 - x.p.base).toNat % 8))) == BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat)) = false := by
      assumption
    rw [i9d, i9m] at ht0
    rw [i25d, i25m] at ht1
    have h0 := way_missT (tb_ne ht0) (p := x.p) (a := x.a) (b := x.b)
    have h1 := way_missT (tb_ne ht1) (p := x.p) (a := x.a) (b := x.b)
    xend
    refine pg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ?_ ?_
    · show (0#64 : BitVec 64).toNat = _
      rw [get_miss h0 h1] <;> rfl
    · rw [hsp, h14] at hm; simp only [PairCells, TowerCell]; xsep hm

end ConLecheX86.Prove.Kept.PmGet

namespace ConLecheX86.Prove.Kept.PmGet

variable [XHost]

/-- **`pm_get` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem pmGet_meets_code {k : Nat} (hk : XInfixAt code k) :
    pmGetC.Meets 0 (Kraken.Labels.label! "pm_get") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

omit [XHost] in
/-- The blocks above are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F8Tower1.fn.pm_get := by rfl

/-- **`pm_get` meets its contract.** The code the reader reads from the pinned text of `pm_get`, placed
anywhere in any host program, meets `pmGetC`: for every PAIR image `p` with `PairOK p`, tower flag `e` and
handles `a < 2^32`, `b` (the low half of `rsi`), the call returns with the System V registers kept, nothing
written, and `rax` = `p.get e a b` (the value byte of way 0, else way 1, of the set of `key a b` whose key is
`key a b` and whose tower byte is `e`; `0` when neither way matches). -/
theorem pm_get_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F8Tower1.fn.pm_get k) :
    pmGetC.Meets 0 (Kraken.Labels.label! "pm_get") :=
  pmGet_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.Kept.PmGet
