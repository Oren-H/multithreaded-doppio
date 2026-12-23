import ConLecheX86.Prove.Kept.PmGetLC
import ConLecheX86.Prove.Kept.PmGet
import X86WP.Heap.FldSimp
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Kept.PmGet (key_eq cnt_eq and_m32 off_eq set_lt towerQ idxc idx0 ne_of_beq)

namespace ConLecheX86.Prove.Kept.PmGetL

def b0 : Program := ⸨prog|
pm_get_l:
  cmpq $0, 536(%r14)
  je pm_get_l__miss
  movq %rsi, %r8
  shlq $32, %r8
  orq %rdi, %r8
  movabsq $11400714819323198485, %rax
  imulq %r8, %rax
  movzbl 600(%r14), %ecx
  shrq %cl, %rax
  andq $-32, %rax
  addq 896(%r14), %rax
  movzbl 1240(%r14), %ecx
  movl 528(%r14), %r9d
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
  jne pm_get_l__miss
  movq 24(%rax), %r10
  subq %r9, %r10
  cmpq $1, %r10
  ja pm_get_l__miss
  leal 1(%r10), %eax
  retq⸩

def b2 : Program := ⸨prog|
pm_get_l__miss:
  xorl %eax, %eax
  retq⸩

def code : Program := b0 ++ b1 ++ b2

/-! ## The value qword of a phase entry -/

/-- The word the text builds in `r9`: the tower byte of a phase entry and the generation in the upper half. -/
def base9 (e : Bool) (g : Nat) : BitVec 64 := BitVec.ofNat 64 (256 * (2 + e.toNat) + 2 ^ 32 * g)

theorem base9_eq {e : Bool} {g : Nat} (_hg : g < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 g) <<< 24 + BitVec.ofNat 64 e.toNat + 2#64) <<< 8 = base9 e g := by
  apply BitVec.eq_of_toNat_eq
  have he := Bool.toNat_le e
  simp only [base9, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega

/-- **The text's test of a way in use**: the value qword less `base9` is at most 1 exactly when the tower byte and the
upper half are the phase's, and then it is the value byte. -/
theorem probe {w : BitVec 64} {e : Bool} {g : Nat} (hg : g < 2 ^ 32)
    (hv : X86WP.Heap.fld w.toNat 0 8 = 0 ∨ X86WP.Heap.fld w.toNat 0 8 = 1) (hm : X86WP.Heap.fld w.toNat 16 16 = 0) :
    ((w - base9 e g).toNat ≤ 1 ↔ X86WP.Heap.fld w.toNat 8 8 = 2 + e.toNat ∧ hi32 w = g) ∧
      ((w - base9 e g).toNat ≤ 1 → (w - base9 e g).toNat = X86WP.Heap.fld w.toNat 0 8) := by
  have he := Bool.toNat_le e
  have hw := w.isLt
  simp only [X86WP.Heap.fld, hi32, base9, BitVec.toNat_sub, BitVec.toNat_ofNat] at *
  constructor
  · constructor <;> intro h <;> omega
  · intro h; omega

theorem key_ne {a b : Nat} (h1 : 1 ≤ a) (ha : a < 2 ^ 32) (_hb : b < 2 ^ 32) : PairImg.key a b ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  simp only [PairImg.key, BitVec.toNat_ofNat] at this
  omega

theorem ways_def (p : PairImg) (o : Nat) (e : Bool) (g a b : Nat) : p.wayReadP o e g a b =
    if p.word o = PairImg.key a b ∧ X86WP.Heap.fld (p.word (o + 1)).toNat 8 8 = 2 + e.toNat ∧ hi32 (p.word (o + 1)) = g
    then some (X86WP.Heap.fld (p.word (o + 1)).toNat 0 8 + 1) else none := rfl

/-- A way whose key differs answers nothing. -/
theorem wayP_missK {p : PairImg} {o : Nat} {e : Bool} {g a b : Nat} (hk : p.word o ≠ PairImg.key a b) :
    p.wayReadP o e g a b = none := by
  rw [ways_def, ite_eq_right (fun h => hk h.1)]

/-- A way with the key whose value qword passes the test answers its value byte plus 1. -/
theorem wayP_hit {p : PairImg} {o : Nat} {e : Bool} {g a b : Nat} (hg : g < 2 ^ 32) (hk : p.word o = PairImg.key a b)
    (hv : X86WP.Heap.fld (p.word (o + 1)).toNat 0 8 = 0 ∨ X86WP.Heap.fld (p.word (o + 1)).toNat 0 8 = 1)
    (hm : X86WP.Heap.fld (p.word (o + 1)).toNat 16 16 = 0) (ht : (p.word (o + 1) - base9 e g).toNat ≤ 1) :
    p.wayReadP o e g a b = some ((p.word (o + 1) - base9 e g).toNat + 1) := by
  rw [ways_def, ite_eq_left ⟨hk, (probe hg hv hm).1.mp ht⟩, (probe hg hv hm).2 ht]

/-- A way with the key whose value qword fails the test answers nothing. -/
theorem wayP_missV {p : PairImg} {o : Nat} {e : Bool} {g a b : Nat} (hg : g < 2 ^ 32)
    (hv : X86WP.Heap.fld (p.word (o + 1)).toNat 0 8 = 0 ∨ X86WP.Heap.fld (p.word (o + 1)).toNat 0 8 = 1)
    (hm : X86WP.Heap.fld (p.word (o + 1)).toNat 16 16 = 0) (ht : ¬ (p.word (o + 1) - base9 e g).toNat ≤ 1) :
    p.wayReadP o e g a b = none := by
  rw [ways_def, ite_eq_right (fun h => ht ((probe hg hv hm).1.mpr h.2))]

theorem getP_w0 {p : PairImg} {e : Bool} {g a b v : Nat} (h : p.wayReadP (4 * p.set a b) e g a b = some v) :
    p.getP e g a b = v := by
  unfold PairImg.getP; rw [h]

theorem getP_w1 {p : PairImg} {e : Bool} {g a b v : Nat} (h0 : p.wayReadP (4 * p.set a b) e g a b = none)
    (h : p.wayReadP (4 * p.set a b + 2) e g a b = some v) : p.getP e g a b = v := by
  unfold PairImg.getP; rw [h0, h]

theorem getP_miss {p : PairImg} {e : Bool} {g a b : Nat} (h0 : p.wayReadP (4 * p.set a b) e g a b = none)
    (h1 : p.wayReadP (4 * p.set a b + 2) e g a b = none) : p.getP e g a b = 0 := by
  unfold PairImg.getP; rw [h0, h1]

/-- The low half of a small word plus 1. -/
theorem lo_small {w : BitVec 64} (h : w.toNat ≤ 1) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w + 1#64))).toNat = w.toNat + 1 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem le1_of {w : BitVec 64} (h : (1#64).ult w = false) : w.toNat ≤ 1 := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h; omega

theorem gt1_of {w : BitVec 64} (h : (1#64).ult w = true) : ¬ w.toNat ≤ 1 := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at h; omega

variable [XHost]

/-! ## The region -/

inductive Cut | entry

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pm_get_l"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        pmGetLC.args x s ∧ pmGetLC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (pmGetLC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

/-- A return: what the contract's outcome asks, from the result and the memory. -/
theorem pg_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : st.regs.rax.toBitVec.toNat = ans x)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((PairCells t.regs.r14.toBitVec x.p ∗
      TowerCell t.regs.r14.toBitVec x.e ∗ OvlWords t.regs.r14.toBitVec x.n x.g) ∗ R)) :
    pmGetLC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [pmGetLC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left ?_)) hm
  exact SepProp.pure_intro hres

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (pmGetLC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hvals, hdi, ha1, ha, hsi, hb, hn, hg⟩, ⟨hS, hB⟩, hrs⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [pmGetLC_pre]
  simp only [PairCells, TowerCell, OvlWords]
  rw [← h14]
  have hlg := hok.lg_le
  have hlen := hok.len
  have hwrap := hok.wrap
  have hset := set_lt x.p x.a x.b hlg
  have hsi' : s.regs.rsi.toBitVec.toNat % 2 ^ 32 = x.b := by rw [hsi]; exact Nat.mod_eq_of_lt hb
  have hj : 4 * x.p.set x.a x.b + 3 < x.p.ws.length := by
    rw [hlen]; unfold PairImg.n; omega
  xrun hk
  ·
    have hn0 : x.n ≠ 0 := by
      intro h0
      have h : (BitVec.ofNat 64 x.n == 0#64) = false := by assumption
      rw [h0] at h; exact absurd h (by decide)
    have hans : ans x = x.p.getP x.e x.g x.a x.b := by unfold ans; rw [ite_eq_right hn0]
    rw [key_eq hdi ha hsi', cnt_eq hlg, towerQ, base9_eq hg]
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
    have i16 : (r + 16#64 - x.p.base).toNat / 8 = 4 * x.p.set x.a x.b + 2 := by
      rw [idxc 16 (by decide) hr hw32]; omega
    have i24 : (r + 24#64 - x.p.base).toNat / 8 = 4 * x.p.set x.a x.b + 2 + 1 := by
      rw [idxc 24 (by decide) hr hw32]; omega
    have v0 : x.p.word (4 * x.p.set x.a x.b) = PairImg.key x.a x.b → _ := fun h => by
      have hv := hvals (2 * x.p.set x.a x.b) (by have := hset; unfold PairImg.n; omega)
      rw [show 2 * (2 * x.p.set x.a x.b) = 4 * x.p.set x.a x.b by omega] at hv
      exact hv (h ▸ key_ne ha1 ha hb)
    have v1 : x.p.word (4 * x.p.set x.a x.b + 2) = PairImg.key x.a x.b → _ := fun h => by
      have hv := hvals (2 * x.p.set x.a x.b + 1) (by have := hset; unfold PairImg.n; omega)
      rw [show 2 * (2 * x.p.set x.a x.b + 1) = 4 * x.p.set x.a x.b + 2 by omega] at hv
      exact hv (h ▸ key_ne ha1 ha hb)
    xrun hk
    ·
      have k0 : x.p.ws.getD ((r - x.p.base).toNat / 8) 0#64 = PairImg.key x.a x.b := by assumption
      have t0 : (1#64).ult (x.p.ws.getD ((r + 8#64 - x.p.base).toNat / 8) 0#64 - base9 x.e x.g) = false := by assumption
      rw [i0] at k0
      rw [i8] at t0
      have h0 := wayP_hit (p := x.p) (e := x.e) hg k0 (v0 k0).1 (v0 k0).2 (le1_of t0)
      xend
      refine pg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
      · show (BitVec.setWidth 64 (BitVec.setWidth 32
          (x.p.ws.getD ((r + 8#64 - x.p.base).toNat / 8) 0#64 - base9 x.e x.g + 1#64))).toNat = _
        rw [i8, lo_small (le1_of t0), hans, getP_w0 h0]; rfl
      · rw [hsp, h14] at hm; simp only [PairCells, TowerCell, OvlWords]; xsep hm
    ·
      have k0 : (x.p.ws.getD ((r - x.p.base).toNat / 8) 0#64 == PairImg.key x.a x.b) = false := by assumption
      rw [i0] at k0
      have h0 := wayP_missK (p := x.p) (e := x.e) (g := x.g) (ne_of_beq k0)
      have k1 : x.p.ws.getD ((r + 16#64 - x.p.base).toNat / 8) 0#64 = PairImg.key x.a x.b := by assumption
      have t1 : (1#64).ult (x.p.ws.getD ((r + 24#64 - x.p.base).toNat / 8) 0#64 - base9 x.e x.g) = false := by assumption
      rw [i16] at k1
      rw [i24] at t1
      have h1 := wayP_hit (p := x.p) (e := x.e) hg k1 (v1 k1).1 (v1 k1).2 (le1_of t1)
      xend
      refine pg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
      · show (BitVec.setWidth 64 (BitVec.setWidth 32
          (x.p.ws.getD ((r + 24#64 - x.p.base).toNat / 8) 0#64 - base9 x.e x.g + 1#64))).toNat = _
        rw [i24, lo_small (le1_of t1), hans, getP_w1 h0 h1]; rfl
      · rw [hsp, h14] at hm; simp only [PairCells, TowerCell, OvlWords]; xsep hm
    ·
      have k0 : (x.p.ws.getD ((r - x.p.base).toNat / 8) 0#64 == PairImg.key x.a x.b) = false := by assumption
      rw [i0] at k0
      have h0 := wayP_missK (p := x.p) (e := x.e) (g := x.g) (ne_of_beq k0)
      have k1 : (x.p.ws.getD ((r + 16#64 - x.p.base).toNat / 8) 0#64 == PairImg.key x.a x.b) = false := by assumption
      rw [i16] at k1
      have h1 := wayP_missK (p := x.p) (e := x.e) (g := x.g) (ne_of_beq k1)
      xend
      refine pg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
      · show (0#64 : BitVec 64).toNat = _
        rw [hans, getP_miss h0 h1]; rfl
      · rw [hsp, h14] at hm; simp only [PairCells, TowerCell, OvlWords]; xsep hm
    ·
      have k0 : (x.p.ws.getD ((r - x.p.base).toNat / 8) 0#64 == PairImg.key x.a x.b) = false := by assumption
      rw [i0] at k0
      have h0 := wayP_missK (p := x.p) (e := x.e) (g := x.g) (ne_of_beq k0)
      have k1 : x.p.ws.getD ((r + 16#64 - x.p.base).toNat / 8) 0#64 = PairImg.key x.a x.b := by assumption
      have t1 : (1#64).ult (x.p.ws.getD ((r + 24#64 - x.p.base).toNat / 8) 0#64 - base9 x.e x.g) = true := by assumption
      rw [i16] at k1
      rw [i24] at t1
      have h1 := wayP_missV (p := x.p) (e := x.e) (a := x.a) (b := x.b) hg (v1 k1).1 (v1 k1).2 (gt1_of t1)
      xend
      refine pg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
      · show (0#64 : BitVec 64).toNat = _
        rw [hans, getP_miss h0 h1]; rfl
      · rw [hsp, h14] at hm; simp only [PairCells, TowerCell, OvlWords]; xsep hm
    ·
      have k0 : x.p.ws.getD ((r - x.p.base).toNat / 8) 0#64 = PairImg.key x.a x.b := by assumption
      have t0 : (1#64).ult (x.p.ws.getD ((r + 8#64 - x.p.base).toNat / 8) 0#64 - base9 x.e x.g) = true := by assumption
      rw [i0] at k0
      rw [i8] at t0
      have h0 := wayP_missV (p := x.p) (e := x.e) (a := x.a) (b := x.b) hg (v0 k0).1 (v0 k0).2 (gt1_of t0)
      have k1 : x.p.ws.getD ((r + 16#64 - x.p.base).toNat / 8) 0#64 = PairImg.key x.a x.b := by assumption
      have t1 : (1#64).ult (x.p.ws.getD ((r + 24#64 - x.p.base).toNat / 8) 0#64 - base9 x.e x.g) = false := by assumption
      rw [i16] at k1
      rw [i24] at t1
      have h1 := wayP_hit (p := x.p) (e := x.e) hg k1 (v1 k1).1 (v1 k1).2 (le1_of t1)
      xend
      refine pg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
      · show (BitVec.setWidth 64 (BitVec.setWidth 32
          (x.p.ws.getD ((r + 24#64 - x.p.base).toNat / 8) 0#64 - base9 x.e x.g + 1#64))).toNat = _
        rw [i24, lo_small (le1_of t1), hans, getP_w1 h0 h1]; rfl
      · rw [hsp, h14] at hm; simp only [PairCells, TowerCell, OvlWords]; xsep hm
    ·
      have k0 : x.p.ws.getD ((r - x.p.base).toNat / 8) 0#64 = PairImg.key x.a x.b := by assumption
      have t0 : (1#64).ult (x.p.ws.getD ((r + 8#64 - x.p.base).toNat / 8) 0#64 - base9 x.e x.g) = true := by assumption
      rw [i0] at k0
      rw [i8] at t0
      have h0 := wayP_missV (p := x.p) (e := x.e) (a := x.a) (b := x.b) hg (v0 k0).1 (v0 k0).2 (gt1_of t0)
      have k1 : (x.p.ws.getD ((r + 16#64 - x.p.base).toNat / 8) 0#64 == PairImg.key x.a x.b) = false := by assumption
      rw [i16] at k1
      have h1 := wayP_missK (p := x.p) (e := x.e) (g := x.g) (ne_of_beq k1)
      xend
      refine pg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
      · show (0#64 : BitVec 64).toNat = _
        rw [hans, getP_miss h0 h1]; rfl
      · rw [hsp, h14] at hm; simp only [PairCells, TowerCell, OvlWords]; xsep hm
    ·
      have k0 : x.p.ws.getD ((r - x.p.base).toNat / 8) 0#64 = PairImg.key x.a x.b := by assumption
      have t0 : (1#64).ult (x.p.ws.getD ((r + 8#64 - x.p.base).toNat / 8) 0#64 - base9 x.e x.g) = true := by assumption
      rw [i0] at k0
      rw [i8] at t0
      have h0 := wayP_missV (p := x.p) (e := x.e) (a := x.a) (b := x.b) hg (v0 k0).1 (v0 k0).2 (gt1_of t0)
      have k1 : x.p.ws.getD ((r + 16#64 - x.p.base).toNat / 8) 0#64 = PairImg.key x.a x.b := by assumption
      have t1 : (1#64).ult (x.p.ws.getD ((r + 24#64 - x.p.base).toNat / 8) 0#64 - base9 x.e x.g) = true := by assumption
      rw [i16] at k1
      rw [i24] at t1
      have h1 := wayP_missV (p := x.p) (e := x.e) (a := x.a) (b := x.b) hg (v1 k1).1 (v1 k1).2 (gt1_of t1)
      xend
      refine pg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
      · show (0#64 : BitVec 64).toNat = _
        rw [hans, getP_miss h0 h1]; rfl
      · rw [hsp, h14] at hm; simp only [PairCells, TowerCell, OvlWords]; xsep hm
  ·
    have hn0 : x.n = 0 := by
      have h : BitVec.ofNat 64 x.n = 0#64 := by assumption
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this; omega
    xend
    refine pg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
    · show (0#64 : BitVec 64).toNat = _
      unfold ans; rw [ite_eq_left hn0]; rfl
    · rw [hsp, h14] at hm; simp only [PairCells, TowerCell, OvlWords]; xsep hm

/-- **`pm_get_l` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem pmGetL_meets_code {k : Nat} (hk : XInfixAt code k) :
    pmGetLC.Meets 0 (Kraken.Labels.label! "pm_get_l") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

end ConLecheX86.Prove.Kept.PmGetL
