import ConLecheX86.Prove.Kept.XGetC
import ConLecheX86.Prove.Kept.XGetL
import ConLecheX86.Prove.Kept.XGetMore
import ConLecheX86.F2.Flush.Rehash.Llist2
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.Kept.KrFarX
import ConLecheX86.F2.Prove.Kept.SecondXC
import ConLecheX86.F2.Prove.Kept.SecondUse
import ConLecheX86.Prove.Kept.LmGetC
import ConLecheX86.Prove.Kept.Tail
import X86WP.Heap.FldSimp
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import AsmRead

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Kept.KrFarX
open ConLecheX86.F2.Prove.Kept.SecondX (X2HeldIs X2Is X2Cells X2Img x2LookC heldIs_intro wpS_heldIs wpS_rd)

namespace ConLecheX86.Prove.Kept.XGet

def b0 : Program := ⸨prog|
kr_x_get:
  cmpb $0, 1240(%r14)
  jne kr_x_get__eager
  movl $0, %r9d
  cmpl $0, %esi
  je kr_x_get__find
  movl $1, %r9d
  cmpl $1, %esi
  je kr_x_get__find
  movl $6, %r9d
  cmpl $4, %esi
  je kr_x_get__want
  xorl %eax, %eax
  retq⸩

def bw : Program := ⸨prog|
kr_x_get__want:
  cmpq $0, 536(%r14)
  je kr_x_get__find
  xorl %eax, %eax
  retq⸩

def b1 : Program := ⸨prog|
kr_x_get__eager:
  movl $3, %r9d
  cmpl $0, %esi
  je kr_x_get__find
  movl $2, %r9d
  cmpl $2, %esi
  je kr_x_get__find
  movl $4, %r9d
  cmpl $3, %esi
  je kr_x_get__find
  movl $5, %r9d
  cmpl $1, %esi
  je kr_x_get__find
  xorl %eax, %eax
  retq⸩

def b2 : Program := ⸨prog|
kr_x_get__find:
  leaq 15360(,%rdi,4), %rax
  andq 560(%r14), %rax
  movq 880(%r14), %r8⸩

def b3 : Program := ⸨prog|
kr_x_get__probe:
  movq (%r8,%rax), %rdx
  testq %rdx, %rdx
  je kr_x_get__miss
  cmpl %edi, %edx
  je kr_x_get__hit
  addq $8, %rax
  testb $127, %al
  jne kr_x_get__probe
  subq $8, %rsp
  callq kr_far_x
  addq $8, %rsp
  jmp kr_x_get__probe⸩

def b4 : Program := ⸨prog|
kr_x_get__hit:
  shrq $32, %rdx
  shlq $5, %rdx
  addq 888(%r14), %rdx
  movl (%rdx,%r9,4), %eax
  testl %eax, %eax
  je kr_x_get__miss
  retq⸩

def b5 : Program := ⸨prog|
kr_x_get__miss:
  cmpq $0, 3888(%r14)
  jne kr_x_get_more
  xorl %eax, %eax
  retq⸩

def code : Program := b0 ++ bw ++ b1 ++ b2 ++ b3 ++ b4 ++ b5

variable [XHost]

inductive Cut | entry | probe (p : Nat) (far : Bool) | miss

/-- What holds at the probe head with the place `p` in `rax`: in the first group of the key's path (`far = false`), or where `kr_far_x` says that the walk stops. -/
def ProbeRegs (x : Args) (t : MachineData) (p : Nat) (far : Bool) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  XOK x.t ∧ LOK x.l ∧ s.regs.rdi.toBitVec.toNat = x.h ∧ x.h < 2 ^ 32 ∧ x.n < 2 ^ 32 ∧
  s.regs.r8.toBitVec = x.t.mbase ∧
  (∃ k, x.sl = some k ∧ s.regs.r9.toBitVec.toNat = k) ∧
  s.regs.rax.toBitVec.toNat = 8 * p ∧ (if far then p = x.t.stop x.h else x.t.Front x.h p) ∧
  xGetNC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8 ∧ StackOK 72 s ∧ Kraken.X64.Stack.EntryAligned s

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "kr_x_get" | .probe _ _ => "kr_x_get__probe" | .miss => "kr_x_get__miss"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        xGetNC.args x s ∧ xGetNC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8 ∧ StackOK 72 s ∧
        Kraken.X64.Stack.EntryAligned s
    | .probe p far => ProbeRegs x t p far
    | .miss => MissRegs x t
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 72) 72 ∗ (xGetNC.pre x t.noMem ∗ R))
    | .probe _ _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 72) 72 ∗ (cells s.regs.r14.toBitVec x ∗ R))
    | .miss => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 72) 72 ∗ (cells s.regs.r14.toBitVec x ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .probe p far => fun _ => if far then 4 else 22 - p % 16
    | .miss => fun _ => 3

/-- A return: what the contract's outcome asks, from the result and the memory. -/
theorem xg_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec.toNat = ansN x)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 72#64) 72 ∗ (cells t.regs.r14.toBitVec x ∗ R)) :
    xGetNC.Outcome 72 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  simp only [xGetNC]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left ?_))) hm
  exact SepProp.pure_intro hres

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (xGetNC.Outcome 72 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hlok, hdi, hh, hsi, hnb⟩, ⟨hS, hM, hB, hL, h2⟩, hrs, hstk, hal⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [xGetNC_pre]
  simp only [cells, TowerCell, XCells, OvlNCell, LCells]
  rw [← h14]
  have hpow : x.t.n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hok.lg_le
  have hr0 := XB.raxN x.t (D := 15360#64) hok.ord rfl (by decide) hdi hh hok.lg_pos hok.lg_le
  have hfr := x.t.front_home x.h
  xrun hk
  ·
    have he := XB.e_false (by assumption)
    have hn0 := XB.f_ne hsi (c := 0) (by assumption) (by decide)
    have hn1 := XB.f_ne hsi (c := 1) (by assumption) (by decide)
    have hn4 := XB.f_ne hsi (c := 4) (by assumption) (by decide)
    have hx : x.sl = none := by simp [Args.sl, slotN, XImg.xslot, he, hn0, hn1, hn4]
    xend
    refine xg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ?_ ?_
    · rw [XL.ansN_none hx]; rfl
    · rw [hsp, h14] at hm; simp only [cells, TowerCell, XCells, OvlNCell, LCells]; xsep hm
  ·
    have he := XB.e_true (by assumption)
    have hn0 := XB.f_ne hsi (c := 0) (by assumption) (by decide)
    have hn2 := XB.f_ne hsi (c := 2) (by assumption) (by decide)
    have hn3 := XB.f_ne hsi (c := 3) (by assumption) (by decide)
    have hn1 := XB.f_ne hsi (c := 1) (by assumption) (by decide)
    have hx : x.sl = none := by simp [Args.sl, slotN, XImg.xslot, he, hn0, hn2, hn3, hn1]
    xend
    refine xg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ?_ ?_
    · rw [XL.ansN_none hx]; rfl
    · rw [hsp, h14] at hm; simp only [cells, TowerCell, XCells, OvlNCell, LCells]; xsep hm
  ·
    have he := XB.e_true (by assumption)
    have hq := XB.f_eq hsi (c := 0) (by assumption) (by decide)
    have hx : x.sl = some 3 := by simp [Args.sl, slotN, XImg.xslot, he, hq]
    xcut (.probe (x.t.place x.h 0) false)
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hok, hlok, hdi, hh, hnb, rfl, ⟨3, hx, rfl⟩, hr0,
        hfr, ⟨hS, hM, hB, hL, h2⟩, hrs, hstk, hal⟩
    · simp only [cells, TowerCell, XCells, OvlNCell, LCells]; xsep hm
    · show 22 - x.t.place x.h 0 % 16 < 2 ^ 64
      lia
  ·
    have he := XB.e_true (by assumption)
    have hq := XB.f_eq hsi (c := 2) (by assumption) (by decide)
    have hx : x.sl = some 2 := by simp [Args.sl, slotN, XImg.xslot, he, hq]
    xcut (.probe (x.t.place x.h 0) false)
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hok, hlok, hdi, hh, hnb, rfl, ⟨2, hx, rfl⟩, hr0,
        hfr, ⟨hS, hM, hB, hL, h2⟩, hrs, hstk, hal⟩
    · simp only [cells, TowerCell, XCells, OvlNCell, LCells]; xsep hm
    · show 22 - x.t.place x.h 0 % 16 < 2 ^ 64
      lia
  ·
    have he := XB.e_true (by assumption)
    have hq := XB.f_eq hsi (c := 3) (by assumption) (by decide)
    have hx : x.sl = some 4 := by simp [Args.sl, slotN, XImg.xslot, he, hq]
    xcut (.probe (x.t.place x.h 0) false)
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hok, hlok, hdi, hh, hnb, rfl, ⟨4, hx, rfl⟩, hr0,
        hfr, ⟨hS, hM, hB, hL, h2⟩, hrs, hstk, hal⟩
    · simp only [cells, TowerCell, XCells, OvlNCell, LCells]; xsep hm
    · show 22 - x.t.place x.h 0 % 16 < 2 ^ 64
      lia
  ·
    have he := XB.e_true (by assumption)
    have hq := XB.f_eq hsi (c := 1) (by assumption) (by decide)
    have hx : x.sl = some 5 := by simp [Args.sl, slotN, XImg.xslot, he, hq]
    xcut (.probe (x.t.place x.h 0) false)
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hok, hlok, hdi, hh, hnb, rfl, ⟨5, hx, rfl⟩, hr0,
        hfr, ⟨hS, hM, hB, hL, h2⟩, hrs, hstk, hal⟩
    · simp only [cells, TowerCell, XCells, OvlNCell, LCells]; xsep hm
    · show 22 - x.t.place x.h 0 % 16 < 2 ^ 64
      lia
  ·
    have he := XB.e_false (by assumption)
    have hq := XB.f_eq hsi (c := 0) (by assumption) (by decide)
    have hx : x.sl = some 0 := by simp [Args.sl, slotN, XImg.xslot, he, hq]
    xcut (.probe (x.t.place x.h 0) false)
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hok, hlok, hdi, hh, hnb, rfl, ⟨0, hx, rfl⟩, hr0,
        hfr, ⟨hS, hM, hB, hL, h2⟩, hrs, hstk, hal⟩
    · simp only [cells, TowerCell, XCells, OvlNCell, LCells]; xsep hm
    · show 22 - x.t.place x.h 0 % 16 < 2 ^ 64
      lia
  ·
    have he := XB.e_false (by assumption)
    have hq := XB.f_eq hsi (c := 1) (by assumption) (by decide)
    have hx : x.sl = some 1 := by simp [Args.sl, slotN, XImg.xslot, he, hq]
    xcut (.probe (x.t.place x.h 0) false)
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hok, hlok, hdi, hh, hnb, rfl, ⟨1, hx, rfl⟩, hr0,
        hfr, ⟨hS, hM, hB, hL, h2⟩, hrs, hstk, hal⟩
    · simp only [cells, TowerCell, XCells, OvlNCell, LCells]; xsep hm
    · show 22 - x.t.place x.h 0 % 16 < 2 ^ 64
      lia
  ·
    have he := XB.e_false (by assumption)
    have hq := XB.f_eq hsi (c := 4) (by assumption) (by decide)
    have hn : x.n ≠ 0 := XB.ovl_ne (by assumption)
    have hx : x.sl = none := by simp [Args.sl, slotN, he, hq, hn]
    xend
    refine xg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ?_ ?_
    · rw [XL.ansN_none hx]; rfl
    · rw [hsp, h14] at hm; simp only [cells, TowerCell, XCells, OvlNCell, LCells]; xsep hm
  ·
    have he := XB.e_false (by assumption)
    have hq := XB.f_eq hsi (c := 4) (by assumption) (by decide)
    have hn : x.n = 0 := XB.ovl_zero (Nat.lt_trans hnb (by decide)) (by assumption)
    have hx : x.sl = some 6 := by simp [Args.sl, slotN, he, hq, hn]
    xcut (.probe (x.t.place x.h 0) false)
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hok, hlok, hdi, hh, hnb, rfl, ⟨6, hx, rfl⟩, hr0,
        hfr, ⟨hS, hM, hB, hL, h2⟩, hrs, hstk, hal⟩
    · simp only [cells, TowerCell, XCells, OvlNCell, LCells]; xsep hm
    · show 22 - x.t.place x.h 0 % 16 < 2 ^ 64
      lia

set_option maxHeartbeats 4000000 in
theorem r_probe {k : Nat} (hk : XInfixAt code k) (hfar : farXC.Meets 56 (Kraken.Labels.label! "kr_far_x")) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (p : Nat) (far : Bool) :
    (cuts x R ra t).Region (xGetNC.Outcome 72 x R ra t) (.probe p far) := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hok, hlok, hdi, hh, hnb, hr8, ⟨kk, hxs, hr9⟩, hrax, hwhere,
    ⟨hS, hM, hB, hL, h2⟩, hrs, hstk, hal⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hfree := hok.free
  have hpn : p < x.t.n := by
    cases far with
    | true => rw [show p = x.t.stop x.h from hwhere]; exact XImg.stop_lt _ _
    | false => exact XImg.Front.lt hwhere
  have hstop : ¬ x.t.Other x.h p → x.t.stop x.h = p := fun hs => by
    cases far with
    | true => exact Eq.symm hwhere
    | false => exact XImg.front_stop hwhere hs
  have hp31 : p < 2 ^ 31 := Nat.lt_of_lt_of_le hpn (Nat.pow_le_pow_right (by decide) hok.lg_le)
  have hmpos : 1 ≤ (if far then 4 else 22 - p % 16) := by cases far <;> simp <;> lia
  simp only [cells, TowerCell, XCells, OvlNCell, LCells]
  rw [← hr8]
  rw [← hr8] at hM
  have hwl : p < x.t.slots.length := by rw [hok.len]; exact hpn
  have hi : s.regs.rax.toBitVec.toNat / 8 = p := by lia
  have hrw : x.t.rbase.toNat + 8 * x.t.recs.length < 2 ^ 64 := hok.rwrap
  have hrl : x.t.recs.length = 4 * x.t.rlim := hok.rlen
  have hrlc : x.t.rlim ≤ cXrec := hok.rlim_le
  have hk4 : kk < 8 := XL.slotN_lt hxs
  have hsl : x.t.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = x.t.slot p := by
    rw [hi]; rfl
  obtain ⟨hsr, hsw⟩ := id hstk
  xrun hk
  ·
    have hz : x.t.slot p = 0#64 := by rw [← hsl]; assumption
    have hst := hstop (XImg.not_other.mpr (.inl hz))
    have hnone : x.t.find x.h = none := by rw [XImg.find_stop hfree, hst, ite_eq_left hz]
    xcut .miss
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hok, hlok, hdi, hh, hnb, ⟨kk, hxs, hr9, XL.one_miss x.t hnone⟩, ⟨hS, hr8 ▸ hM, hB, hL, h2⟩, hrs, hstk, hal⟩
    · simp only [cells, TowerCell, XCells, OvlNCell, LCells]
      rw [hr8] at hm
      xsep hm
    · show 3 < if far then 4 else 22 - p % 16
      cases far <;> simp <;> lia
  ·
    have hnz := XB.ne_of_beq0 (show (x.t.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 == 0#64) = false by assumption)
    have hne := XB.lo32_of_ne hdi hh (by assumption)
    rw [hsl] at hnz hne
    have hoth : x.t.Other x.h p := ⟨hnz, hne⟩
    have hp16 : (p + 1) % 16 ≠ 0 := fun h0 => by
      have hb : (BitVec.setWidth 8 (s.regs.rax.toBitVec + 8#64) &&& 127#8 == 0#8) = false := by assumption
      rw [(Path.low7 (r := s.regs.rax.toBitVec + 8#64) (q := p + 1) (by rw [BitVec.toNat_add, hrax]; show (8 * p + 8) % 2 ^ 64 = _; lia)).mpr h0] at hb
      exact absurd hb (by decide)
    cases far with
    | true => exact absurd hoth ((show p = x.t.stop x.h from hwhere) ▸ XImg.stop_dec hfree x.h)
    | false =>
      xcut (.probe (p + 1) false)
      · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hok, hlok, hdi, hh, hnb, hr8, ⟨kk, hxs, hr9⟩,
          by show (s.regs.rax.toBitVec + 8#64).toNat = _; rw [BitVec.toNat_add, hrax]; show (8 * p + 8) % 2 ^ 64 = _; lia,
          XImg.front_next hok.ord hok.lg_pos hwhere hoth hp16, ⟨hS, hr8 ▸ hM, hB, hL, h2⟩, hrs, hstk, hal⟩
      · simp only [cells, TowerCell, XCells, OvlNCell, LCells]
        rw [hr8] at hm
        xsep hm
      · show 22 - (p + 1) % 16 < 22 - p % 16
        lia
  ·
    have hnz := XB.ne_of_beq0 (show (x.t.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 == 0#64) = false by assumption)
    have hne := XB.lo32_of_ne hdi hh (by assumption)
    rw [hsl] at hnz hne
    have hoth : x.t.Other x.h p := ⟨hnz, hne⟩
    have hp16 : (p + 1) % 16 = 0 :=
      (Path.low7 (r := s.regs.rax.toBitVec + 8#64) (q := p + 1) (by rw [BitVec.toNat_add, hrax]; show (8 * p + 8) % 2 ^ 64 = _; lia)).mp (by assumption)
    cases far with
    | true => exact absurd hoth ((show p = x.t.stop x.h from hwhere) ▸ XImg.stop_dec hfree x.h)
    | false =>
      have hbeh := XImg.front_end hok.ord hok.lg_pos hwhere hoth hp16
      rw [room_far]
      xcallHe hfar with ⟨x.t, x.h⟩ (frame := F)
      case hd => lia
      case hmem =>
        simp only [farC, FarCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 56 = s.regs.rsp.toBitVec - 72#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), ← hr8]
        xent
      case hal =>
        show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
        have := hal; simp only [Kraken.X64.Stack.EntryAligned] at this; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs => exact ⟨hdi, hh, hok.far, hbeh⟩
      case hend => intro _ _ _ h _; exact h.elim
      case hacc => exact ⟨hS, hr8 ▸ hM⟩
      case hstk =>
        simp only [Reg64s.get64]
        refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hret =>
        intro s' _
        refine wpS_far (fun hφ => ?_)
        obtain ⟨hrax', hkr⟩ := hφ
        have hdi' : s'.regs.rdi = s.regs.rdi := hkr.rdi
        have h8' : s'.regs.r8 = s.regs.r8 := hkr.r8
        have h9' : s'.regs.r9 = s.regs.r9 := hkr.r9
        have hrax' : s'.regs.rax.toBitVec.toNat = 8 * x.t.stop x.h := hrax'
        xrun hk
        xcut (.probe (x.t.stop x.h) true)
        · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, rfl, hkept, hok, hlok, by show s'.regs.rdi.toBitVec.toNat = x.h; rw [hdi']; exact hdi, hh, hnb,
            (congrArg UInt64.toBitVec h8').trans hr8, ⟨kk, hxs, by show s'.regs.r9.toBitVec.toNat = kk; rw [h9']; exact hr9⟩, hrax', rfl,
            ⟨hS, hr8 ▸ hM, hB, hL, h2⟩, hrs, hstk, hal⟩
        · simp only [cells, TowerCell, XCells, OvlNCell, LCells]
          rw [room_far]
          simp only [FarCells] at hm
          xsep hm
        · show 4 < 22 - p % 16
          lia
  ·
    have hnz := XB.ne_of_beq0 (by assumption)
    have hl := XB.lo32_of_eq hdi hh (by assumption)
    rw [hsl] at hnz hl
    have hst := hstop (XImg.not_other.mpr (.inr hl))
    have hsome : x.t.find x.h = some p := by rw [XImg.find_stop hfree, hst, ite_eq_right hnz]
    have hres := XL.one_hit x.t (k := kk) hsome
    have hidx := hok.idx _ hpn hnz
    have htop := hok.top_le
    generalize hv : x.t.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = v at *
    rw [← hsl, XB.hi32_eq] at hidx hres
    have hX : v.toNat / 2 ^ 32 < 2 ^ 30 := by unfold cXrec at hrlc; lia
    have hb32 : x.t.rbase.toNat + 32 * (v.toNat / 2 ^ 32) < 2 ^ 64 := by lia
    have hA' := XB.rec_addr32 hX hb32
    generalize hA : x.t.rbase + v >>> 32 <<< 5 = A at *
    have hX2 : 4 * (v.toNat / 2 ^ 32) + 2 < x.t.recs.length := by lia
    have hgv : x.t.one kk x.h = (BitVec.setWidth 64 (BitVec.setWidth 32
        (x.t.recs.getD ((A + s.regs.r9.toBitVec * 4#64 - x.t.rbase).toNat / 8) 0#64 >>>
          (8 * ((A + s.regs.r9.toBitVec * 4#64 - x.t.rbase).toNat % 8))))).toNat := by
      rw [hres, XB.rec_off32 hA' hr9 (by lia) (by lia), XB.rec_val32]
      rfl
    xrun hk
    ·
      have hz0 : x.t.one kk x.h = 0 := by
        rw [hgv]; exact XB.lo32_eq_zero (by assumption)
      xcut .miss
      · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hok, hlok, hdi, hh, hnb, ⟨kk, hxs, hr9, hz0⟩,
          ⟨hS, hr8 ▸ hM, hB, hL, h2⟩, hrs, hstk, hal⟩
      · simp only [cells, TowerCell, XCells, OvlNCell, LCells]
        rw [hr8] at hm
        xsep hm
      · show 3 < if far then 4 else 22 - p % 16
        cases far <;> simp <;> lia
    ·
      have hnzv : x.t.one kk x.h ≠ 0 := by
        rw [hgv]; exact XB.lo32_ne_zero (by assumption)
      xend
      refine xg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
        ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
      · rw [XL.ansN_hit hxs (by rw [XL.both_one hnzv]; exact hnzv), XL.both_one hnzv, hgv]
      · rw [hsp, h14, hr8] at hm
        simp only [cells, TowerCell, XCells, OvlNCell, LCells]
        xsep hm

omit [XHost] in
theorem kmore_word (S : BitVec 64) (n : Nat) (on : BitVec 32) : ((S + 3888#64) ↦₃₂ BitVec.ofNat 32 n) ∗ ((S + 3892#64) ↦₃₂ on) = ((S + 3888#64) ↦₆₄ (on ++ BitVec.ofNat 32 n)) := by
  rw [← ConLecheX86.F2.Flush.Rehash.pts32_pair_eq, show S + 3888#64 + 4#64 = S + 3892#64 by rw [BitVec.add_assoc]; rfl]

omit [XHost] in
theorem kmore_zero {n : Nat} {on : BitVec 32} (hn : n < 2 ^ 32) (h : on ++ BitVec.ofNat 32 n = 0#64) : n = 0 ∧ on = 0#32 := by
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_append, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, ← Nat.shiftLeft_add_eq_or_of_lt hn, Nat.shiftLeft_eq] at e
  have e' : on.toNat * 2 ^ 32 + n = 0 := e
  exact ⟨by lia, BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; lia)⟩

set_option maxHeartbeats 1000000 in
theorem r_miss {k : Nat} (hk : XInfixAt code k) (hmore : xMoreC.Meets 72 (Kraken.Labels.label! "kr_x_get_more")) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (xGetNC.Outcome 72 x R ra t) .miss := by
  xenter hk
  have hpre0 := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hok, hlok, hdi, hh, hnb, ⟨kk, hxs, hr9, hz⟩, ⟨hS, hM, hB, hL, h2⟩, hrs, hstk, hal⟩ := hpre
  refine wpS_conseq (M' := SepProp.Satisfies (X2HeldIs s.regs.r14.toBitVec x.t.base2 x.t.off2 x.t.m2 ∗ missF s.regs.rsp.toBitVec s.regs.r14.toBitVec ra x R)) (fun m hm => held_out hm) ?_
  refine wpS_heldIs fun i hi hib => ?_
  have hS8 : RdOK (s.regs.r14.toBitVec + 3888#64) 8 := hS.within (by rw [show s.regs.r14.toBitVec + 3888#64 - s.regs.r14.toBitVec = 3888#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  unfold missF
  refine wpS_rd (MemRd.of_pts64 (a := s.regs.r14.toBitVec + 3888#64) (v := i.on ++ BitVec.ofNat 32 x.n) (SepProp.entails_trans
    (show _ ⊢ (((s.regs.r14.toBitVec + 3888#64) ↦₃₂ BitVec.ofNat 32 x.n) ∗ ((s.regs.r14.toBitVec + 3892#64) ↦₃₂ i.on)) ∗ _ by unfold X2Cells OvlNCell; xent)
    (SepProp.sepConj_mono_left (Entails.of_eq (kmore_word _ _ _))))) fun hrd => ?_
  xrun hk
  ·
    refine exit_runs (fun m hm => ?_)
    refine hmore.use (x := x) (R := SepProp.emp ∗ R) (ra := ra) ?_ ?_ ?_ ?_ (fun st hst => Eventually.done _ (Or.inl ?_))
    · refine Tail.call_of_heap hal hdf (by decide) ?_
      rw [SepProp.emp_sepConj]
      refine held_in hi hib ?_
      unfold missF
      exact hm
    · exact ⟨hok, hlok, hdi, hh, hnb, kk, hxs, hr9, hz⟩
    · exact ⟨hS, hM, hB, hL, h2⟩
    · exact hstk
    · refine Tail.outcome_tail hst hsp hsaved hkept ?_ (fun _ _ => trivial) (fun _ _ h => False.elim h)
      intro s''
      rw [SepProp.sepConj_emp]
      simp only [xMoreC, xGetNC]
      rw [← hsaved.2.2.2.2.1]
      exact SepProp.entails_refl _
  · obtain ⟨hn0, hon⟩ := kmore_zero (on := i.on) hnb (by assumption)
    obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
    xend
    refine xg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
    · rw [XL.ansN_out hxs (by rw [XL.both_two hz]; exact two_none (hi.off hon x.h)) hn0]; rfl
    · rw [← hsp, ← h14]
      refine held_in hi hib ?_
      unfold missF
      exact hm

end ConLecheX86.Prove.Kept.XGet

namespace ConLecheX86.Prove.Kept.XGet

variable [XHost]

theorem xGet_meets_code {k : Nat} (hk : XInfixAt code k)
    (hfar : farXC.Meets 56 (Kraken.Labels.label! "kr_far_x"))
    (hmore : xMoreC.Meets 72 (Kraken.Labels.label! "kr_x_get_more")) : xGetNC.Meets 72 (Kraken.Labels.label! "kr_x_get") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun
      | .entry => r_entry hk x R ra t
      | .probe p far => r_probe hk hfar x R ra t p far
      | .miss => r_miss hk hmore x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc,
      hstk.ret (by decide), hstk, hal⟩
    hmem

/-- `kr_x_get` at the memos of the towers. -/
theorem xGet_of_N {k : Nat} {l : Int64} (h : xGetNC.Meets k l) : xGetC.Meets k l := by
  refine Contract.Meets.refine h ?_
  intro x t _ _ hargs hacc _
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hargs
  refine ⟨x, SepProp.emp, by rw [sepConj_emp]; exact SepProp.entails_refl _, ⟨h1, h2, h3, h4, h5, h6⟩, hacc, ?_, fun _ h => h, fun _ _ h => h⟩
  intro s
  rw [sepConj_emp]
  show (⌜s.regs.rax.toBitVec.toNat = ansN x⌝ ∗ _) ⊢ (⌜s.regs.rax.toBitVec.toNat = ans x⌝ ∗ _)
  rw [ansN_eq h7]
  exact SepProp.entails_refl _

end ConLecheX86.Prove.Kept.XGet
