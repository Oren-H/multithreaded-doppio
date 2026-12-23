import ConLecheX86.Prove.Kept.XGetC
import ConLecheX86.Prove.Kept.XGetL
import ConLecheX86.Prove.Kept.LmGetC
import ConLecheX86.Prove.Kept.Tail
import X86WP.Heap.FldSimp
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86Text.F8Tower1

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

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
  movabsq $11400714819323198485, %rax
  imulq %rdi, %rax
  movzbl 568(%r14), %ecx
  shrq %cl, %rax
  andq $-8, %rax
  movq 880(%r14), %r8⸩

def b3 : Program := ⸨prog|
kr_x_get__probe:
  movq (%r8,%rax), %rdx
  testq %rdx, %rdx
  je kr_x_get__miss
  cmpl %edi, %edx
  je kr_x_get__hit
  addq $8, %rax
  andq 560(%r14), %rax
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
  cmpq $0, 536(%r14)
  jne lm_get
  xorl %eax, %eax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5

theorem code_eq_text : code = ConLecheX86.Text.F8Tower1.fn.kr_x_get := by rfl

variable [XHost]

inductive Cut | entry | probe (d : Nat) | miss

/-- What holds at the probe head after `d` probes. -/
def ProbeRegs (x : Args) (t : MachineData) (d : Nat) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  XOK x.t ∧ LOK x.l ∧ s.regs.rdi.toBitVec.toNat = x.h ∧ x.h < 2 ^ 32 ∧ x.n < 2 ^ 64 ∧
  s.regs.r8.toBitVec = x.t.mbase ∧
  (∃ k, XImg.xslot x.e x.f = some k ∧ s.regs.r9.toBitVec.toNat = k) ∧
  s.regs.rax.toBitVec.toNat = 8 * x.t.walk (x.t.home x.h) d ∧ d < x.t.n ∧
  x.t.findAux x.h (x.t.n - d) d = x.t.find x.h ∧
  (∀ e, e < d → x.t.slot (x.t.walk (x.t.home x.h) e) ≠ 0#64) ∧
  xGetC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8 ∧ StackOK 0 s ∧ Kraken.X64.Stack.EntryAligned s

def MissRegs (x : Args) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  XOK x.t ∧ LOK x.l ∧ s.regs.rdi.toBitVec.toNat = x.h ∧ x.h < 2 ^ 32 ∧ x.n < 2 ^ 64 ∧
  (∃ k, XImg.xslot x.e x.f = some k ∧ s.regs.r9.toBitVec.toNat = k) ∧
  x.t.get x.e x.f x.h = 0 ∧
  xGetC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8 ∧ StackOK 0 s ∧ Kraken.X64.Stack.EntryAligned s

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "kr_x_get" | .probe _ => "kr_x_get__probe" | .miss => "kr_x_get__miss"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        xGetC.args x s ∧ xGetC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8 ∧ StackOK 0 s ∧
        Kraken.X64.Stack.EntryAligned s
    | .probe d => ProbeRegs x t d
    | .miss => MissRegs x t
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (xGetC.pre x t.noMem ∗ R))
    | .probe _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (cells s.regs.r14.toBitVec x ∗ R))
    | .miss => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (cells s.regs.r14.toBitVec x ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .probe d => fun _ => x.t.n - d
    | .miss => fun _ => 0

/-- A return: what the contract's outcome asks, from the result and the memory. -/
theorem xg_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec.toNat = ans x)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (cells t.regs.r14.toBitVec x ∗ R)) :
    xGetC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [xGetC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left ?_)) hm
  exact SepProp.pure_intro hres

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (xGetC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hlok, hdi, hh, hsi, hnb⟩, ⟨hS, hM, hB, hL⟩, hrs, hstk, hal⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [xGetC_pre]
  simp only [cells, TowerCell, XCells, OvlNCell, LCells]
  rw [← h14]
  have hpow : x.t.n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hok.lg_le
  have hf0 : x.t.findAux x.h (x.t.n - 0) 0 = x.t.find x.h := by rw [Nat.sub_zero]; rfl
  have hr0 := XB.rax0 x.t hdi hok.lg_pos hok.lg_le
  xrun hk
  ·
    have he := XB.e_false (by assumption)
    have hn0 := XB.f_ne hsi (c := 0) (by assumption) (by decide)
    have hn1 := XB.f_ne hsi (c := 1) (by assumption) (by decide)
    have hx : XImg.xslot x.e x.f = none := by simp [XImg.xslot, he, hn0, hn1]
    xend
    refine xg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ?_ ?_
    · rw [XL.ans_none hx]; rfl
    · rw [hsp, h14] at hm; simp only [cells, TowerCell, XCells, OvlNCell, LCells]; xsep hm
  ·
    have he := XB.e_true (by assumption)
    have hn0 := XB.f_ne hsi (c := 0) (by assumption) (by decide)
    have hn2 := XB.f_ne hsi (c := 2) (by assumption) (by decide)
    have hn3 := XB.f_ne hsi (c := 3) (by assumption) (by decide)
    have hn1 := XB.f_ne hsi (c := 1) (by assumption) (by decide)
    have hx : XImg.xslot x.e x.f = none := by simp [XImg.xslot, he, hn0, hn2, hn3, hn1]
    xend
    refine xg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ?_ ?_
    · rw [XL.ans_none hx]; rfl
    · rw [hsp, h14] at hm; simp only [cells, TowerCell, XCells, OvlNCell, LCells]; xsep hm
  ·
    have he := XB.e_true (by assumption)
    have hq := XB.f_eq hsi (c := 0) (by assumption) (by decide)
    have hx : XImg.xslot x.e x.f = some 3 := by simp [XImg.xslot, he, hq]
    xcut (.probe 0)
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hok, hlok, hdi, hh, hnb, rfl, ⟨3, hx, rfl⟩, hr0,
        Nat.two_pow_pos _, hf0, fun e he => absurd he (Nat.not_lt_zero e), ⟨hS, hM, hB, hL⟩, hrs, hstk, hal⟩
    · simp only [cells, TowerCell, XCells, OvlNCell, LCells]; xsep hm
    · show x.t.n - 0 < 2 ^ 64
      omega
  ·
    have he := XB.e_true (by assumption)
    have hq := XB.f_eq hsi (c := 2) (by assumption) (by decide)
    have hx : XImg.xslot x.e x.f = some 2 := by simp [XImg.xslot, he, hq]
    xcut (.probe 0)
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hok, hlok, hdi, hh, hnb, rfl, ⟨2, hx, rfl⟩, hr0,
        Nat.two_pow_pos _, hf0, fun e he => absurd he (Nat.not_lt_zero e), ⟨hS, hM, hB, hL⟩, hrs, hstk, hal⟩
    · simp only [cells, TowerCell, XCells, OvlNCell, LCells]; xsep hm
    · show x.t.n - 0 < 2 ^ 64
      omega
  ·
    have he := XB.e_true (by assumption)
    have hq := XB.f_eq hsi (c := 3) (by assumption) (by decide)
    have hx : XImg.xslot x.e x.f = some 4 := by simp [XImg.xslot, he, hq]
    xcut (.probe 0)
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hok, hlok, hdi, hh, hnb, rfl, ⟨4, hx, rfl⟩, hr0,
        Nat.two_pow_pos _, hf0, fun e he => absurd he (Nat.not_lt_zero e), ⟨hS, hM, hB, hL⟩, hrs, hstk, hal⟩
    · simp only [cells, TowerCell, XCells, OvlNCell, LCells]; xsep hm
    · show x.t.n - 0 < 2 ^ 64
      omega
  ·
    have he := XB.e_true (by assumption)
    have hq := XB.f_eq hsi (c := 1) (by assumption) (by decide)
    have hx : XImg.xslot x.e x.f = some 5 := by simp [XImg.xslot, he, hq]
    xcut (.probe 0)
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hok, hlok, hdi, hh, hnb, rfl, ⟨5, hx, rfl⟩, hr0,
        Nat.two_pow_pos _, hf0, fun e he => absurd he (Nat.not_lt_zero e), ⟨hS, hM, hB, hL⟩, hrs, hstk, hal⟩
    · simp only [cells, TowerCell, XCells, OvlNCell, LCells]; xsep hm
    · show x.t.n - 0 < 2 ^ 64
      omega
  ·
    have he := XB.e_false (by assumption)
    have hq := XB.f_eq hsi (c := 0) (by assumption) (by decide)
    have hx : XImg.xslot x.e x.f = some 0 := by simp [XImg.xslot, he, hq]
    xcut (.probe 0)
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hok, hlok, hdi, hh, hnb, rfl, ⟨0, hx, rfl⟩, hr0,
        Nat.two_pow_pos _, hf0, fun e he => absurd he (Nat.not_lt_zero e), ⟨hS, hM, hB, hL⟩, hrs, hstk, hal⟩
    · simp only [cells, TowerCell, XCells, OvlNCell, LCells]; xsep hm
    · show x.t.n - 0 < 2 ^ 64
      omega
  ·
    have he := XB.e_false (by assumption)
    have hq := XB.f_eq hsi (c := 1) (by assumption) (by decide)
    have hx : XImg.xslot x.e x.f = some 1 := by simp [XImg.xslot, he, hq]
    xcut (.probe 0)
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hok, hlok, hdi, hh, hnb, rfl, ⟨1, hx, rfl⟩, hr0,
        Nat.two_pow_pos _, hf0, fun e he => absurd he (Nat.not_lt_zero e), ⟨hS, hM, hB, hL⟩, hrs, hstk, hal⟩
    · simp only [cells, TowerCell, XCells, OvlNCell, LCells]; xsep hm
    · show x.t.n - 0 < 2 ^ 64
      omega

set_option maxHeartbeats 4000000 in
theorem r_probe {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (xGetC.Outcome 0 x R ra t) (.probe d) := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hok, hlok, hdi, hh, hnb, hr8, ⟨kk, hxs, hr9⟩, hrax, hd, hfind, hprev,
    ⟨hS, hM, hB, hL⟩, hrs, hstk, hal⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [cells, TowerCell, XCells, OvlNCell, LCells]
  rw [← hr8]
  rw [← hr8] at hM
  have hwl' : x.t.walk (x.t.home x.h) d < x.t.n := XL.walk_lt _ _ _
  have hwl : x.t.walk (x.t.home x.h) d < x.t.slots.length := by rw [hok.len]; exact hwl'
  have hi : s.regs.rax.toBitVec.toNat / 8 = x.t.walk (x.t.home x.h) d := by omega
  have hrw : x.t.rbase.toNat + 8 * x.t.recs.length < 2 ^ 64 := hok.rwrap
  have hrl : x.t.recs.length = 4 * x.t.rlim := hok.rlen
  have hrlc : x.t.rlim ≤ cXrec := hok.rlim_le
  have hk4 : kk < 6 := XL.xslot_lt hxs
  have hnd : x.t.n - d = (x.t.n - (d + 1)) + 1 := by omega
  have hsl : x.t.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = x.t.slot (x.t.walk (x.t.home x.h) d) := by
    rw [hi]; rfl
  xrun hk
  ·
    have hz : x.t.slot (x.t.walk (x.t.home x.h) d) = 0#64 := by rw [← hsl]; assumption
    have hnone : x.t.find x.h = none := by rw [← hfind, hnd, XL.findAux_miss x.t hz]
    xcut .miss
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hok, hlok, hdi, hh, hnb, ⟨kk, hxs, hr9⟩,
        XL.get_miss x.t hxs hnone, ⟨hS, hr8 ▸ hM, hB, hL⟩, hrs, hstk, hal⟩
    · simp only [cells, TowerCell, XCells, OvlNCell, LCells]
      rw [hr8] at hm
      xsep hm
    · show 0 < x.t.n - d
      omega
  ·
    have hnz := XB.ne_of_beq0 (by assumption)
    have hne := XB.lo32_of_ne hdi hh (by assumption)
    rw [hsl] at hnz hne
    have hd1 : d + 1 < x.t.n := by
      refine Nat.lt_of_not_le fun hc => ?_
      obtain ⟨de, hde, hz⟩ := XL.exists_empty hok (x.t.home x.h)
      rcases Nat.lt_or_ge de d with h | h
      · exact hprev de h hz
      · have : de = d := by omega
        subst this; exact hnz hz
    xcut (.probe (d + 1))
    · refine ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hok, hlok, hdi, hh, hnb, hr8, ⟨kk, hxs, hr9⟩, ?_,
        hd1, ?_, ?_, ⟨hS, hr8 ▸ hM, hB, hL⟩, hrs, hstk, hal⟩
      · show ((s.regs.rax.toBitVec + 8#64) &&& BitVec.ofNat 64 ((x.t.n - 1) * 8)).toNat =
          8 * x.t.walk (x.t.home x.h) (d + 1)
        rw [XB.wrap8 x.t hrax hwl' hok.lg_le, XL.walk_succ]
      · rw [← hfind, hnd, XL.findAux_next x.t hnz hne]
      · intro e he
        rcases Nat.lt_or_ge e d with h | h
        · exact hprev e h
        · have : e = d := by omega
          subst this; exact hnz
    · simp only [cells, TowerCell, XCells, OvlNCell, LCells]
      rw [hr8] at hm
      xsep hm
    · show x.t.n - (d + 1) < x.t.n - d
      omega
  ·
    have hnz := XB.ne_of_beq0 (by assumption)
    have hl := XB.lo32_of_eq hdi hh (by assumption)
    rw [hsl] at hnz hl
    have hsome : x.t.find x.h = some (x.t.walk (x.t.home x.h) d) := by
      rw [← hfind, hnd, XL.findAux_hit x.t hnz hl]
    have hres := XL.get_hit x.t hxs hsome
    have hidx := hok.idx _ hwl' hnz
    have htop := hok.top_le
    generalize hv : x.t.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = v at *
    rw [← hsl, XB.hi32_eq] at hidx hres
    have hX : v.toNat / 2 ^ 32 < 2 ^ 30 := by unfold cXrec at hrlc; omega
    have hb32 : x.t.rbase.toNat + 32 * (v.toNat / 2 ^ 32) < 2 ^ 64 := by omega
    have hA' := XB.rec_addr32 hX hb32
    generalize hA : x.t.rbase + v >>> 32 <<< 5 = A at *
    have hX2 : 4 * (v.toNat / 2 ^ 32) + 2 < x.t.recs.length := by omega
    have hgv : x.t.get x.e x.f x.h = (BitVec.setWidth 64 (BitVec.setWidth 32
        (x.t.recs.getD ((A + s.regs.r9.toBitVec * 4#64 - x.t.rbase).toNat / 8) 0#64 >>>
          (8 * ((A + s.regs.r9.toBitVec * 4#64 - x.t.rbase).toNat % 8))))).toNat := by
      rw [hres, XB.rec_off32 hA' hr9 (by omega) (by omega), XB.rec_val32]
      rfl
    xrun hk
    ·
      have hz0 : x.t.get x.e x.f x.h = 0 := by
        rw [hgv]; exact XB.lo32_eq_zero (by assumption)
      xcut .miss
      · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hok, hlok, hdi, hh, hnb, ⟨kk, hxs, hr9⟩, hz0,
          ⟨hS, hr8 ▸ hM, hB, hL⟩, hrs, hstk, hal⟩
      · simp only [cells, TowerCell, XCells, OvlNCell, LCells]
        rw [hr8] at hm
        xsep hm
      · show 0 < x.t.n - d
        omega
    ·
      have hnzv : x.t.get x.e x.f x.h ≠ 0 := by
        rw [hgv]; exact XB.lo32_ne_zero (by assumption)
      xend
      refine xg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
        ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
      · rw [XL.ans_hit hxs hnzv, hgv]
      · rw [hsp, h14, hr8] at hm
        simp only [cells, TowerCell, XCells, OvlNCell, LCells]
        xsep hm

set_option maxHeartbeats 1000000 in
theorem r_miss {k : Nat} (hk : XInfixAt code k)
    (hl : LmGet.lmGetC.Meets 0 (Kraken.Labels.label! "lm_get")) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (xGetC.Outcome 0 x R ra t) .miss := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hok, hlok, hdi, hh, hnb, ⟨kk, hxs, hr9⟩, hz, ⟨hS, hM, hB, hL⟩, hrs, hstk,
    hal⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hk4 : kk < 6 := XL.xslot_lt hxs
  simp only [cells, TowerCell, XCells, OvlNCell, LCells]
  xrun hk
  ·
    have hn : x.n ≠ 0 := XB.ovl_ne (by assumption)
    refine exit_runs (fun m hm => ?_)
    refine hl.use (x := ⟨x.l, x.h, kk⟩)
      (R := (XCells s.regs.r14.toBitVec x.t ∗ TowerCell s.regs.r14.toBitVec x.e ∗
        OvlNCell s.regs.r14.toBitVec x.n) ∗ R) (ra := ra) ?_ ?_ ?_ ?_
      (fun st hst => Eventually.done _ (Or.inl ?_))
    · refine Tail.call_of_heap hal hdf (by decide) ?_
      simp only [LmGet.lmGetC_pre, TowerCell, XCells, OvlNCell, LCells, BitVec.sub_zero, memRegion_zero,
        SepProp.emp_sepConj]
      xsep hm
    · exact ⟨hlok, by rw [hdi]; exact Nat.mod_eq_of_lt hh,
        by rw [hr9]; exact Nat.mod_eq_of_lt (by show kk < 2 ^ 32; omega),
        by show kk < 8; omega⟩
    · exact ⟨hS, hL⟩
    · exact hstk
    · refine Tail.outcome_tail hst hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ (fun _ _ => trivial)
        (fun _ _ h => False.elim h)
      intro s''
      simp only [LmGet.lmGetC, xGetC, cells, TowerCell, XCells, OvlNCell, LCells]
      rw [← h14, SepProp.sepConj_assoc]
      refine SepProp.pure_elim fun hr => ?_
      exact SepProp.pure_intro (by rw [XL.ans_phase hxs hz hn]; exact hr)
  ·
    have hn0 : x.n = 0 := XB.ovl_zero hnb (by assumption)
    xend
    refine xg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ?_ ?_
    · rw [XL.ans_out hxs hz hn0]; rfl
    · rw [hsp, h14] at hm
      simp only [cells, TowerCell, XCells, OvlNCell, LCells]
      xsep hm

end ConLecheX86.Prove.Kept.XGet

namespace ConLecheX86.Prove.Kept.XGet

variable [XHost]

/-- **`kr_x_get` meets its contract** on every host that holds its code, at every placement `k`, relative to
`lm_get`'s contract at the label `lm_get` (`hl`). -/
theorem xGet_meets_code {k : Nat} (hk : XInfixAt code k)
    (hl : LmGet.lmGetC.Meets 0 (Kraken.Labels.label! "lm_get")) :
    xGetC.Meets 0 (Kraken.Labels.label! "kr_x_get") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .probe d => r_probe hk x R ra t d | .miss => r_miss hk hl x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc,
      hstk.ret (by decide), hstk, hal⟩
    hmem

theorem kr_x_get_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F8Tower1.fn.kr_x_get k)
    (hl : LmGet.lmGetC.Meets 0 (Kraken.Labels.label! "lm_get")) :
    xGetC.Meets 0 (Kraken.Labels.label! "kr_x_get") :=
  xGet_meets_code (code_eq_text ▸ hk) hl

end ConLecheX86.Prove.Kept.XGet
