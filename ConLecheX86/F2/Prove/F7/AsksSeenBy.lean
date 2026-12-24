import ConLecheX86.F2.Prove.F7.AsksCode
import ConLecheX86.Hand.Prove.Kept.XSeenBy

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.Kept (nres guard_eq)
open ConLecheX86.F2.Prove.Kept.KrFarX
open ConLecheX86.Hand.Prove.Kept.XSeenBy

namespace ConLecheX86.F2.Prove.F7.AsksSeenBy

structure ArgsN extends Args where
  n : BitVec 64

def cntA (a : Nat) (n : BitVec 64) : BitVec 64 := if a = 0 then n + 1#64 else n

theorem cnt_stays {a v : Nat} {n : BitVec 64} (h : a = v) (hv : v ≠ 0) : n = cntA a n := by
  unfold cntA; rw [h, ite_eq_right hv]

theorem cnt_up {a : Nat} {n : BitVec 64} (h : a = 0) : n + 1#64 = cntA a n := by
  unfold cntA; rw [h, ite_eq_left rfl]

theorem off28 {A b : BitVec 64} {X : Nat} (hA : A.toNat = b.toNat + 32 * X) (hb : b.toNat + 32 * X + 32 ≤ 2 ^ 64) : (A + 28#64 - b).toNat = 32 * X + 4 * 7 := by
  rw [BitVec.toNat_sub, BitVec.toNat_add, hA, BitVec.toNat_ofNat]
  lia

variable [XHost]

def asC : Contract ArgsN where
  pre x t := (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.us ∗ XCells t.regs.r14.toBitVec x.t) ∗ ((t.regs.r14.toBitVec + 3768#64) ↦₆₄ x.n)
  args x t := t.regs.rdi.toBitVec.toNat = x.h ∧ t.regs.rsi.toBitVec.toNat = x.i ∧ x.h < x.us.length ∧ x.us.length ≤ 2 ^ 32 ∧ XOK x.t
  post x t s := ⌜s.regs.rax.toBitVec.toNat = ans x.toArgs⌝ ∗
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.us ∗ XCells t.regs.r14.toBitVec (after x.toArgs)) ∗ ((t.regs.r14.toBitVec + 3768#64) ↦₆₄ cntA (ans x.toArgs) x.n))
  acc x t := RdOK t.regs.r15.toBitVec (4 * x.us.length) ∧ WrOK t.regs.r14.toBitVec 4096 ∧
    WrOK x.t.mbase (8 * x.t.slots.length) ∧ WrOK x.t.rbase (8 * x.t.recs.length)

theorem asC_pre (x : ArgsN) (t : MachineData) :
    asC.pre x t = ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.us ∗ XCells t.regs.r14.toBitVec x.t) ∗ ((t.regs.r14.toBitVec + 3768#64) ↦₆₄ x.n)) := rfl

inductive Cut | entry | probe (p : Nat) (far : Bool)

/-- What holds at the probe head with the place `p` in `rax`: in the first group of the key's path (`far = false`), or where `kr_far_x` says that the walk stops. -/
def ProbeRegs (x : ArgsN) (t : MachineData) (p : Nat) (far : Bool) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  XOK x.t ∧ s.regs.rdi.toBitVec.toNat = x.h ∧ x.h < 2 ^ 32 ∧ nres x.us x.h = false ∧
  s.regs.r8.toBitVec = x.t.mbase ∧ s.regs.r11.toBitVec.toNat = mk x.i ∧
  s.regs.rax.toBitVec.toNat = 8 * p ∧ (if far then p = x.t.stop x.h else x.t.Front x.h p) ∧
  asC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8 ∧ StackOK 72 s ∧ Kraken.X64.Stack.EntryAligned s

def cuts (x : ArgsN) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "asks_seen_by" | .probe _ _ => "asks_seen_by__probe"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        asC.args x s ∧ asC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8 ∧ StackOK 72 s ∧
        Kraken.X64.Stack.EntryAligned s
    | .probe p far => ProbeRegs x t p far
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 72) 72 ∗ (asC.pre x t.noMem ∗ R))
    | .probe _ _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 72) 72 ∗
        (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us ∗ XCells s.regs.r14.toBitVec x.t) ∗ ((s.regs.r14.toBitVec + 3768#64) ↦₆₄ x.n)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .probe p far => fun _ => if far then 1 else 18 - p % 16

/-- A return: what the contract's outcome asks, from the result and the memory. -/
theorem as_ret {x : ArgsN} {w : BitVec 64} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec.toNat = ans x.toArgs) (hw : w = cntA (ans x.toArgs) x.n)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 72#64) 72 ∗
      (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.us ∗ XCells t.regs.r14.toBitVec (after x.toArgs)) ∗ ((t.regs.r14.toBitVec + 3768#64) ↦₆₄ w)) ∗ R)) :
    asC.Outcome 72 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  subst hw
  apply sysv_ret_mem (by lia)
  simp only [asC]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left ?_))) hm
  exact SepProp.pure_intro hres

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.Asks.codeSeenBy k) (x : ArgsN) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (asC.Outcome 72 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hsi, hlen, hcap, hok⟩, ⟨hB, hS, hM, hR⟩, hrs, hstk, hal⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [asC_pre]
  simp only [XCells]
  rw [← h14, ← h15]
  have hS' : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hS
  have hh : x.h < 2 ^ 32 := by lia
  have hh60 : s.regs.rdi.toBitVec.toNat < 2 ^ 60 := by lia
  have hpow : x.t.n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hok.lg_le
  have hr0 := XGet.XB.raxN x.t (D := 15360#64) hok.ord rfl (by decide) hdi hh hok.lg_pos hok.lg_le
  have hfr := x.t.front_home x.h
  xrun hk
  ·
    have hg : x.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32 = 0#32 := by assumption
    rw [hdi] at hg
    have hn : nres x.us x.h = false := by
      have := ConLecheX86.F2.Prove.Kept.guard_eq x.us x.h; rw [hg] at this; simpa using this
    have h11 := mark_reg hsi
    xcut (.probe (x.t.place x.h 0) false)
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hok, hdi, hh, hn, rfl, h11, hr0,
        hfr, ⟨hB, hS, hM, hR⟩, hrs, hstk, hal⟩
    · simp only [XCells]; xsep hm
    · show 18 - x.t.place x.h 0 % 16 < 2 ^ 64
      lia
  ·
    have hg : ((x.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32) == 0#32) = false := by assumption
    rw [hdi, ConLecheX86.F2.Prove.Kept.guard_eq] at hg
    have hn : nres x.us x.h = true := by simpa using hg
    xend
    refine as_ret (w := x.n) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ?_ ?_ ?_
    · rw [ans_nres hn]; rfl
    · exact cnt_stays (by rw [ans_nres hn]) (by decide)
    · rw [after_nres hn]
      rw [hsp, h14, h15] at hm
      simp only [XCells]
      xsep hm

set_option maxHeartbeats 4000000 in
theorem r_probe {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.Asks.codeSeenBy k) (hfar : farXC.Meets 56 (Kraken.Labels.label! "kr_far_x")) (x : ArgsN) (R : SepProp)
    (ra : Int64) (t : MachineData) (p : Nat) (far : Bool) :
    (cuts x R ra t).Region (asC.Outcome 72 x R ra t) (.probe p far) := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hok, hdi, hh, hn, hr8, h11, hrax, hwhere, ⟨hB, hS, hM, hR⟩, hrs,
    hstk, hal⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [XCells]
  rw [← hr8]
  rw [← hr8] at hM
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
  have hwl : p < x.t.slots.length := by rw [hok.len]; exact hpn
  have hi : s.regs.rax.toBitVec.toNat / 8 = p := by lia
  obtain ⟨hsr, hsw⟩ := id hstk
  have hmw : s.regs.r8.toBitVec.toNat + 8 * x.t.slots.length < 2 ^ 64 := by rw [hr8]; exact hok.mwrap
  have hrw : x.t.rbase.toNat + 8 * x.t.recs.length < 2 ^ 64 := hok.rwrap
  have hrl : x.t.recs.length = 4 * x.t.rlim := hok.rlen
  have hrc := hok.rlim_le
  simp only [cXrec] at hrc
  have hsl : x.t.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = x.t.slot p := by
    rw [hi]; rfl
  xrun hk
  ·
    have hnz := XGet.XB.ne_of_beq0 (show (x.t.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 == 0#64) = false by assumption)
    have hne := XGet.XB.lo32_of_ne hdi hh (by assumption)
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
      · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hok, hdi, hh, hn, hr8, h11, 
          by show (s.regs.rax.toBitVec + 8#64).toNat = _; rw [BitVec.toNat_add, hrax]; show (8 * p + 8) % 2 ^ 64 = _; lia,
          XImg.front_next hok.ord hok.lg_pos hwhere hoth hp16, ⟨hB, hS, hr8 ▸ hM, hR⟩, hrs, hstk, hal⟩
      · simp only [XCells]
        rw [hr8] at hm
        xsep hm
      · show 18 - (p + 1) % 16 < 18 - p % 16
        lia
  ·
    have hnz := XGet.XB.ne_of_beq0 (show (x.t.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 == 0#64) = false by assumption)
    have hne := XGet.XB.lo32_of_ne hdi hh (by assumption)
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
      case hacc => exact ⟨RdOK.of_wr hS, hr8 ▸ RdOK.of_wr hM⟩
      case hstk =>
        simp only [Reg64s.get64]
        refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hret =>
        intro s' _
        refine wpS_far (fun hφ => ?_)
        obtain ⟨hrax', hkr⟩ := hφ
        have hdi' : s'.regs.rdi = s.regs.rdi := hkr.rdi
        have h8' : s'.regs.r8 = s.regs.r8 := hkr.r8
        have h11' : s'.regs.r11 = s.regs.r11 := hkr.r11
        have hrax' : s'.regs.rax.toBitVec.toNat = 8 * x.t.stop x.h := hrax'
        xrun hk
        xcut (.probe (x.t.stop x.h) true)
        · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, rfl, hkept, hok, by show s'.regs.rdi.toBitVec.toNat = x.h; rw [hdi']; exact hdi, hh, hn,
            (congrArg UInt64.toBitVec h8').trans hr8, by show s'.regs.r11.toBitVec.toNat = mk x.i; rw [h11']; exact h11, hrax', rfl,
            ⟨hB, hS, hr8 ▸ hM, hR⟩, hrs, hstk, hal⟩
        · simp only [XCells]
          rw [room_far]
          simp only [FarCells] at hm
          xsep hm
        · show 1 < 18 - p % 16
          lia
  ·
    have hz : x.t.slot p = 0#64 := by rw [← hsl]; assumption
    have hstop' : x.t.stop x.h = p := hstop (XImg.not_other.mpr (.inl hz))
    have hc1 : (BitVec.ofNat 64 x.t.count).ult (BitVec.ofNat 64 x.t.limit) = true := by assumption
    have hc2 : (BitVec.ofNat 64 x.t.top).ult (BitVec.ofNat 64 x.t.rlim) = true := by assumption
    have hpow : x.t.n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hok.lg_le
    have hlt : x.t.limit < 2 ^ 64 := by have := hok.limit_lt; lia
    have hct : x.t.count < 2 ^ 64 := by have := hok.limit; lia
    have htl : x.t.top < 2 ^ 64 := by have := hok.top_le; lia
    have hrl64 : x.t.rlim < 2 ^ 64 := by lia
    rw [ConLecheX86.F2.Prove.Kept.XPut.PL.ult_ofNat hct hlt, decide_eq_true_iff] at hc1
    rw [ConLecheX86.F2.Prove.Kept.XPut.PL.ult_ofNat htl hrl64, decide_eq_true_iff] at hc2
    have hc30 : x.t.top < 2 ^ 30 := by lia
    have hb34 : x.t.rbase.toNat + 32 * x.t.top < 2 ^ 64 := by lia
    have hA' := ConLecheX86.F2.Prove.Kept.XPut.PL.new_addr hc30 hb34
    obtain ⟨A, hA⟩ : ∃ A, x.t.rbase + BitVec.ofNat 64 x.t.top <<< 5 = A := ⟨_, rfl⟩
    rw [hA] at hA' ⊢
    have hX2 : 4 * x.t.top + 3 < x.t.recs.length := by lia
    xrun hk
    xend
    have hzs : x.t.slot (x.t.stop x.h) = 0#64 := by rw [hstop']; exact hz
    refine as_ret (w := x.n + 1#64) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ?_ ?_ ?_
    · rw [ans_new hn hzs ⟨hc1, hc2⟩]; rfl
    · exact cnt_up (by rw [ans_new hn hzs ⟨hc1, hc2⟩])
    · rw [after_empty hn hzs, ConLecheX86.F2.Prove.Kept.XPut.PL.putK_new x.t hzs ⟨hc1, hc2⟩]
      have ho0 : (A - x.t.rbase).toNat = 32 * x.t.top := ConLecheX86.F2.Prove.Kept.XPut.PL.sub_off hA'
      have ho8 : (A + 8#64 - x.t.rbase).toNat = 32 * x.t.top + 8 :=
        ConLecheX86.F2.Prove.Kept.XPut.PL.sub_off8 hA' (by lia)
      have ho16 : (A + 16#64 - x.t.rbase).toNat = 32 * x.t.top + 16 :=
        ConLecheX86.F2.Prove.Kept.XPut.PL.sub_off16 hA' (by lia)
      have ho24 : (A + 24#64 - x.t.rbase).toNat = 32 * x.t.top + 24 :=
        ConLecheX86.F2.Prove.Kept.XPut.PL.sub_off24 hA' (by lia)
      have hoff := off28 hA' (by lia)
      have e0 : 32 * x.t.top / 8 = 4 * x.t.top := by lia
      have e8 : (32 * x.t.top + 8) / 8 = 4 * x.t.top + 1 := by lia
      have e16 : (32 * x.t.top + 16) / 8 = 4 * x.t.top + 2 := by lia
      have e24 : (32 * x.t.top + 24) / 8 = 4 * x.t.top + 3 := by lia
      have e1 : (32 * x.t.top + 4 * 7) / 8 = 4 * x.t.top + 7 / 2 := by lia
      have e2 : (32 * x.t.top + 4 * 7) % 8 = 4 * (7 % 2) := by lia
      obtain ⟨P, hP⟩ : ∃ P, BitVec.ofNat 64 (x.h + 2 ^ 32 * x.t.top) = P := ⟨_, rfl⟩
      have hsv := ConLecheX86.F2.Prove.Kept.XPut.PL.slot_val hdi hh hc30
      rw [hP] at hsv
      rw [ho0, ho8, ho16, ho24, hoff, e0, e8, e16, e24, e1, e2, mark32 h11, hr8, hi, ← hstop', hsv,
        BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat, hsp, h14, h15] at hm
      rw [hP]
      simp only [XCells, XImg.setRec, XImg.n] at hm ⊢
      xsep hm
  ·
    have hz : x.t.slot p = 0#64 := by rw [← hsl]; assumption
    have hstop' : x.t.stop x.h = p := hstop (XImg.not_other.mpr (.inl hz))
    have hc : (BitVec.ofNat 64 x.t.count).ult (BitVec.ofNat 64 x.t.limit) = false := by assumption
    have hpow : x.t.n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hok.lg_le
    have hlt : x.t.limit < 2 ^ 64 := by have := hok.limit_lt; lia
    have hct : x.t.count < 2 ^ 64 := by have := hok.limit; lia
    rw [ConLecheX86.F2.Prove.Kept.XPut.PL.ult_ofNat hct hlt] at hc
    have hzs : x.t.slot (x.t.stop x.h) = 0#64 := by rw [hstop']; exact hz
    have hnc : ¬ (x.t.count < x.t.limit ∧ x.t.top < x.t.rlim) :=
      fun hc' => by simp only [decide_eq_false_iff_not] at hc; exact hc hc'.1
    xend
    refine as_ret (w := x.n) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ?_ ?_ ?_
    · rw [ans_full hn hzs hnc]; rfl
    · exact cnt_stays (by rw [ans_full hn hzs hnc]) (by decide)
    · rw [after_empty hn hzs, ConLecheX86.F2.Prove.Kept.XPut.PL.putK_full x.t hzs hnc]
      rw [hr8, hsp, h14, h15] at hm
      simp only [XCells]
      xsep hm
  ·
    have hz : x.t.slot p = 0#64 := by rw [← hsl]; assumption
    have hstop' : x.t.stop x.h = p := hstop (XImg.not_other.mpr (.inl hz))
    have hc : (BitVec.ofNat 64 x.t.top).ult (BitVec.ofNat 64 x.t.rlim) = false := by assumption
    have htl : x.t.top < 2 ^ 64 := by have := hok.top_le; lia
    rw [ConLecheX86.F2.Prove.Kept.XPut.PL.ult_ofNat htl (by lia)] at hc
    have hzs : x.t.slot (x.t.stop x.h) = 0#64 := by rw [hstop']; exact hz
    have hnc : ¬ (x.t.count < x.t.limit ∧ x.t.top < x.t.rlim) :=
      fun hc' => by simp only [decide_eq_false_iff_not] at hc; exact hc hc'.2
    xend
    refine as_ret (w := x.n) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ?_ ?_ ?_
    · rw [ans_full hn hzs hnc]; rfl
    · exact cnt_stays (by rw [ans_full hn hzs hnc]) (by decide)
    · rw [after_empty hn hzs, ConLecheX86.F2.Prove.Kept.XPut.PL.putK_full x.t hzs hnc]
      rw [hr8, hsp, h14, h15] at hm
      simp only [XCells]
      xsep hm
  ·
    have hnz := XGet.XB.ne_of_beq0 (by assumption)
    have hl := XGet.XB.lo32_of_eq hdi hh (by assumption)
    rw [hsl] at hnz hl
    have hstop' : x.t.stop x.h = p := hstop (XImg.not_other.mpr (.inr hl))
    have hidx := hok.idx _ hpn hnz
    have htop := hok.top_le
    obtain ⟨sv, hv⟩ : ∃ sv, x.t.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = sv := ⟨_, rfl⟩
    rw [hv] at hsl ⊢
    rw [← hsl, XGet.XB.hi32_eq] at hidx
    have hX : sv.toNat / 2 ^ 32 < 2 ^ 30 := by lia
    have hb34 : x.t.rbase.toNat + 32 * (sv.toNat / 2 ^ 32) < 2 ^ 64 := by lia
    have hA' := XGet.XB.rec_addr32 hX hb34
    obtain ⟨A, hA⟩ : ∃ A, x.t.rbase + sv >>> 32 <<< 5 = A := ⟨_, rfl⟩
    rw [hA] at hA' ⊢
    have hX2 : 4 * (sv.toNat / 2 ^ 32) + 3 < x.t.recs.length := by lia
    have hnzs : x.t.slot (x.t.stop x.h) ≠ 0#64 := by rw [hstop']; exact hnz
    have hhs : hi32 (x.t.slot (x.t.stop x.h)) = sv.toNat / 2 ^ 32 := by
      rw [hstop', ← hsl, XGet.XB.hi32_eq]
    have hoff := off28 hA' (by lia)
    have h0v : x.rd 0 = (BitVec.setWidth 32 (x.t.recs.getD ((A - x.t.rbase).toNat / 8) 0#64)).toNat := by
      have h := XGet.XB.rec_val32 x.t.recs (sv.toNat / 2 ^ 32) 0
      rw [ConLecheX86.F2.Prove.Kept.XPut.PL.sub_off hA', Args.rd, hhs]
      refine Eq.trans h.symm ?_
      rw [Nat.mul_zero, Nat.add_zero, show 8 * (32 * (sv.toNat / 2 ^ 32) % 8) = 0 by lia, BitVec.ushiftRight_zero, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide))
    have h7v : x.rd 7 = (BitVec.setWidth 32 (x.t.recs.getD ((A + 28#64 - x.t.rbase).toNat / 8) 0#64 >>>
        (8 * ((A + 28#64 - x.t.rbase).toNat % 8)))).toNat := by
      have h := XGet.XB.rec_val32 x.t.recs (sv.toNat / 2 ^ 32) 7
      rw [hoff, Args.rd, hhs]
      refine Eq.trans h.symm ?_
      rw [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide))
    have hmk : (BitVec.setWidth 32 s.regs.r11.toBitVec).toNat = mk x.i := by
      rw [mark32 h11, BitVec.toNat_ofNat]; exact Nat.mod_mod _ _
    have hmk64 : mk x.i < 2 ^ 32 := Nat.mod_lt _ (by decide)
    xrun hk
    ·
      have h0 : x.rd 0 = 0 := by rw [h0v]; exact eq0 (by assumption)
      have h7n : x.rd 7 ≠ 0 := by
        rw [h7v]; exact ne0 (by assumption)
      have h7m : x.rd 7 = mk x.i := by rw [h7v, ← hmk]; exact congrArg BitVec.toNat (by assumption)
      xend
      refine as_ret (w := x.n) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_ ?_
      · rw [ans_hit hn hnzs, ite_eq_right (not_not_intro h0), ite_eq_right h7n, ite_eq_left h7m]; rfl
      · exact cnt_stays (by rw [ans_hit hn hnzs, ite_eq_right (not_not_intro h0), ite_eq_right h7n, ite_eq_left h7m]) (by decide)
      · rw [after_kept hnzs (Or.inr h7n)]
        rw [hr8, hsp, h14, h15] at hm
        simp only [XCells]
        xsep hm
    ·
      have h0 : x.rd 0 ≠ 0 := by
        rw [h0v]; exact ne0 (by assumption)
      xend
      refine as_ret (w := x.n) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_ ?_
      · rw [ans_hit hn hnzs, ite_eq_left h0]; rfl
      · exact cnt_stays (by rw [ans_hit hn hnzs, ite_eq_left h0]) (by decide)
      · rw [after_kept hnzs (Or.inl h0)]
        rw [hr8, hsp, h14, h15] at hm
        simp only [XCells]
        xsep hm
    ·
      have h0 : x.rd 0 = 0 := by rw [h0v]; exact eq0 (by assumption)
      have h7z : x.rd 7 = 0 := by rw [h7v]; exact eq0 (by assumption)
      xend
      refine as_ret (w := x.n + 1#64) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_ ?_
      · rw [ans_hit hn hnzs, ite_eq_right (not_not_intro h0), ite_eq_left h7z]
        show (BitVec.setWidth 64 (BitVec.setWidth 32 (x.t.recs.getD ((A + 28#64 - x.t.rbase).toNat / 8) 0#64 >>>
          (8 * ((A + 28#64 - x.t.rbase).toNat % 8))))).toNat = 0
        rw [BitVec.toNat_setWidth, ← h7v, h7z]
      · exact cnt_up (by rw [ans_hit hn hnzs, ite_eq_right (not_not_intro h0), ite_eq_left h7z])
      · rw [after_first hn h0 h7z, ConLecheX86.F2.Prove.Kept.XPut.PL.putK_hit x.t hnzs, hhs]
        have e1 : (32 * (sv.toNat / 2 ^ 32) + 4 * 7) / 8 = 4 * (sv.toNat / 2 ^ 32) + 7 / 2 := by lia
        have e2 : (32 * (sv.toNat / 2 ^ 32) + 4 * 7) % 8 = 4 * (7 % 2) := by lia
        rw [hoff, e1, e2, mark32 h11, hr8, hsp, h14, h15] at hm
        simp only [XCells, XImg.setRec, XImg.n] at hm ⊢
        xsep hm
    ·
      have h0 : x.rd 0 = 0 := by rw [h0v]; exact eq0 (by assumption)
      have h7n : x.rd 7 ≠ 0 := by rw [h7v]; exact ne0 (by assumption)
      have h7m : x.rd 7 ≠ mk x.i := by
        rw [h7v, ← hmk]; exact ne_of_beq0 (by assumption)
      xend
      refine as_ret (w := x.n) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_ ?_
      · rw [ans_hit hn hnzs, ite_eq_right (not_not_intro h0), ite_eq_right h7n, ite_eq_right h7m]; rfl
      · exact cnt_stays (by rw [ans_hit hn hnzs, ite_eq_right (not_not_intro h0), ite_eq_right h7n, ite_eq_right h7m]) (by decide)
      · rw [after_kept hnzs (Or.inr h7n)]
        rw [hr8, hsp, h14, h15] at hm
        simp only [XCells]
        xsep hm

theorem asks_seen_by_meets {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.Asks.codeSeenBy k) (hfar : farXC.Meets 56 (Kraken.Labels.label! "kr_far_x")) :
    asC.Meets 72 (Kraken.Labels.label! "asks_seen_by") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .probe p far => r_probe hk hfar x R ra t p far)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc,
      hstk.ret (by decide), hstk, hal⟩
    hmem

end ConLecheX86.F2.Prove.F7.AsksSeenBy
