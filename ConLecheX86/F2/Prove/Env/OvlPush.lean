import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.OvlPushCode
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.Prove.Store.Acc
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.GenView2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Env.OvlPush
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env

open_if_ns ConLecheX86.F2.Prove.Env

variable [XHost]

theorem ovlPushC_pre (x : PushArgs) (t : MachineData) :
    ovlPushC.pre x t = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      EnvCells t.regs.r14.toBitVec x.e ∗ FuelCell t.regs.r14.toBitVec x.f ∗
      ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.g) ∗
      ((t.regs.r14.toBitVec + 3856#64) ↦₃₂ BitVec.ofNat 32 x.r) ∗ ((t.regs.r14.toBitVec + 3860#64) ↦₃₂ BitVec.ofNat 32 x.p)) := rfl

inductive Cut | entry | probe (d : Nat)

def ProbeRegs (x : PushArgs) (t : MachineData) (d : Nat) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rsi.toBitVec = x.e.mb ∧ s.regs.rdi.toBitVec.toNat = x.c.cv.name ∧
  s.regs.rcx.toBitVec.toNat = chain x.c.cv.name d ∧ s.regs.r9.toBitVec.toNat = x.e.n ∧
  s.regs.r11.toBitVec.toNat = x.o ∧ d ≤ x.f ∧
  x.o < 25165824 ∧ x.c.cv.name ≠ 0 ∧ nw x.img.us x.c.cv.name = 0 ∧ x.e.n < COVL ∧
  x.g % 2 ^ 32 < 2 ^ 28 ∧
  ∀ i, i < d → x.e.mws.getD (chain x.c.cv.name i) 0 ≠ 0#64 ∧ fld (x.e.mws.getD (chain x.c.cv.name i) 0) 0 32 ≠ x.c.cv.name

/-- The access facts at a cut. -/
def CutAcc (x : PushArgs) (s : MachineData) : Prop :=
  StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∧ EnvAcc x.e ∧ RdOK s.regs.rsp.toBitVec 8

def cuts (x : PushArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ovl_push" | .probe _ => "ovl_push__probe"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        ovlPushC.args x s ∧ ovlPushC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .probe d => fun s => ProbeRegs x t d s ∧ CutAcc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (ovlPushC.pre x t.noMem ∗ R))
    | .probe d => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ EnvCells s.regs.r14.toBitVec x.e ∗
          FuelCell s.regs.r14.toBitVec (x.f - d) ∗
          ((s.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.g) ∗
          ((s.regs.r14.toBitVec + 3856#64) ↦₃₂ BitVec.ofNat 32 x.r) ∗ ((s.regs.r14.toBitVec + 3860#64) ↦₃₂ BitVec.ofNat 32 x.p)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .probe d => fun _ => x.f - d

/-- An end at `cl_exhausted`: the contract's give-up, the caller's frame unchanged. -/
theorem push_exh {x : PushArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {A C : SepProp}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ A ∗ (C ∗ R)) :
    ovlPushC.Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := by
  refine Or.inr ⟨⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩, ?_⟩
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- A return of `ovl_push`: what the contract's outcome asks, from the new image and the memory. -/
theorem push_ret {x : PushArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (e' : EnvImg) (f' : Nat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : EnvRep x.st (x.V.pushOvl x.c) x.img e' ∧ EnvGeom x.e e' ∧ f' ≤ x.f ∧
      e'.ews = x.e.ews ∧ e'.et = x.e.et ∧ e'.off = x.e.off ∧ e'.rws = x.e.rws ∧ e'.rt = x.e.rt ∧
      x.g % 2 ^ 32 < 2 ^ 28 ∧ x.p % 2 ^ 32 < 2 ^ 31)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ EnvCells t.regs.r14.toBitVec e' ∗
        FuelCell t.regs.r14.toBitVec f' ∗
        ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 (x.g + 1)) ∗
        ((t.regs.r14.toBitVec + 3856#64) ↦₃₂ BitVec.ofNat 32 ConLecheX86.F2.Prove.Kept.PairHome.hBound) ∗ ((t.regs.r14.toBitVec + 3860#64) ↦₃₂ BitVec.ofNat 32 (x.p + 1))) ∗ R)) :
    ovlPushC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [ovlPushC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right e' (Entails.sepExists_right f' (SepProp.pure_intro hres))

/-! ## Machine words in the forms the stepper leaves -/

omit [XHost] in
theorem home_rcx (X : BitVec 64) {n : Nat} (h : X.toNat % 2 ^ 32 = n) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 X &&& 2097151#32)).toNat = chain n 0 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth, chain_zero]
  have hm : (2097151#32).toNat = 2 ^ 21 - 1 := by decide
  rw [hm, Nat.and_two_pow_sub_one_eq_mod, h]; unfold SLOTS; omega

omit [XHost] in
theorem next_rcx {r : BitVec 64} {c : Nat} (h : r.toNat = c) :
    (BitVec.setWidth 64 ((BitVec.setWidth 32 r + 1#32) &&& 2097151#32)).toNat = (c + 1) % SLOTS := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_setWidth, h]
  have hm : (2097151#32).toNat = 2 ^ 21 - 1 := by decide
  rw [hm, Nat.and_two_pow_sub_one_eq_mod]; unfold SLOTS; simp; omega

omit [XHost] in
theorem fuel_dec {a : Nat} (h1 : 1 ≤ a) (h2 : a < 2 ^ 64) :
    BitVec.ofNat 64 a - 1#64 = BitVec.ofNat 64 (a - 1) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem ogen_inc (g : Nat) : BitVec.ofNat 32 g + 1#32 = BitVec.ofNat 32 (g + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- The test of the pairs' number, passed. -/
theorem num_below {p : Nat} (h : (BitVec.ofNat 32 p).ult 2147483648#32 = true) : p % 2 ^ 32 < 2 ^ 31 := by
  rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat] at h
  exact Nat.lt_of_lt_of_eq h (by decide)

omit [XHost] in
theorem idx_off (b y z : BitVec 64) : b + y + z - b = y + z := by
  rw [BitVec.add_assoc, BitVec.add_comm b, BitVec.add_sub_cancel]

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : PushArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (ovlPushC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hR, hc, hnode, hdi, hf⟩, ⟨hacc, hea⟩, hrS⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  obtain ⟨hwE, hwO, hwM, hwR⟩ := (hea : EnvAcc x.e)
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [ovlPushC_pre]
  simp only [StoreCells2, HotCells, EnvCells, FuelCell]
  rw [← h14, ← h15]
  have hrb := hR.rb_geom
  have hrt := hR.rt_le
  have ho6 : x.o + 6 ≤ x.e.rt := hc.1
  have hdiN : s.regs.rdi.toBitVec.toNat = x.e.rb.toNat + 8 * x.o := by
    rw [hdi, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hidx : (s.regs.rdi.toBitVec + 8#64 - x.e.rb).toNat / 8 = x.o + 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_add, hdiN]; simp only [BitVec.toNat_ofNat]; omega
  obtain ⟨nm, hnmE⟩ : ∃ n : Nat, x.c.cv.name = n := ⟨_, rfl⟩
  have hZ : (x.e.rws.getD (x.o + 1) 0#64).toNat % 2 ^ 32 = nm := by
    have := hc.2.1; unfold fld at this; rw [← hnmE]; simpa using this
  have hnmv : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.e.rws.getD (x.o + 1) 0#64))).toNat = nm := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)), hZ]
  obtain ⟨vn, hvn⟩ := hnode
  have hnw2 : nm + 5 < x.img.us.length := hnmE ▸ name_word_lt hok hvn
  xstep 12
  ·
    xend; exact push_exh h14 h15 hdf hkept hm
  ·
    xend; exact push_exh h14 h15 hdf hkept hm
  ·
    xend; exact push_exh h14 h15 hdf hkept hm
  · rw [hidx]
    have hg1 : (BitVec.setWidth 32 (x.e.rws.getD ((s.regs.rdi.toBitVec + 8#64 - x.e.rb).toNat / 8) 0#64) ==
        0#32) = false := by assumption
    have hg4 : BitVec.ult (s.regs.rdi.toBitVec - x.e.rb) 201326592#64 = true := by assumption
    have hsub : (s.regs.rdi.toBitVec - x.e.rb).toNat = 8 * x.o := by
      have := x.e.rb.isLt
      rw [BitVec.toNat_sub, hdiN]; omega
    have ho : x.o < 25165824 := by
      simp only [BitVec.ult, hsub, decide_eq_true_eq] at hg4
      have : (201326592#64).toNat = 201326592 := by decide
      omega
    have hr11 : ((s.regs.rdi.toBitVec - x.e.rb) >>> 3).toNat = x.o := by
      rw [BitVec.toNat_ushiftRight, hsub, Nat.shiftRight_eq_div_pow]; omega
    rw [hidx] at hg1
    have hn0 : nm ≠ 0 := by
      intro h0
      have h0' : BitVec.setWidth 32 (x.e.rws.getD (x.o + 1) 0#64) = 0#32 := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hZ, h0]; rfl
      rw [h0'] at hg1; exact absurd hg1 (by decide)
    have hnm32 : nm < 2 ^ 32 := by omega
    have haw : RdOK (s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (x.e.rws.getD (x.o + 1) 0#64)) * 4#64 +
        16#64) 4 := RdOK.within hwB (by
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hnmv]; omega)
    refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp (MemRd.of_words32_ix (a := s.regs.r15.toBitVec)
      (idx := BitVec.setWidth 64 (BitVec.setWidth 32 (x.e.rws.getD (x.o + 1) 0#64))) (vs := x.img.us) (c := 16)
      rfl (IxForm.intro _ _ 4 16) rfl (by decide) (by xent) (by rw [hnmv]; omega)) haw)) WrM.reg32 ?_
    xnorm
    xrun hk
    ·
      xend; exact push_exh h14 h15 hdf hkept hm
    ·
      xend; exact push_exh h14 h15 hdf hkept hm
    ·
      xend; exact push_exh h14 h15 hdf hkept hm
    ·
      have hg2 : x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32
          (x.e.rws.getD (x.o + 1) 0#64))).toNat + 4) 0#32 = 0#32 := by
        assumption
      have hg3 : (BitVec.ofNat 64 x.e.n).ult 1048576#64 = true := by assumption
      rw [hnmv] at hg2
      have hnw : nw x.img.us nm = 0 := by
        have e : nw x.img.us nm = (x.img.us.getD (nm + 4) 0#32).toNat := by
          show (u64At x.img.us (nm + 4)).toNat / 2 ^ 0 % 2 ^ 32 = _
          rw [Nat.pow_zero, Nat.div_one, ConLecheX86.Prove.Store.u64At_low]; rfl
        rw [e, hg2]; rfl
      have hnle := hR.n_le
      have hN : x.e.n < COVL := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hg3
        unfold COVL at hnle ⊢
        have : (1048576#64).toNat = 1048576 := by decide
        omega
      have hgen : x.g % 2 ^ 32 < 2 ^ 28 := by
        have hg6 : (BitVec.ofNat 32 x.g).ult 268435456#32 = true := by assumption
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hg6
        have h1 : (268435456#32).toNat = 268435456 := by decide
        have h2 : (2 : Nat) ^ 28 = 268435456 := by decide
        omega
      xcut (.probe 0)
      · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, rfl, hnmv.trans hnmE.symm, ?_, ?_, hr11,
          Nat.zero_le _, ho, hnmE ▸ hn0, hnmE ▸ hnw, hN, hgen,
          fun i hi => absurd hi (Nat.not_lt_zero i)⟩,
          ⟨hwS, hwB, hwA, hwL, hwP⟩, ⟨hwE, hwO, hwM, hwR⟩, hrS⟩
        · rw [hnmE]; exact home_rcx _ hZ
        · show (BitVec.ofNat 64 x.e.n).toNat = x.e.n
          rw [BitVec.toNat_ofNat]; unfold COVL at hN; omega
      · simp only [StoreCells2, HotCells, EnvCells, FuelCell, Nat.sub_zero]
        xsep hm
      · show x.f - 0 < 2 ^ 64
        omega

set_option maxHeartbeats 4000000 in
theorem r_probe {k : Nat} (hk : XInfixAt code k) (x : PushArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) (hR : EnvRep x.st x.V x.img x.e) (hc : CRecOK x.e.rws x.e.rt x.o x.c)
    (hnode : ∃ v, x.st.node? x.c.cv.name = some (.n v)) (hf : x.f < 2 ^ 64) :
    (cuts x R ra t).Region (ovlPushC.Outcome 0 x R ra t) (.probe d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hsi, hdi, hcx, hr9, hr11, hdf', ho, hn0, hnw, hN, hgen, hprev⟩,
    ⟨hwS, hwB, hwA, hwL, hwP⟩, ⟨hwE, hwO, hwM, hwR⟩, hrS⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨nm, hnmE⟩ : ∃ n : Nat, x.c.cv.name = n := ⟨_, rfl⟩
  rw [hnmE] at hdi hcx hprev hn0 hnw
  have hmlen : x.e.mws.length = SLOTS := hR.mws_len
  have holen : x.e.ows.length = 2 * COVL := hR.ows_len
  have hwM' : WrOK s.regs.rsi.toBitVec (8 * x.e.mws.length) := by rw [hsi]; exact hwM
  have hcl : chain nm d < SLOTS := chain_lt nm d
  simp only [StoreCells2, HotCells, EnvCells, FuelCell]
  rw [← hsi]
  have hnm32 : nm < 2 ^ 32 := by rw [← hnmE, ← hc.2.1]; unfold fld; omega
  have hix : (s.regs.rcx.toBitVec * 8#64).toNat / 8 = chain nm d := idx8 hcx (by unfold SLOTS at hcl; omega)
  have hsh : (s.regs.r9.toBitVec <<< 4).toNat = 16 * x.e.n := by
    rw [BitVec.toNat_shiftLeft, hr9, Nat.shiftLeft_eq]; unfold COVL at hN; omega
  have h2n : (s.regs.r9.toBitVec <<< 4).toNat / 8 = 2 * x.e.n := by rw [hsh]; omega
  have h2n1 : (x.e.ob + s.regs.r9.toBitVec <<< 4 + 8#64 - x.e.ob).toNat / 8 = 2 * x.e.n + 1 := by
    rw [idx_off, BitVec.toNat_add, hsh]; unfold COVL at hN; simp only [BitVec.toNat_ofNat]; omega
  have h2n1' : (s.regs.r9.toBitVec <<< 4 + 8#64).toNat / 8 = 2 * x.e.n + 1 := by
    rw [BitVec.toNat_add, hsh]; unfold COVL at hN; simp only [BitVec.toNat_ofNat]; omega
  have hcl32 : chain nm d < 2 ^ 32 := by unfold SLOTS at hcl; omega
  have ho32 : x.o < 2 ^ 32 := by omega
  have hr9s : s.regs.r9.toBitVec + 1#64 = BitVec.ofNat 64 (x.e.n + 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hr9, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    try (unfold COVL at hN; omega)
  xrun hk
  ·
    xend; rw [← SepProp.sepConj_assoc] at hm; exact push_exh h14 h15 hdf hkept hm
  ·
    have hz : (x.e.mws.getD (BitVec.toNat (s.regs.rcx.toBitVec * 8#64) / 8) 0#64 == 0#64) = false := by
      assumption
    have hne : (BitVec.setWidth 32 (x.e.mws.getD (BitVec.toNat (s.regs.rcx.toBitVec * 8#64) / 8) 0#64) ==
        BitVec.setWidth 32 s.regs.rdi.toBitVec) = false := by assumption
    have hfu : (BitVec.ofNat 64 (x.f - d)).ult 1#64 = false := by assumption
    rw [hix] at hz hne
    have hdf1 : d < x.f := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hfu
      have : (1#64).toNat = 1 := by decide
      omega
    have hz' : x.e.mws.getD (chain nm d) 0#64 ≠ 0#64 := by
      intro h0; rw [h0] at hz; exact absurd hz (by decide)
    have hne' : fld (x.e.mws.getD (chain nm d) 0#64) 0 32 ≠ nm := by
      intro he
      have : BitVec.setWidth 32 (x.e.mws.getD (chain nm d) 0#64) = BitVec.setWidth 32 s.regs.rdi.toBitVec := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdi]
        unfold fld at he; rw [Nat.pow_zero, Nat.div_one] at he; omega
      rw [this] at hne; simp at hne
    xcut (.probe (d + 1))
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hsi, hdi.trans hnmE.symm, ?_, hr9, hr11,
        hdf1, ho, hnmE ▸ hn0, hnmE ▸ hnw, hN, hgen, ?_⟩, ⟨hwS, hwB, hwA, hwL, hwP⟩, ⟨hwE, hwO, hwM, hwR⟩, hrS⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec + 1#32 &&& 2097151#32)).toNat =
          chain x.c.cv.name (d + 1)
        rw [next_rcx hcx, chain_succ, hnmE]
      · intro i hi
        rw [hnmE]
        rcases Nat.lt_or_ge i d with h | h
        · exact hprev i h
        · have : i = d := by omega
          subst this; exact ⟨hz', hne'⟩
    · rw [hsi, fuel_dec (by omega) (by omega), Nat.sub_sub] at hm
      simp only [StoreCells2, HotCells, EnvCells, FuelCell]
      xsep hm
    · show x.f - (d + 1) < x.f - d
      omega
  ·
    xrun hk
    xend; simp only [← SepProp.sepConj_assoc] at hm
    exact Or.inr ⟨⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩, SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm⟩
  ·
    have hz : x.e.mws.getD (BitVec.toNat (s.regs.rcx.toBitVec * 8#64) / 8) 0#64 = 0#64 := by assumption
    rw [hix] at hz
    xrun hk
    have hnum := num_below (by assumption : (BitVec.ofNat 32 x.p).ult 2147483648#32 = true)
    xend
    rw [hix, h2n, h2n1', key_regs hcx hr11 hcl32 ho32, key_regs hdi hr11 hnm32 ho32, hr9s, ogen_inc x.g, ogen_inc x.p,
      hsi, hsp, h14, h15] at hm
    refine push_ret (pushImg x.e (chain nm d) x.o nm) (x.f - d)
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ⟨?_, pushImg_geom _ _ _ _, Nat.sub_le _ _, rfl, rfl, rfl, rfl, rfl, hgen, hnum⟩ ?_
    · have hpe := probeEnd_of_exit (m := x.e.mws) hprev (Or.inl hz)
      subst hnmE
      exact ConLecheX86.F2.Prove.Env.EnvRep.push hR hc ho32 hcl hpe hn0 hnw hnode hN
    · show m ⊨ _
      simp only [StoreCells2, HotCells, EnvCells, FuelCell, pushImg, ConLecheX86.F2.Prove.Kept.PairHome.bound_w]
      xsep hm
  ·
    xrun hk
    xend; simp only [← SepProp.sepConj_assoc] at hm
    exact Or.inr ⟨⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩, SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm⟩
  ·
    have heq : BitVec.setWidth 32 (x.e.mws.getD (BitVec.toNat (s.regs.rcx.toBitVec * 8#64) / 8) 0#64) =
        BitVec.setWidth 32 s.regs.rdi.toBitVec := by assumption
    rw [hix] at heq
    have heq' : fld (x.e.mws.getD (chain nm d) 0#64) 0 32 = nm := by
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdi] at this
      unfold fld; rw [Nat.pow_zero, Nat.div_one]; omega
    xrun hk
    have hnum := num_below (by assumption : (BitVec.ofNat 32 x.p).ult 2147483648#32 = true)
    xend
    rw [hix, h2n, h2n1', key_regs hcx hr11 hcl32 ho32, key_regs hdi hr11 hnm32 ho32, hr9s, ogen_inc x.g, ogen_inc x.p,
      hsi, hsp, h14, h15] at hm
    refine push_ret (pushImg x.e (chain nm d) x.o nm) (x.f - d)
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ⟨?_, pushImg_geom _ _ _ _, Nat.sub_le _ _, rfl, rfl, rfl, rfl, rfl, hgen, hnum⟩ ?_
    · have hpe := probeEnd_of_exit (m := x.e.mws) hprev (Or.inr heq')
      subst hnmE
      exact ConLecheX86.F2.Prove.Env.EnvRep.push hR hc ho32 hcl hpe hn0 hnw hnode hN
    · show m ⊨ _
      simp only [StoreCells2, HotCells, EnvCells, FuelCell, pushImg, ConLecheX86.F2.Prove.Kept.PairHome.bound_w]
      xsep hm

/-- **`ovl_push` meets its contract** on every host that holds its code, at every placement `k`: the composition
of the two regions. -/
theorem ovlPush_meets_code {k : Nat} (hk : XInfixAt code k) :
    ovlPushC.Meets 0 (Kraken.Labels.label! "ovl_push") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  obtain ⟨hok, hR, hc, hnode, hdi, hf⟩ := hargs
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .probe d => r_probe hk x R ra t d hR hc hnode hf)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, ⟨hok, hR, hc, hnode, hdi, hf⟩, hacc,
      hstk.ret (by decide)⟩ hmem

end ConLecheX86.F2.Prove.Env.OvlPush
