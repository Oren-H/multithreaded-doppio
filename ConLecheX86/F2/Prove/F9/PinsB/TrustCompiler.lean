import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinCrecSpec
import ConLecheX86.Prove.F9.PinCvLink
import ConLecheX86.F2.Prove.F9.PinsB.Forms
import ConLecheX86.F2.Prove.F9.PinsB.OfReduceAx
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.PinsB.TrustCompiler

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F9.Pin
open_if_ns ConLecheX86.Prove.F9.PinCrec
open_if_ns ConLecheX86.F2.Prove.F9.PinCrec
open ConLecheX86.Prove.F9.Decl (giveUpAt_of any_frame any_absorb wpS_open1 exit_tail)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F9.PinsB.TrustCompiler
open_if_ns ConLecheX86.Prove.F9.PinsB.TrustCompiler
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsB ConLecheX86.Prove.F9.PinsB.TrustCompiler

open ConLecheX86.Prove.F9.PinsB.CrecV
open ConLecheX86.F2.Prove.F9.PinsB.CrecV (sigV pinCrecVC meets_pinCrecC)

/-! ## The three pin records (kernel evaluation of M6's ghost run of the pinned table) -/

/-! ## The code -/

variable [XHost]

def cuts (x : CArgs CvA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts ConLecheX86.Prove.F9.PinsB.TrustCompiler.Cut where
  lab | .entry => "trust_compiler_ok"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ trustCompilerC.args x s ∧ trustCompilerC.acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (trustCompilerC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

/-- The contract's `pre`, unfolded. -/
theorem tc_pre (x : CArgs CvA) (t : MachineData) :
    trustCompilerC.pre x t = (StoreCells2 x.x.B x.x.S x.x.img ∗ EnvCells x.x.S x.x.e ∗ FuelCell x.x.S x.x.f ∗
      LimitCell x.x.S x.x.lim ∗ X86WP.Heap.pointsToWords32 (x.x.S + 8192#64) x.x.hs) ∗ (x.a.L.lb ↦₆₄* x.a.L.lw) ∗
      memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat) := rfl

/-- **A return** of `trust_compiler_ok` with the answer `false` (`rax = 0`): the cells (fuel `f' ≤ f`), the frame
given back. -/
theorem tc_ret {x : CArgs CvA} {R : SepProp} {ra : Int64} {t st : MachineData} {f' : Nat}
    (hf : f' ≤ x.x.f) (hlo : x.x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec = if trustCompilerOkH x.x.st x.x.V x.a.cv then 1#64 else 0#64)
    {v1 v2 v3 : BitVec 64}
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((((t.regs.rsp.toBitVec - 24#64) ↦₆₄ v1) ∗
      ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ v2) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ v3) ∗
      memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
      memRegion x.x.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.x.lo.toNat)) ∗
        (PCells x.x f' ∗ (x.a.L.lb ↦₆₄* x.a.L.lw)) ∗ R)) :
    trustCompilerC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨_, rfl, hres⟩⟩
  apply sysv_ret_mem (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 0 = t.regs.rsp.toBitVec by simp, memRegion_zero, emp_sepConj]
  simp only [trustCompilerC, pC, cvSig, MachineData.noMem]
  have hm2 : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      ((PCells x.x f' ∗ (x.a.L.lb ↦₆₄* x.a.L.lw) ∗
        memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat)) ∗ R) := by
    have h3 := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (ConLecheX86.Prove.F9.PinsB.TrustCompiler.frame_close _ _ hlo v1 v2 v3))) hm
    simp only [PCells] at h3 ⊢
    xsep h3
  refine Satisfies.mono ?_ hm2
  refine sepConj_mono_right (sepConj_mono_left ?_)
  refine entails_trans ?_ (sepExists_intro f')
  exact pure_intro hf

omit [XHost] in
/-- **The memory at the tail jump to `pin_cv_ok`** (three pushes popped): the frame given back to the stack area;
`pin_cv_ok`'s cells (the H area, the list) apart from the rest of the checks' cells. -/
theorem tail_mem {m : DataMem} {x : CArgs CvA} {r : BitVec 64} {ra : Int64} {f' : Nat} {R : SepProp}
    {v1 v2 v3 : BitVec 64} (hlo : x.x.lo.toNat + 32 ≤ r.toNat)
    (hm : m ⊨ (r ↦₆₄ ra.toBitVec) ∗ ((((r - 24#64) ↦₆₄ v1) ∗ ((r - 16#64) ↦₆₄ v2) ∗ ((r - 8#64) ↦₆₄ v3) ∗
      memRegion (r - 32#64) 8 ∗ memRegion x.x.lo ((r - 32#64).toNat - x.x.lo.toNat)) ∗
        (PCells x.x f' ∗ (x.a.L.lb ↦₆₄* x.a.L.lw)) ∗ R)) :
    m ⊨ (r ↦₆₄ ra.toBitVec) ∗ memRegion (r - BitVec.ofNat 64 0) 0 ∗
      ((X86WP.Heap.pointsToWords32 (x.x.S + 8192#64) x.x.hs ∗ (x.a.L.lb ↦₆₄* x.a.L.lw)) ∗
        ((StoreCells2 x.x.B x.x.S x.x.img ∗ EnvCells x.x.S x.x.e ∗ FuelCell x.x.S f' ∗ LimitCell x.x.S x.x.lim) ∗
          memRegion x.x.lo (r.toNat - x.x.lo.toNat) ∗ R)) := by
  have h3 := Satisfies.mono (sepConj_mono_right (sepConj_mono_left (ConLecheX86.Prove.F9.PinsB.TrustCompiler.frame_close _ _ hlo v1 v2 v3))) hm
  rw [memRegion_zero]
  simp only [PCells, HCells] at h3
  xsep h3

set_option maxRecDepth 2000 in
set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F9.PinsB.TrustCompiler.code k) (hC : pinCrecVC.Meets 0 (Kraken.Labels.label! "pin_crec_ok"))
    (hV : PinCv.pinCvC.Meets 0 (Kraken.Labels.label! "pin_cv_ok"))
    (x : CArgs CvA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (trustCompilerC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hok⟩, hrep, hneed⟩,
    ⟨⟨hsacc, heacc, hhacc⟩, hlacc, hsa⟩⟩ := hpre
  simp only [cvSig] at hneed hdi hsi hdx hok
  have hhacc0 := hhacc
  have hsa0 := hsa
  rw [tc_pre]
  have hlen : x.x.hs.length = 4096 := hrep.pins.1
  rw [← hsp]
  rw [stack_split x.x.lo s.regs.rsp.toBitVec 32 (by lia), region32]
  have hst : StackAt 32 s.regs.rsp.toBitVec := hsa.guard (by lia)
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  obtain ⟨hrd32, hwr32⟩ := hst
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwr32.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := hwr32.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw24 : WrOK (s.regs.rsp.toBitVec - 24#64) 8 := hwr32.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw32 : WrOK (s.regs.rsp.toBitVec - 32#64) 8 := hwr32.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  rw [hlen] at hhacc
  rw [← h14] at hhacc
  have hrT : RdOK (s.regs.r14.toBitVec + 8408#64) 4 := by
    have := hhacc.sub 216 4 (by lia)
    rwa [show s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 216 = s.regs.r14.toBitVec + 8408#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hrI : RdOK (s.regs.r14.toBitVec + 8412#64) 4 := by
    have := hhacc.sub 220 4 (by lia)
    rwa [show s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 220 = s.regs.r14.toBitVec + 8412#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hrep0 := hrep
  obtain ⟨himg, henv, hokv, hpins, hfuel, -⟩ := hrep0
  have hdT := pins_wk hpins .trueName
  have hdI := pins_wk hpins .trueIntroName
  simp only [WkN.idx, WkN.name] at hdT hdI
  rw [← h14, ← h15]
  xrun hk
  xcallHe hC with (⟨x.x, ⟨(x.x.hs.getD 54 0#32).toNat, trueName, 1280, trueCvA, .ind, 0, 0⟩⟩ : CArgs CrecVA)
    (frame := F1)
  case hd => decide
  case hmem =>
    simp only [pinCrecVC, pC, sigV, PCells, HCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), memRegion_zero, ← h14, ← h15]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    refine ⟨h14, h15, ⟨?_, hdT, ?_, ⟨pins_true.1, rfl⟩, rfl, rfl, (by show 0 < 2 ^ 32; decide),
      (by show 0 < 2 ^ 32; decide)⟩, hrep, ?_⟩
    · show (BitVec.setWidth 64 (x.x.hs.getD 54 0#32)).toNat = _
      rw [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by have := (x.x.hs.getD 54 0#32).isLt; lia)
    · show s.regs.r14.toBitVec + 13312#64 = _
      rw [h14]; try rfl
    · show x.x.lo.toNat + 32 ≤ (s.regs.rsp.toBitVec - 24#64 - 8).toNat
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hacc =>
    simp only [pinCrecVC, pC, sigV, callEntry, MachineData.noMem, Reg64s.set64, Reg64s.get64]
    refine ⟨⟨hsacc, heacc, hhacc0⟩, trivial, ?_⟩
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact hsa0.below (by lia)
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8)
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    refine ⟨?_, ?_⟩ <;> simp only [BitVec.sub_zero, Nat.zero_add]
    · exact RdOK.of_wr hw32
    · exact hw32
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
    intro s1 hres1
    simp only [pinCrecVC, pC]
    refine wpS_open1 (fun f1 hf1 => ?_)
    obtain ⟨b1, hb1, hr1⟩ := hres1
    have hb1' : b1 = indPinH x.x.st (ConLecheX86.Model.findN x.x.st x.x.V trueName) trueCvA := (Option.some.inj hb1).symm
    have hr1' : s1.regs.rax.toBitVec = if b1 then 1#64 else 0#64 := hr1
    xrun hk
    rotate_left
    ·
      xend
      rw [hsp] at hm
      rename_i heq _
      have hf : b1 = false := by
        cases b1
        · rfl
        · rw [hr1'] at heq; simp at heq
      refine tc_ret (f' := f1) (v1 := s.regs.r12.toBitVec) (v2 := s.regs.rbp.toBitVec)
        (v3 := s.regs.rbx.toBitVec) hf1 (by rw [← hsp]; lia)
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept ?_ ?_
      · show (0#64 : BitVec 64) = _
        simp only [trustCompilerOkH, ← hb1', hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      · simp only [PCells, HCells, sigV] at hm ⊢
        xsep hm
    rename_i hne1
    have hb1t : b1 = true := by
      cases b1
      · rw [hr1'] at hne1; simp at hne1
      · rfl
    simp only [PCells, HCells, sigV]
    rw [← h14, ← h15]
    xrun hk
    xcallHe hC with (⟨{ x.x with f := f1 },
        ⟨(x.x.hs.getD 55 0#32).toNat, trueIntroName, 1312, trueIntroCvA, .ctor, 0, 0⟩⟩ : CArgs CrecVA) (frame := F2)
    case hd => decide
    case hmem =>
      simp only [pinCrecVC, pC, sigV, PCells, HCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), memRegion_zero, ← h14, ← h15]
      xnormt
      xent
    case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => rfl
    case hargs =>
      refine ⟨h14, h15, ⟨?_, hdI, ?_, ⟨pins_true.2.1, rfl⟩, rfl, rfl, (by show 0 < 2 ^ 32; decide),
        (by show 0 < 2 ^ 32; decide)⟩, ⟨himg, henv, hokv, hpins, (by show f1 < 2 ^ 64; lia), hrep.slack⟩, ?_⟩
      · show (BitVec.setWidth 64 (x.x.hs.getD 55 0#32)).toNat = _
        rw [BitVec.toNat_setWidth]
        exact Nat.mod_eq_of_lt (by have := (x.x.hs.getD 55 0#32).isLt; lia)
      · show s.regs.r14.toBitVec + 13440#64 = _
        rw [h14]; try rfl
      · show x.x.lo.toNat + 32 ≤ (s.regs.rsp.toBitVec - 24#64 - 8).toNat
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hacc =>
      refine ⟨⟨hsacc, heacc, hhacc0⟩, trivial, ?_⟩
      show StackArea x.x.lo (s.regs.rsp.toBitVec - 24#64 - 8)
      rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact hsa0.below (by lia)
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8)
      rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      refine ⟨?_, ?_⟩ <;> simp only [BitVec.sub_zero, Nat.zero_add]
      · exact RdOK.of_wr hw32
      · exact hw32
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
    case hret =>
      intro s2 hres2
      simp only [pinCrecVC, pC]
      refine wpS_open1 (fun f2 hf2 => ?_)
      obtain ⟨b2, hb2, hr2⟩ := hres2
      have hb2' : b2 = ctorPinH x.x.st 0 0 (ConLecheX86.Model.findN x.x.st x.x.V trueIntroName) trueIntroCvA :=
        (Option.some.inj hb2).symm
      have hr2' : s2.regs.rax.toBitVec = if b2 then 1#64 else 0#64 := hr2
      xrun hk
      rotate_left
      ·
        xend
        rw [hsp] at hm
        rename_i heq _
        have hf : b2 = false := by
          cases b2
          · rfl
          · rw [hr2'] at heq; simp at heq
        refine tc_ret (f' := f2) (v1 := s.regs.r12.toBitVec) (v2 := s.regs.rbp.toBitVec)
          (v3 := s.regs.rbx.toBitVec) (by lia) (by rw [← hsp]; lia)
          (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept ?_ ?_
        · show (0#64 : BitVec 64) = _
          simp only [trustCompilerOkH, ← hb1', ← hb2', hb1t, hf, Bool.true_and, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte]
        · simp only [PCells, HCells, sigV] at hm ⊢
          xsep hm
      rename_i hne2
      have hb2t : b2 = true := by
        cases b2
        · rw [hr2'] at hne2; simp at hne2
        · rfl
      have hrec : PinRecAt x.x.st x.x.hs 1344 trustCompilerA := PinsOK.cvAt hpins pins_true.2.2
      have hkp : (x.x.hs.getD (1344 + 3) 0#32).toNat = 0 := hrec.2.2.1
      obtain ⟨⟨hL, hLb, hLw⟩, hn32, ht32, v, hv⟩ := hok
      obtain ⟨hc0, hl0, hlen0⟩ := PinCv.listAt_halves hL (Nat.le_refl _)
      refine exit_tail hV (x := (⟨x.x.S + 8192#64, x.x.hs, 1344, x.a.L.lb, x.a.L.lw, x.a.L.o⟩ : PinCv.Args))
        (R := (StoreCells2 x.x.B x.x.S x.x.img ∗ EnvCells x.x.S x.x.e ∗ FuelCell x.x.S f2 ∗
          LimitCell x.x.S x.x.lim) ∗ memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat) ∗ R) (ra := ra)
        (by decide) ?_ hal rfl ?_ ?_ ?_ ?_
      · intro m' hm'
        show m' ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
          ((X86WP.Heap.pointsToWords32 (x.x.S + 8192#64) x.x.hs ∗ (x.a.L.lb ↦₆₄* x.a.L.lw)) ∗ _)
        rw [← hsp]
        refine tail_mem (f' := f2) (v1 := s.regs.r12.toBitVec) (v2 := s.regs.rbp.toBitVec)
          (v3 := s.regs.rbx.toBitVec) (by lia) ?_
        simp only [PCells, HCells, sigV] at hm' ⊢
        xsep hm'
      · refine ⟨?_, ?_, ?_, ?_⟩
        · show s.regs.r14.toBitVec + 13568#64 = x.x.S + 8192#64 + BitVec.ofNat 64 (4 * 1344)
          rw [h14]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · exact hsi
        · show 1344 + 4 + (x.x.hs.getD (1344 + 3) 0#32).toNat ≤ x.x.hs.length
          rw [hkp, hlen]; decide
        · rw [halves_length] at hlen0
          show 2 * x.a.L.o + 1 + ((halves x.a.L.lw).getD (2 * x.a.L.o) 0#32).toNat ≤ 2 * x.a.L.lw.length
          lia
      · exact ⟨hhacc0, hlacc⟩
      · exact hsa0.guard (slack := 0) (by lia)
      · intro m' st hm' ho
        have hk4 : 1344 + 4 + (x.x.hs.getD (1344 + 3) 0#32).toNat ≤ x.x.hs.length := by
          rw [hkp, hlen]; decide
        have hdi' : s.regs.rdi.toBitVec = BitVec.ofNat 64 x.a.cv.name := by
          apply BitVec.eq_of_toNat_eq; rw [hdi, BitVec.toNat_ofNat]; lia
        have hdx' : s.regs.rdx.toBitVec = BitVec.ofNat 64 x.a.cv.type := by
          apply BitVec.eq_of_toNat_eq; rw [hdx, BitVec.toNat_ofNat]; lia
        have hlen' : 2 * x.a.L.o + 1 + ((halves x.a.L.lw).getD (2 * x.a.L.o) 0#32).toNat ≤
            (halves x.a.L.lw).length := by rw [hc0]; exact hlen0
        have hans : trustCompilerOkH x.x.st x.x.V x.a.cv = ConLecheX86.Model.matchesPinH x.x.st x.a.cv trustCompilerA := by
          simp only [trustCompilerOkH, ← hb1', ← hb2', hb1t, hb2t, Bool.true_and]
        refine Or.inl (ConLecheX86.F2.Prove.F9.PinsB.OfReduceAx.cv_tail_out (need := 64) (mdl := fun x a => some (trustCompilerOkH x.st x.V a.cv))
          ho rfl hsp hsaved hkept ?_ ?_)
        · exact ConLecheX86.F2.Prove.F9.PinsB.OfReduceAx.cv_post_ent (by lia) rfl rfl rfl rfl
        · rw [hans]
          exact PinCv.pinCv_model himg.wf hv hrec hk4 hdi' hn32 hdx' ht32 hc0 hl0 hlen'

/-- **`trust_compiler_ok` meets `trustCompilerC`** (`rax` = M4a's `trustCompilerOkH st V cv`) on every host that holds
its code at any placement `k`, relative to `pin_crec_ok`'s contract over pin records of any kind (`pinCrecVC`) and
`pin_cv_ok`'s (`pinCvC`). -/
theorem trust_compiler_ok_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F9.PinsB.TrustCompiler.code k)
    (hC : pinCrecVC.Meets 0 (Kraken.Labels.label! "pin_crec_ok"))
    (hV : PinCv.pinCvC.Meets 0 (Kraken.Labels.label! "pin_cv_ok")) :
    trustCompilerC.Meets 0 (Kraken.Labels.label! "trust_compiler_ok") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk hC hV x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F9.PinsB.TrustCompiler
