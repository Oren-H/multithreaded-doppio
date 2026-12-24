import ConLecheX86.F2.Prove.F11.TpdEForm
import ConLecheX86.F2.Prove.F11.TpdExit
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DmatchTcmEC
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.TpdForm
import ConLecheX86.F2.Prove.F11.TpdModel
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.PartTpd
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.PartTpd

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.TargetParamsDefeq
open ConLecheX86.Prove.F11.TargetParamsDefeq (Args cells regs acc sig)
open ConLecheX86.Prove.F11.Code.IbTargetParamsDefeq (code)
open ConLecheX86.F2.Prove.F11.Dmatch.TcmEC (tpdEC)

variable (T : TierI) [XHost]

theorem r_nextE {k : Nat} (hk : XInfixAt code k) (nd : Nat) (a : IArgs T Args)
    (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cutsE T nd a R ra t).Region ((tpdEC T nd).Outcome 0 a R ra t) (.next g) := by
  xenter hk
  obtain ⟨hpre, henv⟩ := hpre
  obtain ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, hdf, hkept, hS, hB, hs0, hal, htm, hrep, hgeo, hka, hext, hφ, hext_pk⟩,
    hbp, hle, hdone⟩ := hpre
  have h13l := s.regs.r13.toBitVec.isLt
  xrun hk
  xcut (.loop g)
  refine And.intro ?_ (henv)
  · refine ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, ?_, hkept, hS, hB, hs0, hal, htm, hrep, hgeo, hka, hext, hφ, hext_pk⟩,
      ?_, hle, hdone⟩
    · first | rfl | exact hdf
    · show (s.regs.rbp.toBitVec + 1#64).toNat = g.i
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      lia
  · exact hm
  · lia

theorem r_exitFE {k : Nat} (hk : XInfixAt code k) (nd : Nat) (a : IArgs T Args)
    (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cutsE T nd a R ra t).Region ((tpdEC T nd).Outcome 0 a R ra t) (.exitF g) := by
  xenter hk
  obtain ⟨hpre, henv⟩ := hpre
  obtain ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, hdf, hkept, hS, hB, hs0, hal, htm, hrep, hgeo, hka, hext, hφ, hext_pk⟩,
    hmodel⟩ := hpre
  xrun hk
  xcut (.ret g false)
  refine And.intro ?_ (henv)
  · refine ⟨⟨⟨htsp, hrbx, hr12, hr13, h14, h15, ?_, hkept, hS, hB, hs0, hal, htm, hrep, hgeo, hka, hext, hφ, hext_pk⟩,
      hmodel⟩, ?_⟩
    · first | rfl | exact hdf
    · simp
  · exact hm

theorem r_retE {k : Nat} (hk : XInfixAt code k) (nd : Nat) (a : IArgs T Args)
    (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (v : Bool) (hnd : 120 ≤ nd) :
    (cutsE T nd a R ra t).Region ((tpdEC T nd).Outcome 0 a R ra t) (.ret g v) := by
  xenter hk
  obtain ⟨hpre, henv⟩ := hpre
  obtain ⟨⟨⟨htsp, hrbx, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, htm, hrep,
    hgeo, hka, hext, hφ, hext_pk⟩, hmodel⟩, hrax⟩ := hpre
  have hroom : IbRoomOK a.rb a.rt a.rl := hargs.2.2.2.2.2.2.2
  have hfr : a.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by
    have h : a.lo.toNat + nd ≤ s0.regs.rsp.toBitVec.toNat := hargs.2.2.2.2.2.2.1
    rw [hs0] at h
    lia
  have hsp120 : s.regs.rsp.toBitVec.toNat + 120 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 120) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have htl := t.regs.rsp.toBitVec.isLt
  obtain ⟨-, -, -, harea⟩ := id hacc
  rw [hs0] at harea
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard (by lia)
  have hts : t.regs.rsp.toBitVec - 120#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  rw [hts] at hsr hsw
  simp only [CutMem]
  xrun hk
  xend
  refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T v g.σ g.x g.φ a.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
    ⟨hmodel, hrax, hrep, hgeo, hka, hext, hφ, hext_pk, Nat.le_refl _, hroom⟩ henv ?_
  · show s.regs.rsp.toBitVec + 128#64 = t.regs.rsp.toBitVec + 8#64
    rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · rw [htsp, frameUp15 (lo := a.lo) (b := s.regs.rsp.toBitVec) (by lia) (by lia)]
    simp only [TargetParamsDefeq.sig, pure_true, emp_sepConj]
    have hcell : argCells T a g.tm ⊢ TargetParamsDefeq.cells a.a := argCells_cells T a g.tm
    have hm2 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hcell)))))))))) hm
    simp only [frameCells, mapWords, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp] at hm2
    xnorm_at hm2
    xsep hm2

theorem r_exitEE {k : Nat} (hk : XInfixAt code k) (nd : Nat) (a : IArgs T Args)
    (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (hnd : 120 ≤ nd) :
    (cutsE T nd a R ra t).Region ((tpdEC T nd).Outcome 0 a R ra t) (.exitE g) := by
  xenter hk
  obtain ⟨hpre, henv⟩ := hpre
  obtain ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, htm, hrep,
    hgeo, hka, hext, hφ, hext_pk⟩, hdone⟩ := hpre
  have hfr : a.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by
    have h : a.lo.toNat + nd ≤ s0.regs.rsp.toBitVec.toNat := hargs.2.2.2.2.2.2.1
    rw [hs0] at h
    lia
  have hmodel : ConLecheX86.F2.Prove.F11.TargetParamsDefeq.model T a.a a.fe a.σ =
      .ok (decide (a.a.M.ds.length = a.a.eds.length), g.σ) := by
    refine hdone _ _ ?_
    rw [rest_min]
    rfl
  have hnds : a.a.M.ds.length = (lo32 g.tm 1).toNat := by rw [htm.npc, htm.nds]
  have heds : a.a.eds.length < 2 ^ 64 := by
    have h8 := hargs.2.2.1.2.2.2.2.1
    rw [← h8]
    exact s0.regs.r8.toBitVec.isLt
  have html : g.tm.length = 8 := htm.len
  have hsp120 : s.regs.rsp.toBitVec.toNat + 120 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 120) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have htl := t.regs.rsp.toBitVec.isLt
  obtain ⟨-, -, -, harea⟩ := id hacc
  rw [hs0] at harea
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard (by lia)
  have hts : t.regs.rsp.toBitVec - 120#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  rw [hts] at hsr hsw
  have hrd : RdOK a.a.mA 64 := by
    have hent : CutMem T a R ra t g s.regs.rsp.toBitVec ⊢ ⌜TmOK a.a.M g.tm ∧ RdOK a.a.mA 64⌝ ∗ ?F := by
      simp only [CutMem, argCells, TmajROw]
      xent
    exact (pure_of_sat (Satisfies.mono hent hmem)).2
  have hrdb : RdOK s.regs.rbx.toBitVec 64 := by rw [hrbx]; exact hrd
  simp only [CutMem, frameCells, argCells, TmajROw]
  rw [← hrbx]
  xrun hk
  xcut (.ret g (decide (a.a.M.ds.length = a.a.eds.length)))
  refine And.intro ?_ (henv)
  · refine ⟨⟨⟨htsp, hrbx, hr12, hr13, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, htm, hrep,
      hgeo, hka, hext, hφ, hext_pk⟩, hmodel⟩, ?_⟩
    · first | rfl | exact hdf
    · have hl : (BitVec.setWidth 64 (BitVec.setWidth 32 (g.tm.getD 1 0#64 >>> 0))).toNat =
          a.a.M.ds.length := by
        rw [hnds]
        simp only [lo32, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_zero]
        have := (g.tm.getD 1 0#64).isLt
        lia
      have hr : (BitVec.ofNat 64 a.a.eds.length).toNat = a.a.eds.length := by
        simp only [BitVec.toNat_ofNat]; lia
      rw [beq_of_toNat hl hr]
      cases h : decide (a.a.M.ds.length = a.a.eds.length) <;> rfl
  · simp only [CutMem, frameCells, argCells, TmajROw]
    rw [← hrbx]
    xsep hm

end
end ConLecheX86.F2.Prove.F11.PartTpd
