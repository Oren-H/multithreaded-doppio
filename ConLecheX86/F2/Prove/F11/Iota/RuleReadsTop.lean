import ConLecheX86.F2.Prove.F11.Iota.RuleReadsLem
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.RuleReadsForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7 ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F11.Iota.RuleReads
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

variable [XHost] (T : TierI) (L : F2.Prove.F11.Leaf.EnvLink T.V)

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt RuleReads.code k) (nd ndc : Nat) (hnd : 160 + ndc ≤ nd)
    (x : IArgs T RR) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T L nd x R ra t).Region ((ruleReadsK T L nd).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hrr, hnm⟩, hrep, hφ, hlim, hneed, hroom⟩, ⟨rla, hslot⟩, hrt⟩ := id hargs
  obtain ⟨hka, hra, hxa, harea⟩ := id hacc
  have hneed' : x.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h72 : x.lo.toNat + 72 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨cws, clim, o, hA, hr, hok, ⟨cvF2, mI, rP, kk, rulesF2, hci⟩, hrl, hrla⟩ := id hslot
  have hER := L.rep hrep.2.2.1
  obtain ⟨hlimw, hgeo⟩ := area_facts hER hA
  have hwc := area_acc (L.acc _ _ _ hka.2.2.1) hA
  have ho6 : o + 6 ≤ clim := hok.1
  obtain ⟨G, hG⟩ := kcells_words T L (S := x.S) (B := x.B) (x := x.x) hA (o + 3) 2 (by lia)
  rw [take_drop_two _ _ (by lia), show o + 3 + 1 = o + 4 from rfl] at hG
  obtain ⟨-, -, hmI, hrP, -, -⟩ : _ := by have := hok.2.2.2.2; rw [hci] at this; exact this
  have hmI' : (BitVec.setWidth 64 ((cws.getD (o + 3) 0#64).extractLsb' 0 32)).toNat = mI := by rw [zx_ex]; exact hmI
  have hrP' : (BitVec.setWidth 64 ((cws.getD (o + 3) 0#64).extractLsb' 32 32)).toNat = rP := by rw [zx_ex]; exact hrP
  have ha24 : x.a.rb + BitVec.ofNat 64 (8 * (o + 3)) = s.regs.rdi.toBitVec + 24#64 := by
    rw [hdi, hr, bv_off]
  have hcr : RdOK (s.regs.rdi.toBitVec + 24#64) 16 := by
    rw [← ha24]
    refine RdOK.within_wr hwc ?_
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
    lia
  rw [ha24, crec_halves] at hG
  have hc24 : RdOK (s.regs.rdi.toBitVec + 24#64) 4 := by
    have := rd4 hcr 0 (by lia); rwa [show s.regs.rdi.toBitVec + 24#64 + BitVec.ofNat 64 0 = s.regs.rdi.toBitVec + 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hc28 : RdOK (s.regs.rdi.toBitVec + 28#64) 4 := by
    have := rd4 hcr 4 (by lia); rwa [show s.regs.rdi.toBitVec + 24#64 + BitVec.ofNat 64 4 = s.regs.rdi.toBitVec + 28#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hc36 : RdOK (s.regs.rdi.toBitVec + 36#64) 4 := by
    have := rd4 hcr 12 (by lia); rwa [show s.regs.rdi.toBitVec + 24#64 + BitVec.ofNat 64 12 = s.regs.rdi.toBitVec + 36#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  rw [frame9 h72]
  simp only [IbRoom]
  rw [hG, ← h14]
  have hra' := hra
  rw [← h14] at hra'
  obtain ⟨hr936, hw944, hr952, hwroom⟩ := hra'
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) h72
  xrun hk
  ·
    have hz : (s.regs.rdx.toBitVec == 0#64) = false := by assumption
    have hge : (BitVec.setWidth 64 (BitVec.extractLsb' 0 32 (cws.getD (o + 3) 0#64))).ult
      (BitVec.setWidth 64 (BitVec.extractLsb' 32 32 (cws.getD (o + 3) 0#64))) = false := by assumption
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, hmI', hrP'] at hge
    have hRne : x.a.R ≠ 0 := by
      intro h0; rw [← hdx] at h0
      simp only [beq_eq_false_iff_ne, ne_eq] at hz; exact hz (BitVec.eq_of_toNat_eq (by simpa using h0))
    obtain ⟨r0, hr0, hIn, hus⟩ : ∃ r0, x.a.rr = some r0 ∧ IotaRecIn x.a.base x.a.ws x.a.R r0 ∧
        r0.us < 2 ^ 32 := by
      revert hrr; cases x.a.rr with
      | none => intro h; exact absurd h hRne
      | some r0 => intro h; exact ⟨r0, rfl, h.2.1, h.2.2⟩
    obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
    xcut (Cut.nidx rla r0)
    case pre =>
      refine ⟨by rw [← hsp], hdf, hkept, h14', h15', hdi, hsi, hdx, ?_, hdx, ?_, ?_, hcx, hsp ▸ hal,
        ⟨by rw [← h14']; exact h14, by rw [← h15']; exact h15, hnm, hRne, hIn, hus, hrep, hφ, hlim, hsp ▸ hneed', hroom⟩,
        ⟨hka, hra, hxa, by rw [← hsp]; exact harea⟩, hr0, hslot⟩
      · show _ = rla
        rw [hrla]; exact rla_eq hcx hsi
      · show _ = IR.rP x.a.ci
        rw [hci]; exact hrP'
      · show _ = IR.mI x.a.ci - IR.rP x.a.ci
        rw [hci]; show _ = mI - rP
        rw [BitVec.toNat_sub, hmI', hrP']; lia
    case mem =>
      rw [hbx, hbp, h12, h13] at hm
      simp only [FrameMem, IbRoom]
      rw [hG, ← h14, ← hsp]
      xsep hm
  ·
    have hz : (s.regs.rdx.toBitVec == 0#64) = false := by assumption
    have hlt : (BitVec.setWidth 64 (BitVec.extractLsb' 0 32 (cws.getD (o + 3) 0#64))).ult
      (BitVec.setWidth 64 (BitVec.extractLsb' 32 32 (cws.getD (o + 3) 0#64))) = true := by assumption
    simp only [BitVec.ult, decide_eq_true_eq, hmI', hrP'] at hlt
    have hRne : x.a.R ≠ 0 := by
      intro h0; rw [← hdx] at h0
      simp only [beq_eq_false_iff_ne, ne_eq] at hz; exact hz (BitVec.eq_of_toNat_eq (by simpa using h0))
    obtain ⟨r0, hr0, hIn, hus⟩ : ∃ r0, x.a.rr = some r0 ∧ IotaRecIn x.a.base x.a.ws x.a.R r0 ∧
        r0.us < 2 ^ 32 := by
      revert hrr; cases x.a.rr with
      | none => intro h; exact absurd h hRne
      | some r0 => intro h; exact ⟨r0, rfl, h.2.1, h.2.2⟩
    obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
    xcut (Cut.nidx rla r0)
    case pre =>
      refine ⟨by rw [← hsp], hdf, hkept, h14', h15', hdi, hsi, hdx, ?_, hdx, ?_, ?_, hcx, hsp ▸ hal,
        ⟨by rw [← h14']; exact h14, by rw [← h15']; exact h15, hnm, hRne, hIn, hus, hrep, hφ, hlim, hsp ▸ hneed', hroom⟩,
        ⟨hka, hra, hxa, by rw [← hsp]; exact harea⟩, hr0, hslot⟩
      · show _ = rla
        rw [hrla]; exact rla_eq hcx hsi
      · show _ = IR.rP x.a.ci
        rw [hci]; exact hrP'
      · show _ = IR.mI x.a.ci - IR.rP x.a.ci
        rw [hci]; show (0#64).toNat = mI - rP
        simp only [BitVec.toNat_zero]; lia
    case mem =>
      rw [hbx, hbp, h12, h13] at hm
      simp only [FrameMem, IbRoom]
      rw [hG, ← h14, ← hsp]
      xsep hm
  ·
    have hz : s.regs.rdx.toBitVec = 0#64 := by assumption
    have hR0 : x.a.R = 0 := by rw [← hdx, hz]; rfl
    have hrn : x.a.rr = none := by
      revert hrr; cases x.a.rr with
      | none => intro _; rfl
      | some r0 => intro h; exact absurd hR0 h.1
    obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
    xend
    refine F2.Prove.F11.ibKW.out_ret T false x.σ x.x x.φ x.rt ?_ (by first | rfl | exact hdf) ⟨hbx, hbp, h12, h13, h14', h15'⟩
      hkept ⟨⟨?_, rfl, hrep, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T (ConLecheX86.F2.Prove.F7.KGeom.refl _), hka, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _,
        hroom⟩, rfl⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]
    · show @ruleReadsF2 RState T.I _ _ x.a.rr _ _ _ _ _ = _
      rw [hrn]; rfl
    · rw [← hsp, frame9 h72]
      simp only [IbRoom, sigRR]
      rw [hG, ← h14]
      try simp only [pure_true, emp_sepConj]
      xsep hm

end ConLecheX86.F2.Prove.F11.Iota.RuleReads
