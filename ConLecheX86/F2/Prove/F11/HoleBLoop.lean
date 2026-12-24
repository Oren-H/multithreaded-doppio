import ConLecheX86.F2.Prove.F11.HoleBLib
import ConLecheX86.F2.Prove.F11.RfvPolicy

open Kraken.X64

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
namespace ConLecheX86.F2.Prove.F11.RfvB.HoleM

open ConLecheX86.Prove.F11 (lo32 hi32)
open ConLecheX86.Prove.F11.Rfv.HoleM (Mine Recs ld_lo lo32_toNat sw64 sum_m1)
open ConLecheX86.F2.Prove.F11.Replace
variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvBCode.code k) (V : Tables2) (dm dd : Nat) (x : RA V) (R : SepProp)
    (ra : Int64) (t : MachineData) (ctx : NestCtx) (prog : List NestHole) (N : Nat) (mw cw : List (BitVec 64))
    (nvs pvs : List (BitVec 32)) (he : EF V dm dd x t)
    (hr : Recs ctx N t.regs.rbx.toBitVec mw cw nvs pvs) (lv : Nat) :
    (cuts V dd x R ra t ctx prog mw cw nvs pvs).Region ((holeC V dm dd).Outcome dd x R ra t) (.loop lv) := by
  xenter hk
  obtain ⟨hsp, ⟨hbx, h14, h15, hdf, hkept, hge⟩, hbp, h13, hmn, hinv⟩ := hpre
  obtain ⟨hmlen, hm0, hm3, hmrd, hclen, hK, hNP, hplen, hlv, hcrd, hnv, hnrd, hpv, hprd⟩ := hr
  have h12lt : t.regs.r12.toBitVec.toNat < 2 ^ 32 := he.args.1.2.2.2.2.1
  rw [← hbx] at hmrd
  have hA : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0))).toNat = ctx.names.length := by
    rw [ld_lo, ← hK, lo32_toNat]
  have hB : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).toNat = ctx.nP := by
    rw [sw64, ← hNP]
  have hKl : ctx.names.length < 2 ^ 32 := by rw [← hK]; exact (lo32 cw 0).isLt
  have hNl : ctx.nP < 2 ^ 32 := by rw [← hNP]; exact (hi32 cw 0).isLt
  simp only [Mem0, Mine]
  rw [← hbx]
  xrun hk
  ·
    have hz : s.regs.r13.toBitVec = 0#64 := by assumption
    have hm0' : lv = 0 := by rw [← h13, hz]; rfl
    subst hm0'
    xcut .root
    · exact ⟨hsp, ⟨hbx, h14, h15, hdf, hkept, hge⟩, hbp, rfl, hinv⟩
    · simp only [Mem0, Mine]; rw [← hbx]; exact hm
  ·
    have hnz : (s.regs.r13.toBitVec == 0#64) = false := by assumption
    have hm1 : 1 ≤ lv := by
      rcases Nat.eq_zero_or_pos lv with h | h
      · exfalso; rw [h] at h13
        have : s.regs.r13.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [h13]; rfl)
        rw [this] at hnz; exact absurd hnz (by decide)
      · exact h
    have heq : s.regs.rbp.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0)) +
        BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)) + s.regs.r13.toBitVec - 1#64 := by
      assumption
    have hi : t.regs.rdi.toBitVec.toNat = ctx.hiAt (lv - 1) := by
      have e := congrArg BitVec.toNat heq
      rw [hbp, sum_m1 (by lia) (by lia) (by lia) (by lia), hA, hB, h13] at e
      rw [e, NestCtx.hiAt]
      lia
    xcut (.frame (lv - 1))
    · refine ⟨hsp, ⟨hbx, h14, h15, hdf, hkept, hge⟩, by lia, by lia, hi, ?_⟩
      rw [hinv, Nat.sub_add_cancel hm1]
    · simp only [Mem0, Mine]; rw [← hbx]; exact hm
    · show 2 ^ 65 < 2 ^ 66 + lv
      lia
  ·
    have hnz : (s.regs.r13.toBitVec == 0#64) = false := by assumption
    have hm1 : 1 ≤ lv := by
      rcases Nat.eq_zero_or_pos lv with h | h
      · exfalso; rw [h] at h13
        have : s.regs.r13.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [h13]; rfl)
        rw [this] at hnz; exact absurd hnz (by decide)
      · exact h
    have hne : (s.regs.rbp.toBitVec == BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0)) +
        BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)) + s.regs.r13.toBitVec - 1#64) = false := by
      assumption
    have hni : ¬ t.regs.rdi.toBitVec.toNat = ctx.hiAt (lv - 1) := by
      intro hi
      have e : s.regs.rbp.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0)) +
          BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)) + s.regs.r13.toBitVec - 1#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [hbp, sum_m1 (by lia) (by lia) (by lia) (by lia), hA, hB, h13, hi, NestCtx.hiAt]
        lia
      rw [e] at hne; simp at hne
    xcut (.loop (lv - 1))
    · refine ⟨hsp, ⟨hbx, h14, h15, hdf, hkept, hge⟩, hbp, ?_, by lia, ?_⟩
      · show (s.regs.r13.toBitVec - 1#64).toNat = lv - 1
        rw [BitVec.toNat_sub, h13]; simp only [BitVec.toNat_ofNat]; lia
      · rw [hinv]
        conv => lhs; rw [← Nat.sub_add_cancel hm1]
        exact ConLecheX86.F2.Prove.F11.Replace.RfvAux.holeS_succ_neg hni
    · simp only [Mem0, Mine]; rw [← hbx]; exact hm
    · show 2 ^ 66 + (lv - 1) < 2 ^ 66 + lv
      lia

end ConLecheX86.F2.Prove.F11.RfvB.HoleM
