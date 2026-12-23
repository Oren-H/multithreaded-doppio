import ConLecheX86.F2.Prove.F11.G4.AuxFire32151
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.FireBase151
import ConLecheX86.F2.Prove.F11.G4.FireEntry151
import ConLecheX86.F2.Prove.F11.G4.FireLem151
import ConLecheX86.F2.Prove.F11.G4.FireLev151
import ConLecheX86.F2.Prove.F11.G4.FirePin151
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.RecsIC32283
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G4.AuxFire32Levpad14
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4

open ConLecheX86.F2.Prove.F11.G4.AuxFire151
open_if_ns ConLecheX86.F2.Prove.F11.G4
open ConLecheX86.F2.Prove.F11.G4.AuxFire32151 (drop32 Cells32 Base32 cuts32 nP32_lt32)

section Regions

variable (T : TierI) [XHost]

set_option maxHeartbeats 1000000 in
/-- **The join of the two pad paths**. -/
theorem r_levpad32 {k : Nat} (hk : XInfixAt code k) (nd : Nat) (h48 : 48 ≤ nd) (y : IArgs T FireArgs32)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts32 T nd y R ra t).Region ((auxFireIC32 T fireFR32 nd).Outcome 0 y R ra t) .levpad := by
  xenter hk
  obtain ⟨hb, hr8, hbx⟩ := hpre
  obtain ⟨hdf, hkept, h14, h15, hsp, hal, h12, hbp, hS, hB, hdi, hrsi, hFR, hrep, hφt, hslack, hnd', hroom,
    hkacc, hracc, hroacc, harea, hnb, hroacc32⟩ := id hb
  have hq8 := q4_lt T (drop32 T y)
  have hql := csPad_length T (drop32 T y)
  have hrl := y.rl.isLt
  have htl := t.regs.rsp.toBitVec.isLt
  have hlo := y.lo.isLt
  have hsp48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hstk : StackAt 40 t.regs.rsp.toBitVec := StackArea.guard harea (by omega)
  have hrsp8 : RdOK s.regs.rsp.toBitVec 8 := by
    rw [hsp]
    exact hstk.1.within (by rw [BitVec.sub_self]; decide)
  have hw4 : WrOK s.regs.r8.toBitVec 4 := by
    rw [hr8]; exact hracc.2.2.2.sub _ _ (by omega)
  have hr4 : RdOK s.regs.r8.toBitVec 4 := RdOK.of_wr hw4
  have hnb64 : nbOf T (drop32 T y) ≤ 2 ^ 64 := Nat.le_trans hnb (by omega)
  have hrt : (drop32 T y).rt = y.rt := rfl
  simp only [FrameS, Rec, hql, hrt]
  rw [show nbOf T (drop32 T y) - 4 * qOf T (drop32 T y) =
      4 + (nbOf T (drop32 T y) - 4 * qOf T (drop32 T y) - 4) from
      nb_q_split (nL T (drop32 T y)) (nP T (drop32 T y)),
    memRegion_split _ 4 _ (nb_q_le _ (qOf T (drop32 T y)) hnb64), ← hr8]
  xrun hk
  xcut (.pin [] y.σ y.x y.φ)
  · refine ⟨⟨hdf, hkept, h14, h15, hsp, hal, h12, hbp, hS, hB, hdi, hrsi, hFR, hrep, hφt, hslack, hnd',
      hroom, hkacc, hracc, hroacc, harea, hnb, hroacc32⟩,
      ⟨Nat.zero_le _, ?_, hrep, igeom_refl T _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, hkacc,
        fun _ hx => absurd hx (List.not_mem_nil)⟩, ?_, hbx⟩
    · show @abstractPrefixListF2 RState T.I y.a.rP (y.a.M.ds.take 0) y.σ = .ok ([], y.σ)
      rw [List.take_zero]; rfl
    · show s.regs.r8.toBitVec + 4#64 = y.rt + BitVec.ofNat 64 (4 * (qOf T (drop32 T y) + 1 + 0))
      rw [hr8, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, addr_norm, q1_eq (qOf T (drop32 T y))]
  · simp only [FrameS, Rec, csPin_length, Nat.add_zero, Nat.sub_zero, List.length_nil, hrt]
    rw [show csPin T (drop32 T y) [] = csPad T (drop32 T y) ++ [BitVec.ofNat 32 (nP T (drop32 T y))] by
      simp only [csPin, List.map_nil]]
    rw [WordList.words32_append, hql, sub_q1 (nbOf T (drop32 T y)) (qOf T (drop32 T y)),
      Nat.add_zero (qOf T (drop32 T y) + 1), mul4_succ (qOf T (drop32 T y)), ← addr_norm]
    simp only [X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, sepConj_emp]
    rw [← sw32_ofNat (nP T (drop32 T y)), ← hr8]
    xsep hm
  · show nP T (drop32 T y) - 0 < 2 ^ 64
    have := nP32_lt32 T hFR
    omega

end Regions

end ConLecheX86.F2.Prove.F11.G4.AuxFire32Levpad14
