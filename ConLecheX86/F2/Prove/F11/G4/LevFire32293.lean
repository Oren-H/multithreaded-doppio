import ConLecheX86.F2.Prove.F11.G4.AuxFire32151
import ConLecheX86.F2.Roots.ViewE2
import ConLecheX86.F2.Prove.F11.G4.RecsIC32283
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
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G4.LevFire32293
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4

open ConLecheX86.F2.Prove.F11.G4.AuxFire151
open_if_ns ConLecheX86.F2.Prove.F11.G4
open ConLecheX86.F2.Prove.F11.G4.AuxFire32151
open ConLecheX86.F2.Prove.F11.G4.DsAt32293 (DsAt32)

variable (T : TierI) [XHost]

omit [XHost] in
@[simp] theorem drop32_rt (y : IArgs T FireArgs32) : (drop32 T y).rt = y.rt := rfl

set_option maxHeartbeats 1000000 in
/-- **The level-copy loop at the u32 chunks**. -/
theorem r_lev32 {k : Nat} (hk : XInfixAt code k) (nd : Nat) (h48 : 48 ≤ nd) (y : IArgs T FireArgs32)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts32 T nd y R ra t).Region ((auxFireIC32 T fireFR32 nd).Outcome 0 y R ra t) .lev := by
  xenter hk
  obtain ⟨hb, hcx, hrdx, hr8, hbx⟩ := hpre
  obtain ⟨hdf, hkept, h14, h15, hsp, hal, h12, hbp, hS, hB, hdi, hrsi, hFR, hrep, hφt, hslack, hnd', hroom,
    hkacc, hracc, hroacc, harea, hnb, hroacc32⟩ := id hb
  obtain ⟨us, hvs, hus32⟩ := ConLecheX86.F2.Prove.F11.levels_of_fireFR32 hrep hFR
  have hlv : lvs T (drop32 T y) = us := by
    simp only [lvs, drop32_sigma, drop32_M, hvs, Option.getD_some]
  have hvs' : y.σ.store.viewLs? y.a.M.lvls = some (lvs T (drop32 T y)) := by rw [hlv]; exact hvs
  obtain ⟨-, hu32', hbnd, -, -⟩ := ConLecheX86.F2.Roots.ViewE.lsnode2 hrep.1.wf2 hrep.1.arena hvs'
  obtain ⟨L, hL⟩ : ∃ L : Nat, y.a.M.lvls = L := ⟨_, rfl⟩
  have hu32 : ∀ i (hi : i < nL T (drop32 T y)), (y.x.img.us.getD (L + 4 + i) 0#32).toNat = (lvs T (drop32 T y))[i] := by
    intro i hi; rw [← hL]; exact hu32' i hi
  have hulen : L + 4 + nL T (drop32 T y) ≤ y.x.img.us.length := by rw [← hL]; exact hbnd
  rw [hL] at hrdx
  have hqdef : qOf T (drop32 T y) = 2 + 2 * ((nL T (drop32 T y) + 1) / 2) := rfl
  have hnbdef : nbOf T (drop32 T y)
      = 8 + 4 * (2 * ((nL T (drop32 T y) + 1) / 2) + 2 * ((nP T (drop32 T y) + 2) / 2)) := rfl
  have hrl := y.rl.isLt
  have hrtlt := y.rt.isLt
  have hnb64 : nbOf T (drop32 T y) ≤ 2 ^ 64 := by omega
  have hrt8 : y.rt.toNat % 8 = 0 := hroom.al_top
  by_cases hz : s.regs.rcx.toBitVec = 0#64
  ·
    have hcx0 : s.regs.rcx.toBitVec.toNat = 0 := by rw [hz]; rfl
    have hjn : nL T (drop32 T y) - s.regs.rcx.toBitVec.toNat = nL T (drop32 T y) := by omega
    rw [hjn] at hr8 ⊢
    have hr8n : s.regs.r8.toBitVec.toNat = y.rt.toNat + (8 + 4 * nL T (drop32 T y)) := by
      rw [hr8]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rcases (show nL T (drop32 T y) % 2 = 0 ∨ nL T (drop32 T y) % 2 = 1 from by omega) with hpar | hpar
    · have hand : s.regs.r8.toBitVec &&& 4#64 = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [and4_toNat, BitVec.toNat_ofNat]
        omega
      xrun hk
      xcut .levpad
      · refine ⟨⟨hdf, hkept, h14, h15, hsp, hal, h12, hbp, hS, hB, hdi, hrsi, hFR, hrep, hφt, hslack,
          hnd', hroom, hkacc, hracc, hroacc, harea, hnb, hroacc32⟩, ?_, hbx⟩
        show s.regs.r8.toBitVec = y.rt + BitVec.ofNat 64 (4 * qOf T (drop32 T y))
        rw [hr8, hqdef, show 4 * (2 + 2 * ((nL T (drop32 T y) + 1) / 2))
          = 8 + 4 * nL T (drop32 T y) from by omega]
      · rw [csPad_even T (drop32 T y) hpar]
        xsep hm
      · show (2 : Nat) ^ 64 < 2 ^ 65 + s.regs.rcx.toBitVec.toNat
        omega
    · have hand : s.regs.r8.toBitVec &&& 4#64 = 4#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [and4_toNat, BitVec.toNat_ofNat]
        omega
      have hw4 : WrOK s.regs.r8.toBitVec 4 := by
        rw [hr8]; exact hracc.2.2.2.sub _ _ (by omega)
      simp only [Rec, drop32_rt, csLev_length T (drop32 T y) (nL T (drop32 T y)) (Nat.le_refl _)]
      rw [show (4 : Nat) * (2 + nL T (drop32 T y)) = 8 + 4 * nL T (drop32 T y) from by omega,
        show nbOf T (drop32 T y) - (8 + 4 * nL T (drop32 T y))
          = 4 + (nbOf T (drop32 T y) - (8 + 4 * nL T (drop32 T y)) - 4) from by omega,
        memRegion_split _ 4 _ (by omega), ← hr8]
      xrun hk
      · exfalso
        have hcon : s.regs.r8.toBitVec &&& 4#64 = 0#64 := by assumption
        rw [hand] at hcon
        exact absurd hcon (by decide)
      · xcut .levpad
        · refine ⟨⟨hdf, hkept, h14, h15, hsp, hal, h12, hbp, hS, hB, hdi, hrsi, hFR, hrep, hφt, hslack,
            hnd', hroom, hkacc, hracc, hroacc, harea, hnb, hroacc32⟩, ?_, hbx⟩
          show s.regs.r8.toBitVec + 4#64 = y.rt + BitVec.ofNat 64 (4 * qOf T (drop32 T y))
          rw [hr8, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, addr_norm, hqdef,
            show 4 * (2 + 2 * ((nL T (drop32 T y) + 1) / 2))
              = 8 + 4 * nL T (drop32 T y) + 4 from by omega]
        · simp only [Rec, drop32_rt, csPad_length]
          rw [csPad_odd T (drop32 T y) hpar, WordList.words32_append,
            csLev_length T (drop32 T y) (nL T (drop32 T y)) (Nat.le_refl _), hqdef,
            show 4 * (2 + 2 * ((nL T (drop32 T y) + 1) / 2))
              = 8 + 4 * nL T (drop32 T y) + 4 from by omega,
            show (4 : Nat) * (2 + nL T (drop32 T y)) = 8 + 4 * nL T (drop32 T y) from by omega,
            show nbOf T (drop32 T y) - (8 + 4 * nL T (drop32 T y) + 4)
              = nbOf T (drop32 T y) - (8 + 4 * nL T (drop32 T y)) - 4 from by omega,
            show y.rt + BitVec.ofNat 64 (8 + 4 * nL T (drop32 T y) + 4)
              = s.regs.r8.toBitVec + 4#64 from by
              rw [hr8, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, addr_norm], ← hr8]
          simp only [X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, sepConj_emp]
          xsep hm
        · show (2 : Nat) ^ 64 < 2 ^ 65 + s.regs.rcx.toBitVec.toNat
          omega
  ·
    have hpos : 0 < s.regs.rcx.toBitVec.toNat := by
      rcases Nat.eq_zero_or_pos s.regs.rcx.toBitVec.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hz
      · exact h
    generalize hjj : nL T (drop32 T y) - s.regs.rcx.toBitVec.toNat = j at hrdx hr8 ⊢
    have hjlt : j < nL T (drop32 T y) := by omega
    have hjle : j ≤ nL T (drop32 T y) := by omega
    have hwlt : L + 4 + j < y.x.img.us.length := by omega
    have heqa : s.regs.rdx.toBitVec = y.B + BitVec.ofNat 64 (4 * (L + 4 + j)) := by
      rw [hrdx, show 4 * (L + 4 + j) = 4 * L + 16 + 4 * j from by omega]
    obtain ⟨F, hF⟩ := arena_u32 (B := y.B) (us := y.x.img.us) (j := L + 4 + j) hwlt heqa (hu32 j hjlt)
    have hw4 : WrOK s.regs.r8.toBitVec 4 := by
      rw [hr8]; exact hracc.2.2.2.sub _ _ (by omega)
    have hrd4 : RdOK s.regs.rdx.toBitVec 4 := by
      rw [hrdx]; exact (RdOK.of_wr hkacc.1.2.1).sub _ _ (by omega)
    simp only [Cells32, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, Rec, drop32_rt, csLev_length T (drop32 T y) j hjle]
    rw [show (4 : Nat) * (2 + j) = 8 + 4 * j from by omega,
      show nbOf T (drop32 T y) - (8 + 4 * j)
        = 4 + (nbOf T (drop32 T y) - (8 + 4 * j) - 4) from by omega,
      memRegion_split _ 4 _ (by omega), ← hr8, hF]
    xrun hk
    have hcx1 : (s.regs.rcx.toBitVec - 1#64).toNat = s.regs.rcx.toBitVec.toNat - 1 := by
      have := s.regs.rcx.toBitVec.isLt
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    have hj1 : nL T (drop32 T y) - (s.regs.rcx.toBitVec.toNat - 1) = j + 1 := by omega
    xcut .lev
    · refine ⟨⟨hdf, hkept, h14, h15, hsp, hal, h12, hbp, hS, hB, hdi, hrsi, hFR, hrep, hφt, hslack, hnd',
        hroom, hkacc, hracc, hroacc, harea, hnb, hroacc32⟩, ?_, ?_, ?_, hbx⟩
      · show (s.regs.rcx.toBitVec - 1#64).toNat ≤ nL T (drop32 T y)
        omega
      · show s.regs.rdx.toBitVec + 4#64 = y.B + BitVec.ofNat 64
          (4 * y.a.M.lvls + 16 + 4 * (nL T (drop32 T y) - (s.regs.rcx.toBitVec - 1#64).toNat))
        rw [hcx1, hj1, hL, hrdx, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, addr_norm,
          show 4 * L + 16 + 4 * j + 4 = 4 * L + 16 + 4 * (j + 1) from by omega]
      · show s.regs.r8.toBitVec + 4#64 = y.rt + BitVec.ofNat 64
          (8 + 4 * (nL T (drop32 T y) - (s.regs.rcx.toBitVec - 1#64).toNat))
        rw [hcx1, hj1, hr8, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, addr_norm,
          show 8 + 4 * j + 4 = 8 + 4 * (j + 1) from by omega]
    · rw [hcx1, hj1]
      simp only [Cells32, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, Rec, drop32_rt, csLev_length T (drop32 T y) (j + 1) (by omega)]
      rw [csLev_succ T (drop32 T y) j hjlt, WordList.words32_append,
        csLev_length T (drop32 T y) j hjle,
        show (4 : Nat) * (2 + (j + 1)) = 8 + 4 * j + 4 from by omega,
        show (4 : Nat) * (2 + j) = 8 + 4 * j from by omega,
        show nbOf T (drop32 T y) - (8 + 4 * j + 4)
          = nbOf T (drop32 T y) - (8 + 4 * j) - 4 from by omega,
        show y.rt + BitVec.ofNat 64 (8 + 4 * j + 4) = s.regs.r8.toBitVec + 4#64 from by
          rw [hr8, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, addr_norm], ← hr8]
      simp only [X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, sepConj_emp]
      rw [hF]
      xsep hm
    · show 2 ^ 65 + (s.regs.rcx.toBitVec - 1#64).toNat < 2 ^ 65 + s.regs.rcx.toBitVec.toNat
      omega

end ConLecheX86.F2.Prove.F11.G4.LevFire32293
