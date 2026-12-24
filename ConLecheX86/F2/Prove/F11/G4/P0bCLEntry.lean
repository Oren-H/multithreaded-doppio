import ConLecheX86.F2.Prove.F11.G4.P0bCLFacts
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bCuts
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.MipEntry
import ConLecheX86.F2.Prove.F7.MipFast

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P0bCuts
open_if_ns ConLecheX86.Prove.F11.G4.P0bCuts
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P0bCuts

open_if_ns ConLecheX86.Prove.F11.G4.P0b
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P0b
open ConLecheX86.F2.Prove.F11.G4.P0bCode (code)

set_option linter.unusedSectionVars false

variable [XHost] (T : TierI)

theorem cl_entry_pf {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T ClA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (ccuts T nd a R ra t).Region ((closeLamsC T nd).Outcome 0 a R ra t) .entry := by
  have hk := ConLecheX86.F2.Prove.F11.G4.P0bCuts.clCode_of hk
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hn32, hlb, hlbs⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, hxa, harea⟩ := id hacc
  have hn62 : 4 * a.a.bs.length < 2 ^ 64 := by lia
  clear hn32
  have hneed' : a.lo.toNat + (nd + 64) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h56 : a.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) h56
  have h40 : memRegion (s.regs.rsp.toBitVec - 40#64) 8 = memRegion (s.regs.rsp.toBitVec - 40#64) 4 ∗
      memRegion (s.regs.rsp.toBitVec - 36#64) 4 := by
    rw [show (8 : Nat) = 4 + 4 from rfl, memRegion_split _ 4 4 (by decide)]
    rw [show s.regs.rsp.toBitVec - 40#64 + BitVec.ofNat 64 4 = s.regs.rsp.toBitVec - 36#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  generalize hO : (closeLamsC T nd).Outcome 0 a R ra t = O
  simp only [ConLecheX86.F2.Prove.F11.G4.P0b.closeLamsC, closeLamsSig]
  delta ibC MachineData.noMem
  dsimp only
  have hr944 : RdOK (s.regs.r14.toBitVec + 944#64) 8 := by rw [h14]; exact RdOK.of_wr hra.2.1
  simp only [IbRoom]
  rw [← hsp, ConLecheX86.Prove.F11.G4.P0bCuts.frame7 h56, h40, ← h14]
  xrun hk
  have hr0 := s.regs.rsp.toBitVec.isLt
  have hn4 : (s.regs.rsi.toBitVec <<< 2).toNat = 4 * a.a.bs.length := by
    rw [BitVec.toNat_shiftLeft, hsi, Nat.shiftLeft_eq]; lia
  have hr56 : (s.regs.rsp.toBitVec - 56#64).toNat = s.regs.rsp.toBitVec.toNat - 56 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hlo' : s.regs.rsp.toBitVec - 56#64 - BitVec.ofNat 64 ((s.regs.rsp.toBitVec - 56#64).toNat - a.lo.toNat) =
      a.lo := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hr56]; lia
  xcallRe hal0 with (⟨a.rb, a.rt, a.rl⟩ : AllocArgs)
  case room => exact (s.regs.rsp.toBitVec - 56#64).toNat - a.lo.toNat
  case hroom => rw [hr56]; lia
  case hD => lia
  case hmem =>
    simp only [Reg64s.get64, ibAllocC, ConLecheX86.Prove.F11.G4.P0bCuts.callEntry_r14', IbRoom]
    rw [hlo']
    xent
  case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; rw [hr56]; lia
  case hdf => exact hdf
  case hargs => exact hroom
  case hacc => show IbRoomAcc _ _ _; rw [ConLecheX86.Prove.F11.G4.P0bCuts.callEntry_r14', h14]; exact hra
  case hstk =>
    have := (harea.below (n := 64) (by lia)).guard (slack := 0) (by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
    simp only [Reg64s.get64]
    rwa [show s.regs.rsp.toBitVec - 56#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl ?_)
    rw [← hO]
    refine ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_
    · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
    · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
    · exact ConLecheX86.Prove.F11.G4.P0bCuts.end_any' hm' (by xent)
  case hret =>
    intro s' hres
    obtain ⟨hrax, -⟩ := hres
    have hrax' : s'.regs.rax.toBitVec = a.rt := hrax
    refine ConLecheX86.Prove.F11.G4.P0bCuts.wpS_sat_pure (by
      conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun hal1 => ?_)
    simp only [Reg64s.get64, ConLecheX86.Prove.F11.G4.P0bCuts.callEntry_r14', ConLecheX86.Prove.F11.G4.P0bCuts.callEntry_rdi', hn4] at hal1 ⊢
    have hR8 : round8 (4 * a.a.bs.length) ≤ a.rl.toNat - a.rt.toNat := by
      have := hroom.al_top; have := hroom.al_lim; have := hroom.le2; have := hal1.1; unfold round8; lia
    have hb8 : round8 (4 * a.a.bs.length) ≤ 2 ^ 64 := by have := a.rl.isLt; lia
    rw [hlo', ConLecheX86.Prove.F11.G4.P0bCuts.alloc_words a.rt _ hb8]
    refine ConLecheX86.Prove.F11.G4.P0bCuts.wpS_sat_ex (by
      conv => lhs; simp only [sepExists_sepConj, sepConj_sepExists]
      exact entails_refl _) (fun ws => ?_)
    refine ConLecheX86.Prove.F11.G4.P0bCuts.wpS_sat_pure (by
      conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun hws => ?_)
    xrun hk
    obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
    have hbody : BitVec.setWidth 32 s.regs.rcx.toBitVec = BitVec.ofNat 32 a.a.body := by
      apply BitVec.eq_of_toNat_eq; simp [hcx]
    have h8r : round8 (4 * a.a.bs.length) % 8 = 0 := by unfold round8; lia
    xcut (.dom ⟨0, a.σ, a.x, a.φ, [], ws⟩)
    · refine ⟨⟨?_, hdi, hsi, hdx, h14', h15', rfl, hkept, by rw [← h14']; exact h14, by rw [← h15']; exact h15,
        ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal, hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka, ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩,
        Nat.le_refl _, fun _ _ _ => rfl, ?_, (ConLecheX86.Prove.F11.G4.P0bCuts.roomOK_alloc hroom hR8 h8r).1, hws, hlbs, hlb, by simp, by simp⟩, rfl, Nat.zero_le _, rfl,
        fun v σ' h => by rw [domRest_zero] at h; exact h⟩
      · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 56#64 + 56#64
        rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
      · show a.rt.toNat + round8 (4 * a.a.bs.length) ≤ a.rl.toNat
        have := hroom.le2; lia
    · rw [hbx, hbp, h12, h13, hrax', hbody, h14] at hm
      simp only [ConLecheX86.F2.Prove.F11.G4.P0bCuts.clMem, ConLecheX86.F2.Prove.F11.G4.P0bCuts.clR]
      xnormt
      xsep hm
    · lia

end ConLecheX86.F2.Prove.F11.G4.P0bCuts
