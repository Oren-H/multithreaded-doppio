import ConLecheX86.Prove.F11.G4T.ClassesCtorsLemmas
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsCuts
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.View
import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassesCtors
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F7.EnvKView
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
import ConLecheX86.Prove.F11.G4T.ClassesCtorsEntry

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.ClassesCtors
open_if_ns ConLecheX86.Prove.F11.G4T.ClassesCtors
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.ClassesCtors

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.Code.IbClassesCtors (code)

/-! ## The frame: 160 bytes below the entry's `rsp` -/

variable [XHost] (T : TierI)

set_option maxHeartbeats 4000000 in
/-- **The entry region.** -/
theorem entry_region {k : Nat} (hk : XInfixAt code k) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) (hnd : 160 ≤ nd)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) : EntryRegion T L nd := by
  intro a R ra t
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal16, hargs, hacc⟩ := hpre
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hr8, hn32, hhl, hshk, hshnp, hshlv, hmsn, hnpk, hft, hrdf, hihr, hmsl,
    hftl, hpl⟩, hrep, hφ, hlim, hneed, hroom⟩, -⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hneed' : a.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h160 : a.lo.toNat + 160 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 160) h160
  have hpre_eq : (classesCtorsC T L nd).pre a t.noMem = KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
      IbRoom a.S a.rb a.rt a.rl ∗ a.a.cells ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) := by
    rw [hsp]; rfl
  rw [hpre_eq, cc_frame h160]
  have hr64 := s.regs.rsp.toBitVec.isLt
  have hst160 : StackAt 0 (s.regs.rsp.toBitVec - 160#64) := by
    have := harea.below (n := 160) h160
    exact StackArea.guard (slack := 0) this (by have := this.1; lia)
  have ha152 : (s.regs.rsp.toBitVec - 152#64).toNat % 16 = 0 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; lia
  have e160 : s.regs.rsp.toBitVec - 152#64 - 8#64 = s.regs.rsp.toBitVec - 160#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  xrun hk
  xcallHe hal with (⟨a.rb, a.rt, a.rl⟩ : AllocArgs) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
    rw [h14, show s.regs.rsp.toBitVec - 152#64 - 8 = s.regs.rsp.toBitVec - 160#64 from e160]
    xent
  case hal => exact ha152
  case hdf => exact hdf
  case hargs => exact hroom
  case hacc =>
    simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14]; exact hra
  case hstk => show StackAt 0 (s.regs.rsp.toBitVec - 152#64 - 8#64); rw [e160]; exact hst160
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept (cc_any_rest (by xent) hm')))
    · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
    · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
  case hret =>
    intro s1 hres1
    refine cc_takePure fun hφ1 => ?_
    simp only [ibAllocC, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      memRegion_zero, emp_sepConj] at hres1 hφ1 ⊢
    obtain ⟨hax1, hdi1⟩ := hres1
    rw [h14]
    xrun hk
    obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
    have h8 : (s.regs.r8.toBitVec * 8#64).toNat = 8 * a.a.ms.length := by
      rw [BitVec.toNat_mul, hr8]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; lia
    have hr8' : s.regs.r8.toBitVec = BitVec.ofNat 64 a.a.ms.length := by
      apply BitVec.eq_of_toNat_eq; rw [hr8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    obtain ⟨hroom1, hrt1⟩ := cc_room_ok_alloc (n := 8 * a.a.ms.length) hroom (h8 ▸ hφ1.1)
    rw [cc_round8_mul8] at hroom1 hrt1
    xcut (.cls ⟨⟨a.σ, a.x, a.φ, a.rt + BitVec.ofNat 64 (8 * a.a.ms.length)⟩, [], [], []⟩)
    · refine ⟨⟨?_, h14', h15', by first | rfl | exact hdf, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal16⟩,
        ?_, Nat.zero_le _, ⟨rfl, fun c hc => absurd hc (by simp), List.nodup_nil⟩,
        ⟨hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka, ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩, Nat.le_refl _, fun _ _ _ => rfl, by dsimp only; lia, hroom1, rfl⟩,
        by dsimp only; lia, ?_⟩
      · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 152#64 + 152#64
        rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
      · rw [← h14']; exact h14
      · rw [← h15']; exact h15
      · show (0#64).toNat = ([] : List (BitVec 64)).length
        rfl
      · refine ⟨?_, TyDsLive.nil _⟩
        simp only [List.length_nil, List.drop_zero, List.nil_append, bind_pure]
    · obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := cc_addrs s.regs.rsp.toBitVec
      have hlo : memRegion a.lo ((s.regs.rsp.toBitVec - 152#64).toNat - a.lo.toNat) =
          memRegion (s.regs.rsp.toBitVec - 160#64) 8 ∗
            memRegion a.lo ((s.regs.rsp.toBitVec - 160#64).toNat - a.lo.toNat) := by
        have hs1 : (s.regs.rsp.toBitVec - 152#64).toNat = s.regs.rsp.toBitVec.toNat - 152 := by
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
        have hs2 : (s.regs.rsp.toBitVec - 160#64).toNat = s.regs.rsp.toBitVec.toNat - 160 := by
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
        rw [memRegion_split_below (n := 8) (by lia), hs1, hs2,
          show s.regs.rsp.toBitVec - 152#64 - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 160#64 from e160,
          show s.regs.rsp.toBitVec.toNat - 152 - 8 - a.lo.toNat = s.regs.rsp.toBitVec.toNat - 160 - a.lo.toNat by lia]
      simp only [ClsMem, FrameC, Slots0, CcKnot, CtorsPart, RoomRecs, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10,
        List.length_nil, Nat.mul_zero, Nat.sub_zero, Nat.sub_self, memRegion_zero, pointsToWords64_nil,
        emp_sepConj, BitVec.add_zero]
      rw [hlo]
      rw [hax1, h8, cc_round8_mul8, hdi, hsi, hdx, hcx, hr8', hbx, hbp, h12, h13] at hm
      xsep hm
    · simp only [List.length_nil, Nat.sub_zero]
      lia

end ConLecheX86.F2.Prove.F11.G4T.ClassesCtors
