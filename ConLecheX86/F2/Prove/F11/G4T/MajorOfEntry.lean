import ConLecheX86.F2.Prove.F11.G4T.MajorOfTable
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorOf
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.Spine2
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
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.Blk.CGModel

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.IbTargetMajorOf

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorOf (code code_eq_text)

variable [XHost] (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 112 ≤ nd)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T L nd a R ra t).Region ((majorOfC T L nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal16, hargs, hacc⟩ := hpre
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hr8, hr9, hshp, hmsn, hmsi, hmsc, hnp, hpf, hpl, hrs, hlive, -⟩, hrep, hφ, hlim,
    hneed, hroom⟩, -⟩ := id hargs
  obtain ⟨hka, hra, ⟨hrh, hrm⟩, harea⟩ := id hacc
  have hneed' : a.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h104 : a.lo.toNat + 104 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 104) h104
  have hpre_eq : (majorOfC T L nd).pre a t.noMem = F7.KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
      IbRoom a.S a.rb a.rt a.rl ∗ cells a.a ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) := by
    rw [hsp]; rfl
  rw [hpre_eq, frame13 h104]
  have h112 : a.lo.toNat + 112 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hr64 := s.regs.rsp.toBitVec.isLt
  have e112 : s.regs.rsp.toBitVec - 104#64 - 8#64 = s.regs.rsp.toBitVec - 112#64 := by bv_omega
  have hlo112 : memRegion a.lo ((s.regs.rsp.toBitVec - 104#64).toNat - a.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 112#64) 8 ∗ memRegion a.lo ((s.regs.rsp.toBitVec - 112#64).toNat - a.lo.toNat) := by
    have hs1 : (s.regs.rsp.toBitVec - 104#64).toNat = s.regs.rsp.toBitVec.toNat - 104 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hs2 : (s.regs.rsp.toBitVec - 112#64).toNat = s.regs.rsp.toBitVec.toNat - 112 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [memRegion_split_below (n := 8) (by omega), hs1, hs2,
      show s.regs.rsp.toBitVec - 104#64 - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 112#64 from e112,
      show s.regs.rsp.toBitVec.toNat - 104 - 8 - a.lo.toNat = s.regs.rsp.toBitVec.toNat - 112 - a.lo.toNat by omega]
  have hst112 : StackAt 0 (s.regs.rsp.toBitVec - 112#64) := by
    have := harea.below (n := 112) h112
    exact StackArea.guard (slack := 0) this (by have := this.1; omega)
  have ha104 : (s.regs.rsp.toBitVec - 104#64).toNat % 16 = 0 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  xrun hk
  xcallHe hal with (⟨a.rb, a.rt, a.rl⟩ : AllocArgs) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
    rw [h14, show s.regs.rsp.toBitVec - 104#64 - 8 = s.regs.rsp.toBitVec - 112#64 from e112, hlo112]
    xent
  case hal => exact ha104
  case hdf => exact hdf
  case hargs => exact hroom
  case hacc =>
    simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14]; exact hra
  case hstk => show StackAt 0 (s.regs.rsp.toBitVec - 104#64 - 8#64); rw [e112]; exact hst112
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept (any_rest (by xent) hm')))
    · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
    · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
  case hret =>
    intro s1 hres1
    refine wpS_takePure fun hφ1 => ?_
    simp only [ibAllocC, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64, BitVec.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod, round8_64, memRegion_zero, emp_sepConj] at hres1 hφ1 ⊢
    obtain ⟨hax1, hdi1⟩ := hres1
    rw [h14]
    simp only [F7.KCells, StoreCells2]
    xrun hk
    xcallHe hsl with (⟨a.σ.store, a.x.img, a.a.mty⟩ : F5.Spine.SpArgs) (frame := F2)
    case hd => decide
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F5.Spine.spineLenC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
      rw [h15, show s.regs.rsp.toBitVec - 104#64 - 8 = s.regs.rsp.toBitVec - 112#64 from e112]
      xent
    case hal => exact ha104
    case hdf => rfl
    case hargs =>
      simp only [ConLecheX86.F2.Prove.F5.Spine.spineLenC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hrep.1, hlive, hr9⟩
    case hacc =>
      simp only [ConLecheX86.F2.Prove.F5.Spine.spineLenC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h15]; exact RdOK.of_wr hka.1.2.1
    case hstk => show StackAt 0 (s.regs.rsp.toBitVec - 104#64 - 8#64); rw [e112]; exact hst112
    case hend => intro ra' a' s' hg' _; exact hg'.elim
    case hret =>
      intro s2 hres2
      simp only [ConLecheX86.F2.Prove.F5.Spine.spineLenC2, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64,
        memRegion_zero, emp_sepConj] at hres2 ⊢
      obtain ⟨k2, h2, hk2, hh2, hax2, hdx2, hv2⟩ := hres2
      rw [← h15]
      have hwf := hrep.1.wf
      have hm32 : a.a.mty < 4294967296 := hlive.lt32 hwf
      have hk2l : k2 ≤ a.a.mty := by
        have := numArgsS_le hrep.1.wf2 (a.a.mty + 1) (Nat.lt_succ_self _) hk2; omega
      have hk32 : k2 < 4294967296 := Nat.lt_of_le_of_lt hk2l hm32
      have h4k : (s2.regs.rax.toBitVec * 4#64).toNat = 4 * k2 := by
        rw [BitVec.toNat_mul, hax2]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
      obtain ⟨hroom1, hrt1⟩ := room_ok_alloc (n := 64) hroom hφ1.1
      rw [round8_64] at hroom1 hrt1
      xrun hk
      xcallHe hal with (⟨a.rb, a.rt + 64#64, a.rl⟩ : AllocArgs) (frame := F3)
      case hd => decide
      case hmem =>
        simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
        rw [h14, show s.regs.rsp.toBitVec - 104#64 - 8 = s.regs.rsp.toBitVec - 112#64 from e112]
        xent
      case hal => exact ha104
      case hdf => rfl
      case hargs => exact hroom1
      case hacc =>
        simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14]; exact room_acc_mono hra (by rw [hrt1]; omega) hroom1.le2
      case hstk => show StackAt 0 (s.regs.rsp.toBitVec - 104#64 - 8#64); rw [e112]; exact hst112
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept (any_rest (by xent) hm')))
        · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
        · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
      case hret =>
        intro s3 hres3
        refine wpS_takePure fun hφ3 => ?_
        simp only [ibAllocC, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          memRegion_zero, emp_sepConj, h4k] at hres3 hφ3 ⊢
        obtain ⟨hax3, hdi3⟩ := hres3
        have hrl := a.rl.isLt
        have h4r : 4 * k2 ≤ a.rl.toNat - (a.rt.toNat + 64) := by rw [← hrt1]; exact hφ3.1
        obtain ⟨hroom3, hrt3⟩ := room_ok_alloc (n := 4 * k2) hroom1 hφ3.1
        rw [h14, show s.regs.rsp.toBitVec - 104#64 - 8 = s.regs.rsp.toBitVec - 112#64 from e112,
          region_cut (a.rt + 64#64) (a.rt + 64#64 + BitVec.ofNat 64 (4 * k2)) (4 * k2) (round8 (4 * k2) - 4 * k2)
            (round8 (4 * k2)) rfl (by have := round8_le (4 * k2); omega) (by have := round8_lt (4 * k2); omega)]
        refine wpS_ibl (a := a.rt + 64#64) (n := k2) (by omega) (by xent) (fun old hold => ?_)
        xrun hk
        xcallHe hsf with (⟨⟨a.σ.store, a.x.img, a.a.mty⟩, a.rt + 64#64, k2, old⟩ : ConLecheX86.F2.Prove.F5.Spine.FillArgs) (frame := F4)
        case hd => decide
        case hmem =>
          simp only [ConLecheX86.F2.Prove.F5.Spine.spineFillC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
          rw [show s.regs.rsp.toBitVec - 104#64 - 8 = s.regs.rsp.toBitVec - 112#64 from e112]
          xent
        case hal => exact ha104
        case hdf => rfl
        case hargs =>
          simp only [ConLecheX86.F2.Prove.F5.Spine.spineFillC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          exact ⟨hrep.1, hlive, hr9, hax3, hax2, hk2, hold, by rw [hrt1]; omega⟩
        case hacc =>
          simp only [ConLecheX86.F2.Prove.F5.Spine.spineFillC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [h15]
          refine ⟨RdOK.of_wr hka.1.2.1, ?_⟩
          have := (room_acc_mono hra (by rw [hrt1]; omega) hroom1.le2).2.2.2
          exact this.within (by rw [BitVec.sub_self, BitVec.toNat_zero, hrt1]; omega)
        case hstk => show StackAt 0 (s.regs.rsp.toBitVec - 104#64 - 8#64); rw [e112]; exact hst112
        case hend => intro ra' a' s' hg' _; exact hg'.elim
        case hret =>
          intro s4 _
          refine wpS_takeEx fun args hA4 => ?_
          simp only [ConLecheX86.F2.Prove.F5.Spine.spineFillC2, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64,
            memRegion_zero, emp_sepConj] at hA4 ⊢
          obtain ⟨v2, hv2'⟩ := Option.isSome_iff_exists.mp hv2
          have hlf := F5.Spine.live_facts hrep.1 hv2'
          have hidx : s2.regs.rdx.toBitVec.toNat < a.x.img.us.length := by rw [hdx2]; omega
          have hidx1 : s2.regs.rdx.toBitVec.toNat + 2 < a.x.img.us.length := by rw [hdx2]; omega
          have hhl : 8 < a.a.hdr.length := by rw [hshp.1]; decide
          rw [← hdi] at hrh
          have hacc' : RdOK s.regs.r15.toBitVec (4 * a.x.img.us.length) := by
            rw [h15]; exact RdOK.of_wr hka.1.2.1
          simp only [IbTargetMajorOf.cells]
          rw [← hdi]
          xrun hk
          ·
            xend
            exact majorOf_out_end T L ConLecheX86.Prove.Exit.GiveUp.reject hsaved.2.2.2.2.1 hsaved.2.2.2.2.2
              (by first | rfl | exact hdf) hkept (any_rest (by xent) hm)
          ·
            rename_i h4 _
            have h4' : ConLecheX86.Prove.Store.tagOf (.e v2) = 4 := by
              rw [← hlf.1, ← F5.Spine.tag_byte]
              show (BitVec.setWidth 8 (a.x.img.us.getD h2 0#32)).toNat = 4
              have := congrArg BitVec.toNat h4
              rw [hdx2] at this
              simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this ⊢
              omega
            obtain ⟨I, us, rfl⟩ : ∃ I us, v2 = .const I us := by
              cases v2 <;> simp [ConLecheX86.Prove.Store.tagOf] at h4' ⊢
            obtain ⟨hIh, huh⟩ := const_kids hrep.1.wf2 hv2'
            obtain ⟨hcgI, hcgU, hcg4⟩ := ConLecheX86.F2.Prove.F11.Blk.cgNode_const hrep.1.wf2 hrep.1.arena hv2'
            have hh32 : h2 < 2 ^ 32 := hlf.2.2.2.2
            have hka2 : k2 = args.length := by
              have := numArgsS_len (a.a.mty + 1) (Nat.lt_succ_self _) hk2 hA4
              simpa using this
            subst hka2
            have hk32 : a.a.p.k < 2 ^ 32 := by
              have := hshp.2.1
              simp only [ShK, lo32] at this
              rw [← this]; exact BitVec.isLt _
            xcut (.find ⟨args, h2, I, us⟩)
            · refine ⟨⟨?_, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, by first | rfl | exact hdf, hkept, ?_, ?_,
                ⟨s, hsp, hargs, hacc⟩, ?_⟩, hdi, hax1, hax3, hax2, hdx2, ?_, ?_, ?_, ?_, ?_, ⟨hk2, hh2, hA4, hv2'⟩, Nat.lt_trans hIh hh32, hroom3, by simp only [topA]; rw [hrt3, hrt1]⟩
              · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 104#64 + 104#64
                rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
              · rw [← hsaved.2.2.2.2.1]; exact h14
              · rw [← hsaved.2.2.2.2.2]; exact h15
              · rw [← hsp]; exact hal16
              · simp only [hdx2, BitVec.ushiftRight_zero, BitVec.setWidth_eq]
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
                exact hcgI
              · show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0))).toNat = a.a.p.k
                have := hshp.2.1
                simp only [ShK, lo32, BitVec.toNat_setWidth] at this
                simp only [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, Nat.reducePow]
                omega
              · show (0#64).toNat ≤ a.a.p.k
                simp
              · show a.a.hdr.getD 6 0#64 = a.a.hdr.getD 6 0#64 + BitVec.ofNat 64 (40 * (0#64).toNat)
                simp
              · intro j hj
                exact absurd hj (by simp)
            · have hr9' : s.regs.r9.toBitVec = BitVec.ofNat 64 a.a.mty := by rw [← hr9, BitVec.ofNat_toNat, BitVec.setWidth_eq]
              have hdx' : s.regs.rdx.toBitVec = BitVec.ofNat 64 a.a.pfvs.length := by
                rw [← hdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
              have hdx2' : s2.regs.rdx.toBitVec = BitVec.ofNat 64 h2 := by rw [← hdx2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
              obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := fb_addrs s.regs.rsp.toBitVec
              simp only [FindMem, FrameF, F7.KCells, StoreCells2, IbTargetMajorOf.cells, topA, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10,
                e11, e12]
              rw [hcx] at hm
              rw [hlo112, ← h15, ← hdi, ← hsi, ← hr9', ← hdx', ← hdx2', ← hsaved.1, ← hsaved.2.1,
                ← hsaved.2.2.1, ← hsaved.2.2.2.1]
              xsep hm
            · show 2 ^ 68 + (a.a.p.k - (0#64).toNat) < 2 ^ 70
              simp only [BitVec.toNat_ofNat]
              omega

end ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf
