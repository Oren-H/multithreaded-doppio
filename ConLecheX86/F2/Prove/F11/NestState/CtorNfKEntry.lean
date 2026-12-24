import ConLecheX86.F2.Prove.F11.NestState.CtorNfKC
import ConLecheX86.F2.Prove.F11.NestState.CtorNfEntry
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53
import ConLecheX86.F2.Prove.F11.G4T.K53Erase
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestState.CtorNfC
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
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
import ConLecheX86.F2.Gen.HideBV

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.NestSt.CtorNf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.NestSt ConLecheX86.Prove.F11.NestSt.CtorNf

open_if_ns ConLecheX86.Prove.F11.Replace
open_if_ns ConLecheX86.F2.Prove.F11.Replace
open ConLecheX86.Prove.F11.Nest (NctxFix ProgRO FrameCells NFrame NsCells NsAcc)
open ConLecheX86.Prove.F11.NestState.Code
open ConLecheX86.F2.Prove.F11.G4T.K53Erase (mapM_take_succ mapM_take_zero ibList_snoc round8_le le_round8 round8_mod
  words64_region hsRO_intro wpS_sepExists wpS_pureL region40 callEntry_regs_r14 callEntry_regs_rdi)

variable (T : TierI) [XHost]

theorem r_entryK {k : Nat} (hk : XInfixAt nfCode k) {nd : Nat} (hnd : 96 ≤ nd)
    (ha : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (x : IArgs T NfA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T nd x R ra t).Region ((ctorNfKC T nd).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, -⟩ := hpre
  obtain ⟨⟨h14, h15, hregs, hrep, hφ, hlim, hneed, hroom⟩, hrb⟩ := id hargs
  obtain ⟨hka, hra, hnsacc, harea⟩ := id hacc
  rw [pre_eq]
  unfold FrameCells ProgRO
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine wpS_sepExists fun w => wpS_sepExists fun fw => ?_
  rw [HsRO.eq_1 (fw.getD 4 0#64) x.a.fr.ds]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine wpS_sepExists fun dsw => ?_
  simp only [sepConj_assoc]
  simp only [sepConj_pure_left_comm _ (List.length fw = 11 ∧ _)]
  refine wpS_pureL fun hA => ?_
  simp only [sepConj_pure_left_comm _ (List.map BitVec.toNat dsw = _ ∧ _)]
  refine wpS_pureL fun hB => ?_
  simp only [sepConj_pure_left_comm _ (BitVec.toNat w = _ ∧ _)]
  refine wpS_pureL fun hC => ?_
  obtain ⟨hlen, hw0, hw1, hw2, hw3, hw5, hw7, hhl, hw9, hw10, hFrd⟩ := id hA
  obtain ⟨hdi, hsi, hn32, hdx, hc32, hclive, hus32, hds32, hdslive, hfvok⟩ := id hregs
  rw [words11 _ _ hlen, hw0, hw1]
  simp only [sepConj_left_comm _ (NctxFix x.a.C x.a.ctx x.a.nh)]
  refine entry_ent (sepConj_mono (nctx_copy x.a.C x.a.ctx x.a.nh) (Entails.refl _)) ?_
  simp only [sepConj_assoc]
  simp only [sepConj_left_comm _ (Nest.HolesNRO (x.a.P + 8#64) x.a.prog)]
  refine entry_ent (sepConj_mono (holes_copy _ _) (Entails.refl _)) ?_
  simp only [sepConj_assoc]
  have hneed' : x.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have hsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 96) (by lia)
  have h88 : (s.regs.rsp.toBitVec - 88#64).toNat = s.regs.rsp.toBitVec.toNat - 88 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have h8 : x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 88#64).toNat := by lia
  rw [← hsp', frame88e (by lia), region40, memRegion_split_below h8,
    memRegion_eight (s.regs.rsp.toBitVec - 88#64 + 32#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine wpS_sepExists fun a4 => ?_
  simp only [KnotWords, LimitCell, FuelCell, TowerCell]
  rw [← h14, ← hdi]
  have hSw : WrOK s.regs.r14.toBitVec 4096 := h14 ▸ hka.1.1
  have hFrd' : RdOK s.regs.rdi.toBitVec 128 := hdi ▸ hFrd
  have hPrd : RdOK x.a.P 8 := hC.2
  obtain ⟨hbx0, hbp0, h120, h130, h140, h150⟩ := id hsaved
  xnormt
  xrunH hk
  ·
    xend
    simp only [← sepConj_assoc] at hm
    rw [out_eqK]
    exact ConLecheX86.F2.Prove.F11.ibKWC.out_end T ConLecheX86.Prove.Exit.GiveUp.exhausted h140 h150 hdf hkept (sat_any hm)
  have hrdi : (fw.getD 5 0#64 * 4#64 + 40#64).toNat = 40 + 4 * x.a.fr.ds.length := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, hw5]; simp only [BitVec.toNat_ofNat]; lia
  xcallHe ha with (⟨x.rb, x.rt, x.rl⟩ : AllocArgs) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [ibAllocC, callEntry_regs_r14, memRegion_zero, emp_sepConj]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 88#64).toNat % 16 = 0; rw [h88]; lia
  case hdf => exact hdf
  case hargs => exact hroom
  case hacc =>
    show IbRoomAcc (callEntry _ 0).noMem.regs.r14.toBitVec x.rt x.rl
    rw [F7.callEntry_r14]; exact h14 ▸ hra
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 88#64 - 8)
    have e0 : s.regs.rsp.toBitVec - 88#64 - 8 - BitVec.ofNat 64 0 - (s.regs.rsp.toBitVec - BitVec.ofNat 64 96) =
        0#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    exact ⟨hsr.within (by rw [e0]; simp), hsw.within (by rw [e0]; simp)⟩
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl ((out_eqK T nd x R ra t _).mpr (ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T (st := s') hg ?_ ?_ hkept ?_)))
    · rw [F7.callEntry_r14]; exact h140
    · rw [F7.callEntry_r15]; exact h150
    · simp only [← sepConj_assoc] at hm'
      exact sat_any hm'
  case hret =>
    intro s1 hres1
    have hrax1 : s1.regs.rax.toBitVec = x.rt := hres1.1
    simp only [ibAllocC, callEntry_regs_r14, callEntry_regs_rdi, memRegion_zero, emp_sepConj]
    simp only [sepConj_assoc]
    simp only [sepConj_pure_left_comm]
    refine wpS_pureL fun ⟨hle, _⟩ => ?_
    xnormt
    have hle' : 40 + 4 * x.a.fr.ds.length ≤ x.rl.toNat - x.rt.toNat := hrdi ▸ hle
    have hr8 := le_round8 (40 + 4 * x.a.fr.ds.length)
    have hal8 : (x.rl.toNat - x.rt.toNat) % 8 = 0 := by
      have := hroom.al_top; have := hroom.al_lim; have := hroom.le2; lia
    have hroom' : x.rt.toNat + round8 (40 + 4 * x.a.fr.ds.length) ≤ x.rl.toNat := by
      have := round8_le hle' hal8; have := hroom.le2; lia
    have hrl := x.rl.isLt
    rw [hrdi, cell_split x.rt _ (by lia), ← hrax1]
    have hwr : WrOK s1.regs.rax.toBitVec (x.rl.toNat - x.rt.toNat) := hrax1 ▸ hra.2.2.2
    xnormt
    xrunH hk
    xcut (.loop [] x.σ x.x x.φ fw dsw)
    · refine ⟨⟨?_, hdi, hrax1, rfl, ?_, h140, h150, by first | rfl | exact hdf, hkept⟩,
        ⟨mapM_take_zero _ _ _, Nat.zero_le _, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl,
          fun _ hh => by simp at hh⟩,
        ⟨by rw [← h140]; exact h14, by rw [← h150]; exact h15, ⟨s, hregs⟩,
          ⟨hlen, hw0, hw1, hw2, hw3, hw5, hw7, hhl, hw9, hw10, hFrd, hB.1, hB.2⟩, hφ, hlim,
          hsp' ▸ hneed', hroom, hroom', hrb.1, hrb.2, hka, hra, hnsacc, hsp' ▸ harea, hsp' ▸ hal,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
      · show s.regs.rsp.toBitVec - 88#64 = t.regs.rsp.toBitVec - 88#64
        rw [hsp']
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = x.a.cv.name
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hsi, Nat.mod_eq_of_lt hn32, Nat.mod_eq_of_lt (by lia)]
    · have hcl : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec) = BitVec.ofNat 64 x.a.closed := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hdx, Nat.mod_eq_of_lt hc32]
      have hnm : BitVec.setWidth 32 s.regs.rsi.toBitVec = BitVec.ofNat 32 x.a.cv.name := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hsi]
      rw [hcl, hnm] at hm
      simp only [LoopMem, CellMem, FrameOpen, fmap, List.map_nil, List.length_nil, Nat.mul_zero, Nat.sub_zero,
        ibList_nil', emp_sepConj, memRegion_zero, KnotWords,
        LimitCell, FuelCell, TowerCell, BitVec.add_zero]
      rw [Rfv.FvOwn.eq_1]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine sat_ex [0#64, x.a.C, x.a.P, w, a4] ?_
      simp only [sepConj_assoc]
      simp only [sepConj_pure_left_comm _ (List.length _ = 5 ∧ _)]
      have hfr : RdOK (t.regs.rsp.toBitVec - 88#64) 40 := by rw [← hsp']; xacc
      refine sat_pure ⟨rfl, rfl, hC.1, hfr⟩ ?_
      unfold ProgRO
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine sat_ex w ?_
      simp only [sepConj_assoc]
      simp only [sepConj_pure_left_comm _ (BitVec.toNat _ = _ ∧ _)]
      refine sat_pure hC ?_
      simp only [List.getD_cons_zero, List.getD_cons_succ, X86WP.Heap.pointsToWords64_cons,
        X86WP.Heap.pointsToWords64_nil, sepConj_emp]
      rw [words11 _ _ hlen, hw0, hw1, ← hsp', ← h130, ← h120, ← hbp0, ← hbx0, ← h14, ← hdi, ← hrax1,
        memRegion_split_below h8]
      xnormt
      xsep hm
    · rw [List.length_nil, Nat.sub_zero]; lia
end ConLecheX86.F2.Prove.F11.NestSt.CtorNf
