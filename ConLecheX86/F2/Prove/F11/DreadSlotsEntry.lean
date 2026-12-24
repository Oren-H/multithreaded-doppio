import ConLecheX86.F2.Prove.F11.DreadSlotsCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.ClassOfMotiveVar
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor
import ConLecheX86.F2.Prove.F11.Code.IbClassReadSlots
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DreadSlotsEntry

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s ihWords SlotFits)

namespace ConLecheX86.F2.Prove.F11.Dread.SlotsProof
open_if_ns ConLecheX86.Prove.F11.Dread.SlotsProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread

open_if_ns ConLecheX86.Prove.F11.Dread.SlotsModel
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dread
open ConLecheX86.F2.Prove.F11.Code.IbClassReadSlots (code)

set_option linter.unusedVariables false

variable (T : TierI) [XHost]

theorem pre_eq (nd : Nat) (a : IArgs T SlotsArgs) (t : MachineData) :
    (slotsC T nd).pre a t.noMem = (KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
      IbRoom a.S a.rb a.rt a.rl ∗ ((a.a.pa ↦₆₄ᵣ* a.a.hdr) ∗ (shMembers a.a.hdr ↦₆₄ᵣ* a.a.mws)) ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) :=
  rfl

set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) {nd : Nat} (hnd : 144 ≤ nd)
    (ha : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T SlotsArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T nd a R ra t).Region ((slotsC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, -⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hlive, hn32, hhdr, hshk, hshnp, hms, hnpn⟩, hrep, hφ, hlim, hneed, hroom⟩ :=
    id hargs
  obtain ⟨hka, hra, ⟨hxa1, hxa2⟩, harea⟩ := id hacc
  have hsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hneed' : a.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 144) (by lia)
  rw [pre_eq, ← hsp']
  refine ConLecheX86.Prove.F11.Dread.SlotsProof.wpS_ent (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (ConLecheX86.Prove.F11.Dread.SlotsProof.frame_vars (r := s.regs.rsp.toBitVec) (by lia)))))))) ?_
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine ConLecheX86.Prove.F11.Dread.SlotsProof.wpS_sepExists fun g => ?_
  simp only [IbRoom]
  rw [← h14, ← hdi]
  have hw944 : WrOK (s.regs.r14.toBitVec + 944#64) 8 := h14 ▸ hra.2.1
  have hrd : RdOK s.regs.rdi.toBitVec (8 * a.a.hdr.length) := hdi ▸ hxa1
  have hhl : a.a.hdr.length = 9 := hhdr
  xnormt
  xrun hk
  have h8 : a.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 136#64).toNat := by
    rw [show (s.regs.rsp.toBitVec - 136#64).toNat = s.regs.rsp.toBitVec.toNat - 136 by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia]
    lia
  have hsaved' := hsaved
  obtain ⟨hbx0, hbp0, h120, h130, h140, h150⟩ := hsaved'
  xcallHe ha with (⟨a.rb, a.rt, a.rl⟩ : AllocArgs) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [ibAllocC, ConLecheX86.Prove.F11.Dread.SlotsProof.callEntry_regs_r14, memRegion_zero, emp_sepConj, IbRoom]
    rw [memRegion_split_below (n := 8) h8]
    xnormt
    xent
  case hal =>
    show (s.regs.rsp.toBitVec - 136#64).toNat % 16 = 0
    rw [show (s.regs.rsp.toBitVec - 136#64).toNat = s.regs.rsp.toBitVec.toNat - 136 by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia]
    lia
  case hdf => exact hdf
  case hargs => exact hroom
  case hacc =>
    show IbRoomAcc (callEntry _ 0).noMem.regs.r14.toBitVec a.rt a.rl
    rw [F7.callEntry_r14]; exact h14 ▸ hra
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 136#64 - 8)
    have e0 : s.regs.rsp.toBitVec - 136#64 - 8 - BitVec.ofNat 64 0 - (s.regs.rsp.toBitVec - 144#64) =
        0#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    exact ⟨hsr.within (by rw [e0]; simp), hsw.within (by rw [e0]; simp)⟩
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h140
    · rw [F7.callEntry_r15]; exact h150
    · exact ConLecheX86.Prove.F11.Dread.SlotsProof.sl_end hm' (by xent)
  case hret =>
    intro s1 hres1
    have hrax1 : s1.regs.rax.toBitVec = a.rt := hres1.1
    simp only [ibAllocC, ConLecheX86.Prove.F11.Dread.SlotsProof.callEntry_regs_r14, ConLecheX86.Prove.F11.Dread.SlotsProof.callEntry_regs_rdi, memRegion_zero, emp_sepConj]
    simp only [sepConj_assoc]
    simp only [sepConj_pure_left_comm]
    refine ConLecheX86.Prove.F11.Dread.SlotsProof.wpS_pureL fun ⟨hle, _⟩ => ?_
    simp only [IbRoom]
    xnormt
    xrun hk
    have hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 a.a.n := by
      apply BitVec.eq_of_toNat_eq; rw [hsi, BitVec.toNat_ofNat]; lia
    have e24 : ((s.regs.rsi.toBitVec + s.regs.rsi.toBitVec * 2#64) <<< 3).toNat = 24 * a.a.n := by
      rw [hrsi]; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
        Nat.shiftLeft_eq]; lia
    have e4 : (s.regs.rsi.toBitVec <<< 2).toNat = 4 * a.a.n := by
      rw [hrsi]; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; lia
    have r24 : round8 (24 * a.a.n) = 24 * a.a.n := by unfold round8; lia
    have hle1 : 24 * a.a.n ≤ a.rl.toNat - a.rt.toNat := by rw [← e24]; exact hle
    have hA1 : (a.rt + BitVec.ofNat 64 (24 * a.a.n)).toNat = a.rt.toNat + 24 * a.a.n := by
      have := hroom.le2; have := a.rl.isLt; exact ConLecheX86.Prove.F11.Dread.SlotsProof.ofNat_toNat_add (by lia)
    xcallHe ha with (⟨a.rb, a.rt + BitVec.ofNat 64 (round8 ((s.regs.rsi.toBitVec + s.regs.rsi.toBitVec * 2#64) <<< 3).toNat),
      a.rl⟩ : AllocArgs) (frame := F2)
    case hd => decide
    case hmem =>
      simp only [ibAllocC, ConLecheX86.Prove.F11.Dread.SlotsProof.callEntry_regs_r14, memRegion_zero, emp_sepConj, IbRoom]
      xnormt
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 136#64).toNat % 16 = 0
      rw [show (s.regs.rsp.toBitVec - 136#64).toNat = s.regs.rsp.toBitVec.toNat - 136 by
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia]
      lia
    case hdf => rfl
    case hargs =>
      show IbRoomOK a.rb (a.rt + BitVec.ofNat 64 (round8 ((s.regs.rsi.toBitVec + s.regs.rsi.toBitVec * 2#64) <<< 3).toNat))
        a.rl
      rw [e24, r24]
      refine ⟨?_, ?_, ?_, hroom.al_lim⟩ <;> rw [hA1]
      · have := hroom.le1; lia
      · have := hroom.le2; lia
      · have := hroom.al_top; lia
    case hacc =>
      show IbRoomAcc (callEntry _ 0).noMem.regs.r14.toBitVec
        (a.rt + BitVec.ofNat 64 (round8 ((s.regs.rsi.toBitVec + s.regs.rsi.toBitVec * 2#64) <<< 3).toNat)) a.rl
      rw [F7.callEntry_r14, e24, r24]
      exact ConLecheX86.Prove.F11.Dread.SlotsProof.racc_mono (h14 ▸ hra) (by rw [hA1]; lia) (by rw [hA1]; have := hroom.le2; lia)
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 136#64 - 8)
      have e0 : s.regs.rsp.toBitVec - 136#64 - 8 - BitVec.ofNat 64 0 - (s.regs.rsp.toBitVec - 144#64) =
          0#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      exact ⟨hsr.within (by rw [e0]; simp), hsw.within (by rw [e0]; simp)⟩
    case hend =>
      intro ra' a' s' hg hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h140
      · rw [F7.callEntry_r15]; exact h150
      · exact ConLecheX86.Prove.F11.Dread.SlotsProof.sl_end hm' (by xent)
    case hret =>
      intro s2 hres2
      have hrax2 : s2.regs.rax.toBitVec =
          a.rt + BitVec.ofNat 64 (round8 ((s.regs.rsi.toBitVec + s.regs.rsi.toBitVec * 2#64) <<< 3).toNat) :=
        hres2.1
      simp only [ibAllocC, ConLecheX86.Prove.F11.Dread.SlotsProof.callEntry_regs_r14, ConLecheX86.Prove.F11.Dread.SlotsProof.callEntry_regs_rdi, memRegion_zero, emp_sepConj]
      simp only [sepConj_assoc]
      simp only [sepConj_pure_left_comm]
      refine ConLecheX86.Prove.F11.Dread.SlotsProof.wpS_pureL fun ⟨hle2, _⟩ => ?_
      simp only [IbRoom]
      xnormt
      xrun hk
      rw [e24] at hle hle2
      rw [r24, e4] at hle2
      have hrl := a.rl.isLt
      have hrtl := hroom.le2
      have hA : (a.rt + BitVec.ofNat 64 (24 * a.a.n)).toNat = a.rt.toNat + 24 * a.a.n :=
        ConLecheX86.Prove.F11.Dread.SlotsProof.ofNat_toNat_add (by lia)
      rw [hA] at hle2
      have hal8 : (a.rl.toNat - (a.rt.toNat + 24 * a.a.n)) % 8 = 0 := by
        have := hroom.al_top; have := hroom.al_lim; lia
      have hroom2 : a.rt.toNat + 24 * a.a.n + round8 (4 * a.a.n) ≤ a.rl.toNat := by
        have := ConLecheX86.Prove.F11.Dread.SlotsProof.round8_le hle2 hal8; lia
      have hr8 := ConLecheX86.Prove.F11.Dread.SlotsProof.le_round8 (4 * a.a.n)
      have hT : (a.rt + BitVec.ofNat 64 (24 * a.a.n) + BitVec.ofNat 64 (round8 (4 * a.a.n))).toNat =
          a.rt.toNat + 24 * a.a.n + round8 (4 * a.a.n) := by
        rw [ConLecheX86.Prove.F11.Dread.SlotsProof.ofNat_toNat_add (by lia), hA]
      have hnP : BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64 >>> 32)) =
          BitVec.ofNat 64 a.a.p.nP := by
        apply BitVec.eq_of_toNat_eq
        have h1 : (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64 >>> 32)).toNat = a.a.p.nP := hshnp
        rw [BitVec.toNat_setWidth, h1, BitVec.toNat_ofNat]
      obtain ⟨-, -, -, -, he32⟩ := sl_live hrep.1 hlive
      have hroomT : IbRoomOK a.rb (a.rt + BitVec.ofNat 64 (24 * a.a.n) + BitVec.ofNat 64 (round8 (4 * a.a.n))) a.rl := by
        refine ⟨?_, ?_, ?_, hroom.al_lim⟩ <;> rw [hT]
        · have := hroom.le1; lia
        · lia
        · have := hroom.al_top; have := ConLecheX86.Prove.F11.Dread.SlotsProof.round8_mod (4 * a.a.n); lia
      xcut (.loop ⟨0, [], [], a.σ, a.x, a.φ,
        a.rt + BitVec.ofNat 64 (24 * a.a.n) + BitVec.ofNat 64 (round8 (4 * a.a.n)), a.a.e⟩ g)
      · refine ⟨⟨?_, rfl, hkept, h140, h150, rfl, rfl, ?_⟩, ?_, ⟨rfl, rfl, hrep, IGeom.refl' T a.x, hka,
          Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, hroomT, by dsimp only; lia⟩, ⟨by rw [← h140]; exact h14,
          by rw [← h150]; exact h15,
          hhdr, hshk, hshnp, hms, hn32, hnpn, hφ, hlim, hsp' ▸ hneed', hroom, hroom2, hra, hxa1, hxa2,
          hsp' ▸ harea, hsp' ▸ hal⟩, Nat.zero_le _, @ConLecheX86.F2.Prove.F11.Dread.SlotsModel.inv_zero RState T.I _ _ _ _ _ _, hlive⟩
        · show s.regs.rsp.toBitVec - 136#64 = t.regs.rsp.toBitVec - 136#64
          rw [hsp']
        · show s1.regs.rax.toBitVec = a.rt + BitVec.ofNat 64 (24 * 0)
          simp [hrax1]
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat = a.a.e
          exact ConLecheX86.Prove.F11.Dread.SlotsProof.sl_zext32 hdx he32
      · rw [e24, r24, e4] at hm
        rw [e24, r24] at hrax2
        rw [hrax1, hrax2, hnP, hrsi] at hm
        simp only [MemI]
        refine SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_left (ConLecheX86.Prove.F11.Dread.SlotsProof.roomS_init _ _ _))))) ?_
        simp only [Fr, ConLecheX86.Prove.F11.Dread.SlotsProof.Vars, Core, IbRoom, sA, sM]
        rw [← hsp', ← h14, ← hdi, ← hbx0, ← hbp0, ← h120, ← h130, memRegion_split_below (n := 8) h8]
        xnormt
        xsep hm
      · simp only [ConLecheX86.Prove.F11.Dread.SlotsProof.wK, ConLecheX86.Prove.F11.Dread.SlotsProof.wW]; lia

end ConLecheX86.F2.Prove.F11.Dread.SlotsProof
