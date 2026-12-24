import ConLecheX86.F2.Prove.F11.Iota.PartsOfCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.PartsOfForms
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Iota.PartsOfEntry

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.PartsOf
open_if_ns ConLecheX86.Prove.F11.Iota.PartsOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.PartsOf

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Iota
open ConLecheX86.Prove.F11.G0 (cells32 IbOut StripOut LArgs bodyOr0)

variable [XHost] (T : TierI)

/-- The store's and the view's cells besides the arena. -/
def KRestP (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : KImg V) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    V.keptCells S B x.kept

theorem kcells_arena (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : KImg V) :
    KCells V S B x = (X86WP.Heap.pointsToWords32 B x.img.us) ∗ KRestP V S B x := by
  simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.Store.StoreCells2, KRestP, sepConj_assoc]

/-- A callee's give-up is the function's. -/
theorem po_hend {nd : Nat} {a : IArgs T PO} {R : SepProp} {ra : Int64} {t sc : MachineData} {F X : SepProp}
    {n : Nat} {C : Cuts (Cut T.V)}
    (h14 : sc.regs.r14 = t.regs.r14) (h15 : sc.regs.r15 = t.regs.r15) (hk : Kept t sc)
    (hF : SepProp.anyHeap ∗ F ⊢ R ∗ X) :
    ∀ (ra' a' : Int64) (s' : MachineData), ConLecheX86.Prove.Exit.GiveUpAt (callEntry sc ra').noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → Runs a' s' (C.Tgt ((iotaPartsOfC T nd).Outcome 0 a R ra t) n) := by
  intro ra' a' s' hg hm'
  exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg h14 h15 hk (ConLecheX86.Prove.F11.Iota.PartsOf.po_end hm' hF)))

set_option maxHeartbeats 40000000 in
theorem r_entry {k : Nat} (hk : XInfixAt PartsOfT.code k) (nd : Nat)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsp : (@ConLecheX86.F2.Prove.F11.G0.stripPisC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis"))
    (a : IArgs T PO) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 T nd a R ra t).Region ((iotaPartsOfC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp0, hsaved, hdf, hkept, hal16, hargs, hacc⟩ := hpre
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hr8, hnF, hIR, hmin, hlive, hb8, hbw⟩, hrep, hφ, hlim, hneed,
    hroom⟩, hrt0⟩ := id hargs
  obtain ⟨hka, hra, hxacc, harea⟩ := id hacc
  obtain ⟨⟨hR1, hR2, hR3⟩, hNPRE, hPRE, hNMIN, hMIN, hUS, hNPAR, hPAR⟩ := hIR
  have hneed' : a.lo.toNat + (80 + nd) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h72 : a.lo.toNat + 72 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ : StackAt 72 s.regs.rsp.toBitVec := harea.guard (by lia)
  have hrd944 : RdOK (s.regs.r14.toBitVec + 944#64) 8 := by rw [h14]; exact RdOK.of_wr hra.2.1
  have hwr944 : WrOK (s.regs.r14.toBitVec + 944#64) 8 := by rw [h14]; exact hra.2.1
  have hxacc' : RdOK a.a.base (8 * a.a.ws.length) := hxacc
  refine ConLecheX86.Prove.F11.Iota.PartsOf.ent_wp (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    (memRegion (s.regs.rsp.toBitVec - 72#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 64#64) 8 ∗
      (memRegion (s.regs.rsp.toBitVec - 56#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗
      (memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
      (memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
      (memRegion (s.regs.rsp.toBitVec - 8#64) 8))))))))) ∗
    (((s.regs.r14.toBitVec + 936#64) ↦₆₄ a.rb) ∗ ((s.regs.r14.toBitVec + 944#64) ↦₆₄ a.rt) ∗
      ((s.regs.r14.toBitVec + 952#64) ↦₆₄ a.rl) ∗
      memRegion a.rt (a.rl.toNat - a.rt.toNat)) ∗ (a.a.base ↦₆₄* a.a.ws) ∗
    ((KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
      memRegion a.lo ((s.regs.rsp.toBitVec - 72#64).toNat - a.lo.toNat)) ∗ R)) ?_ ?_
  · simp only [iotaPartsOfC, ibKW, ibWC, ibC, sigPO, IbRoom, emp_sepConj, sepConj_emp,
      memRegion_zero, BitVec.ofNat_eq_ofNat, BitVec.sub_zero]
    rw [← hsp0, ConLecheX86.Prove.F11.Iota.PartsOf.frame9 h72, h14]
    xent
  have hRlt : a.a.R + 56 ≤ 2 ^ 64 := by lia
  have hr8' : s.regs.r8.toBitVec = BitVec.ofNat 64 a.a.rl.nfields := by
    apply BitVec.eq_of_toNat_eq; rw [hr8, BitVec.toNat_ofNat]; lia
  have e72 : t.regs.rsp.toBitVec - 72#64 + 72#64 = t.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e64 : t.regs.rsp.toBitVec - 72#64 + 64#64 = t.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e56 : t.regs.rsp.toBitVec - 72#64 + 56#64 = t.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e48 : t.regs.rsp.toBitVec - 72#64 + 48#64 = t.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e40 : t.regs.rsp.toBitVec - 72#64 + 40#64 = t.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e80 : s.regs.rsp.toBitVec - 72#64 - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hl80t : a.lo.toNat + 8 ≤ (t.regs.rsp.toBitVec - 72#64).toNat := by
    rw [show (t.regs.rsp.toBitVec - 72#64).toNat = t.regs.rsp.toBitVec.toNat - 72 by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; rw [← hsp0]; lia]
    rw [← hsp0]; lia
  have e24 : (s.regs.rdi.toBitVec + 24#64 - a.a.base).toNat = a.a.R + 24 - a.a.base.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hdi]; lia
  have e16 : (s.regs.rdi.toBitVec + 16#64 - a.a.base).toNat = a.a.R + 16 - a.a.base.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hdi]; lia
  have e0 : (s.regs.rdi.toBitVec - a.a.base).toNat = a.a.R - a.a.base.toNat := by
    simp only [BitVec.toNat_sub, hdi]; lia
  have hwNMIN : (a.a.ws.getD ((s.regs.rdi.toBitVec + 24#64 - a.a.base).toNat / 8) 0#64).toNat =
      a.a.rr.minors.length := by rw [e24]; exact hNMIN
  have hwMIN : (a.a.ws.getD ((s.regs.rdi.toBitVec + 16#64 - a.a.base).toNat / 8) 0#64).toNat =
      segW a.a.base a.a.ws (a.a.R + 16) := by rw [e16]; rfl
  have hwPRE : (a.a.ws.getD ((s.regs.rdi.toBitVec - a.a.base).toNat / 8) 0#64).toNat =
      segW a.a.base a.a.ws a.a.R := by rw [e0]; rfl
  xstep 14
  ·
    rename_i hge
    xcut .none
    · refine ⟨⟨by show s.regs.rsp.toBitVec - 72#64 = _; rw [hsp0], hdf, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2,
        by rw [← hsp0]; exact hal16, s, hsp0, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, rfl, rfl, hargs, hacc⟩, po_none_i T ?_⟩
      intro hlt'
      have h2 : ¬ (s.regs.rcx.toBitVec.toNat <
          (a.a.ws.getD ((s.regs.rdi.toBitVec + 24#64 - a.a.base).toNat / 8) 0#64).toNat) := fun h => by
        rw [BitVec.ult_iff_toNat_lt.mpr h] at hge; cases hge
      lia
    · simp only [ConLecheX86.Prove.F11.Iota.PartsOf.FrameP, IbRoom, nFOf, e72, e64, e56, e48, e40]
      rw [h14, hr8'] at hm
      rw [← hsp0, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
      xsep hm
  · rename_i hlt
    have hi : a.a.i < a.a.rr.minors.length := by
      have := BitVec.ult_iff_toNat_lt.mp hlt
      lia
    obtain ⟨hMa1, hMa2, hMa3⟩ := hMIN.1 (List.ne_nil_of_length_pos (by lia))
    have hea : (a.a.ws.getD ((s.regs.rdi.toBitVec + 16#64 - a.a.base).toNat / 8) 0#64 + s.regs.rcx.toBitVec * 4#64 -
        a.a.base).toNat = segW a.a.base a.a.ws (a.a.R + 16) + 4 * a.a.i - a.a.base.toNat :=
      ea_idx4 hwMIN hcx hMa1 (by lia)
    have hrdM : RdOK (a.a.ws.getD ((s.regs.rdi.toBitVec + 16#64 - a.a.base).toNat / 8) 0#64 +
        s.regs.rcx.toBitVec * 4#64) 4 := RdOK.within hxacc' (by rw [hea]; lia)
    have hqm := hMIN.2 a.a.i hi
    have hq32 : a.a.rr.minors[a.a.i] < 2 ^ 32 := hqm ▸ segU32_lt _ _
    obtain ⟨hqP, hqr⟩ := hmin _ (List.getElem_mem hi)
    obtain ⟨hPa1, hPa2, hPa3⟩ := hPRE.1 (List.ne_nil_of_length_pos (by lia))
    xstep 1
    rw [rd32_eq (ws := a.a.ws) ?ho hqm, sw64_ofNat32 hq32]
    case ho => rw [hea]; lia
    have hea2 : (a.a.ws.getD ((s.regs.rdi.toBitVec - a.a.base).toNat / 8) 0#64 +
        BitVec.ofNat 64 a.a.rr.minors[a.a.i] * 4#64 - a.a.base).toNat =
        segW a.a.base a.a.ws a.a.R + 4 * a.a.rr.minors[a.a.i] - a.a.base.toNat :=
      ea_idx4 hwPRE (by rw [BitVec.toNat_ofNat]; lia) hPa1 (by lia)
    have hrdP : RdOK (a.a.ws.getD ((s.regs.rdi.toBitVec - a.a.base).toNat / 8) 0#64 +
        BitVec.ofNat 64 a.a.rr.minors[a.a.i] * 4#64) 4 := RdOK.within hxacc' (by rw [hea2]; lia)
    xrun hk
    have hp32 : a.a.rr.pre[a.a.rr.minors[a.a.i]] < 2 ^ 32 := hPRE.2 _ hqP ▸ segU32_lt _ _
    rw [rd32_eq (ws := a.a.ws) ?ho2 (hPRE.2 _ hqP), sw64_ofNat32 hp32]
    case ho2 => rw [hea2]; lia
    have hl80 : a.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 72#64).toNat := by
      rw [show (s.regs.rsp.toBitVec - 72#64).toNat = s.regs.rsp.toBitVec.toNat - 72 by
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia]
      lia
    have hqd : LiveE a.σ.store a.a.rr.pre[a.a.rr.minors[a.a.i]] := hlive _ (List.getElem_mem hqP)
    xcallHe hsp with (⟨a.σ, a.x.img, a.rb, a.rt, a.rl⟩ : ConLecheX86.F2.Prove.F11.G0.LArgs RState) (frame := F1)
    case hd => lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F11.G0.stripPisC, ConLecheX86.F2.Prove.F11.G0.stripListC, ConLecheX86.F2.Prove.F11.G0.LCells, ConLecheX86.F2.Prove.F11.G0.Arena, IbRoom, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64, BitVec.ofNat_eq_ofNat, BitVec.sub_zero, memRegion_zero, emp_sepConj]
      rw [kcells_arena, memRegion_split_below (n := 8) hl80, h15]
      xent
    case hal => show (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      refine ⟨?_, ?_, hroom⟩
      · rw [T.store_eq]; exact ⟨hrep.1.wf2, hrep.1.arena⟩
      · show ((@IndCtx.store RState T.I a.σ).viewE? (BitVec.ofNat 64 a.a.rr.pre[a.a.rr.minors[a.a.i]]).toNat).isSome
        rw [T.store_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hp32 (by decide))]; exact hqd
    case hacc =>
      refine ⟨?_, ?_⟩
      · show RdOK s.regs.r15.toBitVec (4 * a.x.img.us.length); rw [h15]; exact hka.1.2.1
      · show IbRoomAcc s.regs.r14.toBitVec a.rt a.rl; rw [h14]; exact hra
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 72#64 - 8)
      have := harea.below (n := 80) (by lia)
      rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 72#64 - 8 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
      exact this.guard (slack := 0) (by have := this.1; lia)
    case hend => exact po_hend T (by exact hsaved.2.2.2.2.1) (by exact hsaved.2.2.2.2.2) (by exact hkept) (by xent)
    case hret =>
      intro s1 hres1
      simp only [ConLecheX86.F2.Prove.F11.G0.stripPisC, ConLecheX86.F2.Prove.F11.G0.stripListC]
      refine ConLecheX86.Prove.F11.Iota.PartsOf.po_ex (fun r => ConLecheX86.Prove.F11.Iota.PartsOf.po_pure3 (fun hr => ?_))
      simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hr hres1
      obtain ⟨r', hr', hax, hdx'⟩ := hres1
      rw [hr8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hp32 (by decide))] at hr hr'
      have err : r' = r := by
        rw [hr] at hr'; cases hr'; rfl
      subst err
      obtain ⟨-, hfacts⟩ := strip_facts T hrep.1.wf hqd hr
      rcases r' with _ | ⟨tys, inner⟩
      ·
        have hax0 : s1.regs.rax.toBitVec.toNat = 0 := hax
        simp only [G0.StripOut]
        xrun hk
        · xcut .none
          · refine ⟨⟨by show s.regs.rsp.toBitVec - 72#64 = _; rw [hsp0], by first | rfl | exact hdf, hkept,
              hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, by rw [← hsp0]; exact hal16, s, hsp0, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, rfl, rfl, hargs, hacc⟩,
              po_none_strip T hi hqP hr⟩
          · simp only [ConLecheX86.Prove.F11.Iota.PartsOf.FrameP, IbRoom, nFOf, e72, e64, e56, e48, e40, kcells_arena]
            rw [memRegion_split_below (n := 8) hl80t]
            simp only [ConLecheX86.F2.Prove.F11.G0.Arena, IbRoom] at hm
            rw [h14, h15, hr8'] at hm
            rw [← hsp0, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, e80]
            xsep hm
        · rename_i hnz
          exfalso
          have h0 : s1.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hax0]; rfl)
          rw [h0] at hnz
          exact absurd hnz (by decide)
      · obtain ⟨hlen, hinl, htyl⟩ := hfacts tys inner rfl
        have hin1 : 1 ≤ inner := ConLecheX86.Prove.F11.G4.P2.LiveE.pos hrep.1.wf hinl
        have hin32 : inner < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hinl
        have hax1 : s1.regs.rax.toBitVec.toNat = inner := hax
        have hdx1 : s1.regs.rdx.toBitVec = a.rt := hdx' rfl
        simp only [G0.StripOut, G0.IbOut]
        refine ConLecheX86.Prove.F11.Iota.PartsOf.po_pure3b (fun hokG => ?_)
        have hok : IbRoomOK a.rb (a.rt + BitVec.ofNat 64 (round8 (4 * tys.length))) a.rl := hokG.toIbRoomOK
        have hnw : a.rt.toNat + round8 (4 * tys.length) ≤ a.rl.toNat := hokG.nowrap
        have hR8 : round8 (4 * tys.length) < 2 ^ 64 := by have := a.rl.isLt; lia
        have htop1 : (a.rt + BitVec.ofNat 64 (round8 (4 * tys.length))).toNat =
            a.rt.toNat + round8 (4 * tys.length) := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hR8]; have := a.rl.isLt; lia
        xrun hk
        ·
          rename_i hz
          exfalso
          have h0 : s1.regs.rax.toBitVec.toNat = 0 := by rw [hz]; rfl
          have h1 : inner = 0 := hax1.symm.trans h0
          subst h1
          exact absurd hin1 (by decide)
        xcallHe hal with (⟨a.rb, a.rt + BitVec.ofNat 64 (round8 (4 * tys.length)), a.rl⟩ : AllocArgs) (frame := F2)
        case hd => lia
        case hmem =>
          simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, BitVec.ofNat_eq_ofNat,
            BitVec.sub_zero, memRegion_zero, emp_sepConj]
          try rw [e80]
          xent
        case hal => show (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        case hdf => first | rfl | exact hdf
        case hargs => exact hok
        case hacc =>
          show IbRoomAcc s.regs.r14.toBitVec _ a.rl
          rw [h14]; exact ConLecheX86.Prove.F11.Iota.PartsOf.po_acc_mono hra (by rw [htop1]; lia) hok.le2
        case hstk =>
          show StackAt 0 (s.regs.rsp.toBitVec - 72#64 - 8)
          have := harea.below (n := 80) (by lia)
          rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 72#64 - 8 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
          exact this.guard (slack := 0) (by have := this.1; lia)
        case hend => exact po_hend T (by exact hsaved.2.2.2.2.1) (by exact hsaved.2.2.2.2.2) (by exact hkept) (by xent)
        case hret =>
          intro s2 hres2
          simp only [ibAllocC]
          refine ConLecheX86.Prove.F11.Iota.PartsOf.po_pure3 (fun hφ2 => ?_)
          simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hφ2 hres2
          have h728 : round8 72 = 72 := rfl
          obtain ⟨hok2, htop2⟩ := ConLecheX86.Prove.F11.Iota.PartsOf.room_up (n := round8 72) hok
            (by have h := hφ2.1; rw [show (72#64).toNat = 72 from rfl] at h; rw [h728]; exact h) rfl
          have hax2 : s2.regs.rax.toBitVec = a.rt + BitVec.ofNat 64 (round8 (4 * tys.length)) := hφ2.2
          xrun hk
          xcallHe hal with (⟨a.rb, a.rt + BitVec.ofNat 64 (round8 (4 * tys.length)) + BitVec.ofNat 64 (round8 72),
            a.rl⟩ : AllocArgs) (frame := F3)
          case hd => lia
          case hmem =>
            simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, BitVec.ofNat_eq_ofNat,
              BitVec.sub_zero, memRegion_zero, emp_sepConj]
            try rw [e80]
            xent
          case hal => show (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          case hdf => first | rfl | exact hdf
          case hargs => exact hok2
          case hacc =>
            show IbRoomAcc s.regs.r14.toBitVec _ a.rl
            rw [h14]; exact ConLecheX86.Prove.F11.Iota.PartsOf.po_acc_mono hra (by rw [htop2, htop1, h728]; lia) hok2.le2
          case hstk =>
            show StackAt 0 (s.regs.rsp.toBitVec - 72#64 - 8)
            have := harea.below (n := 80) (by lia)
            rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 72#64 - 8 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
            exact this.guard (slack := 0) (by have := this.1; lia)
          case hend => exact po_hend T (by exact hsaved.2.2.2.2.1) (by exact hsaved.2.2.2.2.2) (by exact hkept) (by xent)
          case hret =>
            intro s3 hres3
            simp only [ibAllocC]
            refine ConLecheX86.Prove.F11.Iota.PartsOf.po_pure3 (fun hφ3 => ?_)
            simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hφ3 hres3
            have hax2n : s2.regs.rax.toBitVec.toNat =
                (a.rt + BitVec.ofNat 64 (round8 (4 * tys.length))).toNat := by rw [hax2]
            have h4n : (s.regs.r8.toBitVec * 4#64).toNat = 4 * tys.length := by
              rw [BitVec.toNat_mul, hr8, BitVec.toNat_ofNat, hlen]; lia
            have hax3 : s3.regs.rax.toBitVec =
                a.rt + BitVec.ofNat 64 (round8 (4 * tys.length)) + BitVec.ofNat 64 (round8 72) := hφ3.2
            obtain ⟨hok3, htop3⟩ := ConLecheX86.Prove.F11.Iota.PartsOf.room_up (n := round8 (4 * tys.length)) hok2
              (ConLecheX86.Prove.F11.Iota.PartsOf.round8_le (by have h := hφ3.1; rw [h4n] at h; exact h)
                (by have := hok2.al_top; have := hok2.al_lim; have := hok2.le2; lia)) (round8_mod _)
            have hqD : a.a.rr.minors.getD a.a.i 0 = a.a.rr.minors[a.a.i] := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
            have hpD : a.a.rr.pre.getD a.a.rr.minors[a.a.i] 0 = a.a.rr.pre[a.a.rr.minors[a.a.i]] := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hqP, Option.getD_some]
            have hamt : s.regs.rsi.toBitVec - BitVec.ofNat 64 a.a.rr.minors[a.a.i] =
                BitVec.ofNat 64 (amtOf a) := by
              have := s.regs.rsi.toBitVec.isLt
              apply BitVec.eq_of_toNat_eq
              simp only [amtOf, qOf, hqD, BitVec.toNat_sub, BitVec.toNat_ofNat, hsi]
              lia
            have hax1' : s1.regs.rax.toBitVec = BitVec.ofNat 64 inner := by
              apply BitVec.eq_of_toNat_eq
              rw [hax1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hin32 (by decide))]
            have hP0 : P0 a = a.rt + BitVec.ofNat 64 (round8 (4 * tys.length)) := by simp only [P0, nFOf, hlen]
            have hFD0 : FD0 a = a.rt + BitVec.ofNat 64 (round8 (4 * tys.length)) + BitVec.ofNat 64 (round8 72) := by
              simp only [FD0, P0, nFOf, hlen]; rfl
            have hrtF : rtF a = a.rt + BitVec.ofNat 64 (round8 (4 * tys.length)) + BitVec.ofNat 64 (round8 72) +
                BitVec.ofNat 64 (round8 (4 * tys.length)) := by
              simp only [rtF, FD0, P0, nFOf, hlen]; rfl
            have hwr : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hra.2.2.2
            have h72n : (72#64).toNat = 72 := rfl
            have hφ21 := hφ2.1
            xrun hk
            xcut (.fd tys inner 0 [] a.σ a.x a.φ)
            case meas => simp only [nFOf]; lia
            case pre =>
              refine ⟨⟨by show s.regs.rsp.toBitVec - 72#64 = _; rw [hsp0], by first | rfl | exact hdf, hkept,
                hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, by rw [← hsp0]; exact hal16, s, hsp0, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, rfl, rfl, hargs, hacc⟩,
                ⟨hi, by show a.a.rr.minors.getD a.a.i 0 < _; rw [hqD]; exact hqP, ?_, hlen, hinl, htyl⟩,
                ?_, ?_, Nat.zero_le _, rfl, DoneFd.start T _ _ _,
                ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, hka⟩, ?_, ?_, by simp⟩
              · show @stripPis RState T.I a.a.rl.nfields (a.a.rr.pre.getD (a.a.rr.minors.getD a.a.i 0) 0) a.σ = _
                rw [hqD, hpD]; exact hr
              · rw [hP0]; exact hax2
              · trivial
              · rw [hrtF]; exact hok3
              · simp only [nFOf, ← hlen]
                have := hok3.le2
                rw [htop3, htop2, htop1, h728] at this
                lia
            case mem =>
              have e0n : (s2.regs.rax.toBitVec - (a.rt + BitVec.ofNat 64 (round8 (4 * tys.length)))).toNat = 0 := by
                rw [hax2, BitVec.sub_self]; rfl
              have hr8t : s.regs.r8.toBitVec = BitVec.ofNat 64 tys.length := by rw [hr8', hlen]
              simp only [ConLecheX86.Prove.F11.Iota.PartsOf.FrameP, RoomFd, RoomS, IbRoom, P0, FD0, rtF, nFOf, ← hlen, e72, e64, e56, e48, e40,
                kcells_arena, ConLecheX86.Prove.F11.Iota.PartsOf.po_cells_nil, List.length_nil, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero, emp_sepConj]
              rw [memRegion_split_below (n := 8) hl80t]
              rw [e0n, h4n] at hm
              rw [hax2, hax3, hr8t, h14, h15, hamt, hdx1, hax1'] at hm
              have h56 : (72 : Nat) - 8 - 8 = 56 := rfl
              simp only [ConLecheX86.F2.Prove.F11.G0.Arena, IbRoom, memRegion_zero, emp_sepConj, Nat.sub_zero, h728] at hm
              simp only [h56] at hm
              rw [← hsp0, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, e80]
              xsep hm

end ConLecheX86.F2.Prove.F11.Iota.PartsOf
