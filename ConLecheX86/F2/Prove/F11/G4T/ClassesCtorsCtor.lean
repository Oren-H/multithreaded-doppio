import ConLecheX86.Prove.F11.G4T.ClassesCtorsLemmas
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsCuts
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import ConLecheX86.Pilot.WordArrays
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
import ConLecheX86.Prove.F11.G4T.ClassesCtorsCtor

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
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO)

section
variable [XHost]

end

/-! ## Class `c` done: the cells closed, the CCTL among the records -/

/-- **The room at class `c`'s end**: `CtorRoom` with every CCT written is CTORS (`CTORS[c] = L`) and one `RoomRecs`
with the CCTL among the records, beside any `P`. -/
theorem ctor_room_done [XHost] (T : TierI) (a : IArgs T Cc) (G : Gc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) {e : BitVec 64}
    (hl : J.lw.length = 1 + 3 * J.M.ctors.length)
    (h1 : (a.rt + BitVec.ofNat 64 (8 * a.a.ms.length)).toNat ≤ J.L.toNat)
    (h2 : J.L.toNat + 8 + 24 * J.M.ctors.length ≤ e.toNat) (P : SepProp) :
    CtorRoom T a G J e ∗ P ⊢ (ConLecheX86.Prove.F11.G4T.ClassesCtors.CtorsPart a.rt a.a.ms.length (G.cw ++ [J.L]) ∗
      RoomRecs (a.rt + BitVec.ofNat 64 (8 * a.a.ms.length)) e (G.rs ++ (J.L, J.lw) :: J.rs2)) ∗ P := by
  apply sepConj_mono_left
  unfold CtorRoom
  apply sepConj_mono_right
  exact ConLecheX86.Prove.F11.G4T.ClassesCtors.ctor_room_join hl h1 h2

/-- **Inside class `c`, every record before its CCTL ends at or below `L`** (`CtorRoom`'s `RoomRecs … L G.rs`). -/
theorem ctor_mem_rs_le [XHost] (T : TierI) {a : IArgs T Cc} {R : SepProp} {ra : Int64} {t : MachineData} {G : Gc T}
    {J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj} {b : BitVec 64} {m : Mem 64} (hm : SepProp.Satisfies (CtorMem T a R ra t G J b) m) :
    ∀ r ∈ G.rs, r.1.toNat + 8 * r.2.length ≤ J.L.toNat := by
  obtain ⟨h, hh, -⟩ := hm
  unfold CtorMem at hh
  obtain ⟨h, hh⟩ := ConLecheX86.Prove.F11.G4T.ClassesCtors.ctor_holds_right hh
  obtain ⟨h, hh⟩ := ConLecheX86.Prove.F11.G4T.ClassesCtors.ctor_holds_right hh
  obtain ⟨h, hh⟩ := ConLecheX86.Prove.F11.G4T.ClassesCtors.ctor_holds_right hh
  obtain ⟨h, hh⟩ := ConLecheX86.Prove.F11.G4T.ClassesCtors.ctor_holds_right hh
  obtain ⟨h, hh⟩ := ConLecheX86.Prove.F11.G4T.ClassesCtors.ctor_holds_right hh
  obtain ⟨h, hh⟩ := ConLecheX86.Prove.F11.G4T.ClassesCtors.ctor_holds_right hh
  obtain ⟨h, hh⟩ := ConLecheX86.Prove.F11.G4T.ClassesCtors.ctor_holds_left hh
  unfold CtorRoom at hh
  obtain ⟨h, hh⟩ := ConLecheX86.Prove.F11.G4T.ClassesCtors.ctor_holds_right hh
  obtain ⟨h, hh⟩ := ConLecheX86.Prove.F11.G4T.ClassesCtors.ctor_holds_left hh
  exact roomRecs_holds_le hh

/-! ## The region -/

variable [XHost] (T : TierI)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem ctor_region {k : Nat} (hk : XInfixAt code k) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) (hnd : 160 ≤ nd)
    (halloc : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) : CtorRegion T L nd := by
  intro a R ra t G J
  xenter hk
  obtain ⟨⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩,
    ⟨⟨hcn, hMc, hdone, hpart, hys, hrc, hrtL, hbx, h12, hbp, h13, hlive⟩, hcm, hLrt⟩⟩ := hpre
  have hLnew : J.L ∉ G.cw := hdone.not_mem (ctor_mem_rs_le T hmem)
  simp only [CtorMem] at hmem ⊢
  rw [cells_open_eq hMc]
  refine ctor_wpS_sat_ex (by
    conv => lhs; simp only [sepExists_sepConj, sepConj_sepExists]
    exact entails_refl _) (fun tm => ?_)
  refine ctor_wpS_sat_ex (by
    conv => lhs; simp only [sepExists_sepConj, sepConj_sepExists]
    exact entails_refl _) (fun as => ?_)
  simp only [CcCellsOpen]
  refine ctor_wpS_sat_pure (φ := as.length = J.M.nfs.length ∧ RdOK (tmNfs tm) (8 * as.length)) (by
    conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm (φ := as.length = J.M.nfs.length ∧
      RdOK (tmNfs tm) (8 * as.length))]
    exact entails_refl _) (fun hp3 => ?_)
  refine ctor_wpS_sat_pure (φ := TmOK J.M tm ∧ RdOK (a.a.msa + BitVec.ofNat 64 (64 * G.cw.length)) 64) (by
    conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm (φ := TmOK J.M tm ∧
      RdOK (a.a.msa + BitVec.ofNat 64 (64 * G.cw.length)) 64)]
    exact entails_refl _) (fun hp2 => ?_)
  refine ctor_wpS_sat_pure (φ := RdOK a.a.rda 16 ∧ RdOK a.a.SA (24 * a.a.rd.slots.length)) (by
    conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm (φ := RdOK a.a.rda 16 ∧
      RdOK a.a.SA (24 * a.a.rd.slots.length))]
    exact entails_refl _) (fun hp1 => ?_)
  have html : tm.length = 8 := hp2.1.len
  have hrd12 : RdOK s.regs.r12.toBitVec 64 := by rw [h12]; exact hp2.2
  obtain ⟨hka0, hra0, -, harea⟩ := id hacc
  obtain ⟨⟨-, -, -, -, -, -, hneed, -⟩, -⟩ := id hargs
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := by
    have := hneed; rw [hs0] at this; exact this
  rw [hs0] at harea
  have hr0 := s.regs.rsp.toBitVec.isLt
  have hts : (t.regs.rsp.toBitVec).toNat = s.regs.rsp.toBitVec.toNat + 152 := by
    rw [htsp, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := t.regs.rsp.toBitVec.isLt
    have e := congrArg BitVec.toNat htsp
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at e
    lia
  have hsS : StackAt 152 t.regs.rsp.toBitVec := harea.guard (slack := 152) (by lia)
  have hts' : t.regs.rsp.toBitVec - BitVec.ofNat 64 152 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := hsS
  rw [hts'] at hsr hsw
  have hnc : (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 7 0#64 >>> 0))).toNat = J.M.ctors.length := by
    have := hp2.1.nctors
    simp only [TmNCtors, lo32] at this
    rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)),
      this]
  rw [← h12, ctor_slots_split]
  simp only [FrameC, Slots0, CcKnot]
  xrun hk
  ·
    have hne : (s.regs.rbp.toBitVec == BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 7 0#64 >>> 0))) = false := by
      assumption
    have hlo' : s.regs.rsp.toBitVec - BitVec.ofNat 64 (s.regs.rsp.toBitVec.toNat - a.lo.toNat) = a.lo := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    obtain ⟨-, -, -, -, -, -, hrtg, hroomg, -⟩ := id hrc
    have hjn : J.ys.length < J.M.ctors.length := by
      have h1 := beq_eq_false_iff_ne.1 hne
      have h2 : J.ys.length ≠ J.M.ctors.length := fun h => h1 (BitVec.eq_of_toNat_eq (by rw [hbp, hnc, h]))
      lia
    have hnf : (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 7 0#64 >>> 32))).toNat = J.M.nfs.length := by
      have := hp2.1.nnfs
      simp only [TmNNfs, hi32] at this
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), this]
    have hnf32 : J.M.nfs.length < 2 ^ 32 := by
      rw [← hnf, BitVec.toNat_setWidth]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _)
    have hv : (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 7 0#64 >>> 32)) * 8#64 + 8#64).toNat =
        8 + 8 * J.M.nfs.length := by
      rw [BitVec.toNat_add, BitVec.toNat_mul, hnf]; simp only [BitVec.toNat_ofNat]; lia
    xcallRe halloc with (⟨a.rb, G.g.rt, a.rl⟩ : AllocArgs)
    case room => exact s.regs.rsp.toBitVec.toNat - a.lo.toNat
    case hroom => lia
    case hD => lia
    case hmem =>
      simp only [Reg64s.get64, ibAllocC, ctor_callEntry_r14', h14, hS]
      rw [hlo']
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => exact hdf
    case hargs => exact hroomg
    case hacc =>
      show IbRoomAcc _ _ _
      simp only [ctor_callEntry_r14', h14, hS]
      exact ctor_roomAcc_mono hra0 hrtg hroomg.le2
    case hstk =>
      have := (harea.below (n := 160) (by lia)).guard (slack := 0) (by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
      simp only [Reg64s.get64]
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 160 = s.regs.rsp.toBitVec - 8 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    case hend =>
      intro ra' a' s' hg hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg ?_ ?_ hkept ?_))
      · rw [ctor_callEntry_r14]; exact h14
      · rw [ctor_callEntry_r15]; exact h15
      · exact ctor_end_any hm' (by xent)
    case hret =>
      intro s' hres
      obtain ⟨hrax, -⟩ := hres
      have hrax' : s'.regs.rax.toBitVec = G.g.rt := hrax
      refine ctor_wpS_sat_pure (by
        conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
        exact entails_refl _) (fun hal1 => ?_)
      simp only [Reg64s.get64, ctor_callEntry_rdi, ctor_callEntry_rdi', ctor_callEntry_r14, ctor_callEntry_r14',
        MachineData.noMem] at hal1 ⊢
      simp only [hv, ctor_round8, h14, hS, hlo'] at hal1 ⊢
      obtain ⟨hroom8, hrt8⟩ := ctor_roomOK_alloc hroomg hal1.1 (by lia)
      refine ctor_wpS_sat_ex (by
        conv => lhs; simp only [CsRO, sepExists_sepConj, sepConj_sepExists]
        exact entails_refl _) (fun cw => ?_)
      refine ctor_wpS_sat_pure (φ := CsRep J.M.ctors cw ∧ CsLps (LocOf a.a.E J.M) J.M.ctors cw ∧
          RdOK (tmCtors tm) (8 * cw.length)) (by
        conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm (φ := CsRep J.M.ctors cw ∧
          CsLps (LocOf a.a.E J.M) J.M.ctors cw ∧ RdOK (tmCtors tm) (8 * cw.length))]
        exact entails_refl _) (fun hcs => ?_)
      have hcwl : cw.length = 3 * J.M.ctors.length := hcs.1.1
      have h3j : 3 * s.regs.rbp.toBitVec.toNat < cw.length := by rw [hbp, hcwl]; lia
      rw [ctor_cs_split (tmCtors tm) s.regs.rbp.toBitVec cw h3j]
      have hrdcs : RdOK (tmCtors tm + s.regs.rbp.toBitVec * 24#64) 8 := by
        have := hcs.2.2.sub (24 * J.ys.length) 8 (by lia)
        rwa [show BitVec.ofNat 64 (24 * J.ys.length) = s.regs.rbp.toBitVec * 24#64 by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, hbp]; simp only [BitVec.toNat_ofNat]; lia] at this
      xrun hk
      xcut (.filt { G with g := { G.g with rt := G.g.rt + BitVec.ofNat 64 (8 + 8 * J.M.nfs.length) } } J
        ⟨J.M.ctors[J.ys.length]'hjn, tm, as, G.g.rt, [], 0⟩)
      ·
        obtain ⟨hr1, hr2, hr3, hr4, hr5, hr4_pk, -, -, hr8⟩ := hrc
        have hname : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD (3 * s.regs.rbp.toBitVec.toNat) 0#64))).toNat =
            (J.M.ctors[J.ys.length]'hjn).1.name := by
          have := (hcs.1.2 J.ys.length hjn).1
          simp only [csName, lo32] at this
          rw [hbp, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), this]
        refine ⟨⟨htsp, rfl, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩,
          ⟨hcn, hMc, hdone, hpart, hys, ⟨hr1, hr2, hr3, hr4, hr5, hr4_pk, by rw [hrt8]; lia, hroom8, hr8⟩, hrtL, hbx, h12, hbp,
            h13, hlive⟩, hcm, ⟨hjn, List.getElem?_eq_getElem hjn, hp2.1, hp3.1, hLrt, by dsimp only; rw [hrt8]; lia⟩, Nat.zero_le _,
          ?_, ?_, rfl, hrax', hname, rfl, rfl⟩
        · show tm.getD 5 0#64 = tm.getD 5 0#64 + BitVec.ofNat 64 (8 * 0)
          simp
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 7 0#64 >>> 32))).toNat = J.M.nfs.length - 0
          rw [hnf, Nat.sub_zero]
      ·
        rw [h12, hrax'] at hm
        have hm2 := SepProp.Satisfies.mono (ctor_cs_close h3j hcs _) (SepProp.Satisfies.mono (by xent) hm)
        have h24j : BitVec.ofNat 64 (24 * J.ys.length) = s.regs.rbp.toBitVec * 24#64 := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, hbp]; simp only [BitVec.toNat_ofNat]; lia
        have hcr : CtorRoom T a { G with g := { G.g with rt := G.g.rt + BitVec.ofNat 64 (8 + 8 * J.M.nfs.length) } } J
            G.g.rt = CtorRoom T a G J G.g.rt := rfl
        simp only [FiltMem, FrameC, Slots0, CcKnot, CcCellsOpen, EsList, List.length_nil, Nat.mul_zero, Nat.sub_zero,
          pointsToWords64_nil, emp_sepConj, BitVec.add_zero, h24j, hcr]
        simp only [sepConj_assoc, sepConj_pure_left_comm (φ := RdOK a.a.rda 16 ∧
          RdOK a.a.SA (24 * a.a.rd.slots.length))]
        refine ctor_sat_pure_intro hp1 ?_
        simp only [sepConj_assoc, sepConj_pure_left_comm (φ := TmOK J.M tm ∧
          RdOK (a.a.msa + BitVec.ofNat 64 (64 * G.cw.length)) 64)]
        refine ctor_sat_pure_intro hp2 ?_
        simp only [sepConj_assoc, sepConj_pure_left_comm (φ := as.length = J.M.nfs.length ∧
          RdOK (tmNfs tm) (8 * as.length))]
        refine ctor_sat_pure_intro hp3 ?_
        xsep hm2
      ·
        show measIn T a G J + 2 * (J.M.nfs.length - 0) + 2 < measIn T a G J + 549755813888
        lia
  ·
    have heq : s.regs.rbp.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 7 0#64 >>> 0)) := by
      assumption
    have hjn : J.ys.length = J.M.ctors.length := by rw [← hbp, heq, hnc]
    obtain ⟨⟨-, -, ⟨-, -, -, -, -, hms32, -⟩, -⟩, -⟩ := id hargs
    xcut (.cls ⟨G.g, G.yss ++ [J.ys], G.cw ++ [J.L], G.rs ++ (J.L, J.lw) :: J.rs2⟩)
    ·
      have hpart' : CctlPart J.rs2 J.ys J.ys.length J.lw := by rw [hjn]; exact hpart
      refine ⟨⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, ?_, ?_,
        CtorsDone.snoc (CtorsDone.mono hdone fun r hr => List.mem_append_left _ hr)
          (List.mem_append_right _ (List.mem_cons_self ..))
          (CctlPart.mono hpart' fun r hr => List.mem_append_right _ (List.mem_cons_of_mem _ hr)) hLnew,
        hrc, by dsimp only; lia, ?_, hlive.fold⟩
      · show (s.regs.rbx.toBitVec + 1#64).toNat = (G.cw ++ [J.L]).length
        rw [BitVec.toNat_add, hbx]; simp only [BitVec.toNat_ofNat, List.length_append, List.length_singleton]
        lia
      · show (G.cw ++ [J.L]).length ≤ a.a.ms.length
        simp only [List.length_append, List.length_singleton]; lia
      · show ccM T a 0 a.a.ms a.σ = (do
          let v ← ccM T a (G.cw ++ [J.L]).length (a.a.ms.drop (G.cw ++ [J.L]).length)
          pure ((G.yss ++ [J.ys]) ++ v)) G.g.σ
        have hdrop : J.M.ctors.drop J.ys.length = [] := List.drop_eq_nil_of_le (by lia)
        have hm0 := hcm
        unfold CtorM at hm0
        rw [hm0, hdrop]
        simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append]
        calc _ = (do
              let xss ← ccM T a (G.cw.length + 1) (List.drop (G.cw.length + 1) a.a.ms)
              pure (G.yss ++ (J.ys ++ []) :: xss)) G.g.σ := rfl
          _ = _ := by simp only [List.append_nil]
    ·
      rw [h12] at hm
      have hm2 := SepProp.Satisfies.mono (ctor_cells_close hMc hp1 hp2 hp3 _)
        (SepProp.Satisfies.mono (by xent) hm)
      have hL64 : (a.rt + BitVec.ofNat 64 (8 * a.a.ms.length)).toNat ≤ J.L.toNat := by
        rw [cc_toNat_add (Nat.lt_of_le_of_lt hrtL J.L.isLt)]; exact hrtL
      have hm3 := SepProp.Satisfies.mono (ctor_room_done T a G J (by rw [hpart.1, hjn]) hL64 hLrt _)
        (SepProp.Satisfies.mono (by xent) hm2)
      simp only [ClsMem, FrameC, Slots0, CcKnot, ctor_slots_split]
      xsep hm3
    ·
      show (a.a.ms.length - (G.cw ++ [J.L]).length) * 2 ^ 80 < measIn T a G J + 2 ^ 39
      unfold measIn
      simp only [List.length_append, List.length_singleton]
      lia

end ConLecheX86.F2.Prove.F11.G4T.ClassesCtors
