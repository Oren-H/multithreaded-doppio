import ConLecheX86.F2.Prove.F11.G4.P7RulesOkCuts
import X86WP.Rules.AddrArith
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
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
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P7.RulesOk
open_if_ns ConLecheX86.Prove.F11.G4.P7.RulesOk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P7

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P7
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.F2.Prove.F11.G4.P7.Code (code)
open ConLecheX86.Prove.F11.G4.P7.RulesOf (GFacts words8)
open ConLecheX86.Prove.F11.G4T.MajorNfs (wpS_sat_ex wpS_sat_pure wpS_sat_conv roomOK_alloc callEntry_r14'
  callEntry_rdi callEntry_rdi' end_any')

section
variable [XHost]

/-- The pure facts of a G, beside it. -/
theorem gro_facts {a : BitVec 64} {g : ClassGen} {q : GGhost} : GRO a g q ⊢ ⌜GFacts a g q⌝ ∗ GRO a g q := by
  intro h hh
  have hh' := hh
  simp only [GRO, GROw] at hh'
  rw [pure_sepConj] at hh'
  rw [pure_sepConj_of_true (show GFacts a g q from hh'.1)]
  exact hh

/-- A pure fact of a part of the memory, to the context. -/
theorem wpS_pull {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P X J : SepProp} {φ : Prop} (hP : P ⊢ X ∗ J) (hX : X ⊢ ⌜φ⌝ ∗ X)
    (h : φ → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := by
  intro m hm
  have h2 := Satisfies.mono (entails_trans hP (sepConj_mono_left hX)) hm
  rw [sepConj_assoc] at h2
  obtain ⟨hh, hp, -⟩ := h2
  rw [pure_sepConj] at hp
  exact h hp.1 m hm

/-- The size handed to `ib_alloc`: `8 + 32 nR` bytes. -/
theorem rdi_n {w : BitVec 32} {n : Nat} (h : w.toNat = n) :
    (BitVec.setWidth 64 w * 32#64 + 8#64).toNat = 8 + 32 * n := by
  have := w.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

/-- `r13`: `nR`, zero-extended. -/
theorem r13_n {w : BitVec 32} {n : Nat} (h : w.toNat = n) : BitVec.setWidth 64 w = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  have := w.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

theorem pure_rfl {α : Sort _} (x : α) : (⌜x = x⌝ : SepProp) = emp := pure_of_true rfl

theorem pure_true : (⌜True⌝ : SepProp) = emp := pure_of_true trivial

end

variable [XHost] (T : TierI)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (mode : ConLeche.CheckMode) (nd : Nat)
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T ConLecheX86.Prove.F11.G4.P7.RkA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T mode nd a R ra t).Region ((rulesOkC T mode nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hh2, hnR, hC3, hC1, hC4, hcvg, hGL, hCct, hnm, hlps, hCV, hTm⟩,
    hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, ⟨hpa, hca, hRa⟩, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (nd + 400) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h72 : a.lo.toNat + 72 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) h72
  obtain ⟨hbx0, hbp0, h120, h130, h140, h150⟩ := hsaved
  obtain ⟨e72, e64, e56, e48, e40, e32, e24, e16, e8⟩ := pro_addr9 s.regs.rsp.toBitVec
  have hn32 : a.a.cvGs.length < 2 ^ 32 := by rw [← hnR]; exact BitVec.isLt _
  rw [show (rulesOkC T mode nd).pre a t.noMem = (KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
      IbRoom a.S a.rb a.rt a.rl ∗ (GRO a.a.G a.a.g a.a.q ∗ (a.a.pa ↦₆₄ᵣ* a.a.hdr) ∗ (a.a.cA ↦₆₄ᵣ* a.a.cvw) ∗
        ROCells a.a.R ∗ HsRO a.a.nA (pushedOf T a) ∗ HsRO a.a.q.RC a.a.q.rd.recCls) ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) from rfl]
  rw [← hsp, frame9 h72]
  refine wpS_pull (X := GRO a.a.G a.a.g a.a.q) (by xent) gro_facts (fun hG => ?_)
  refine wpS_sat_conv (dup_from (X := a.a.pa ↦₆₄ᵣ* a.a.hdr) (ROPlain.pointsTo64RO _ _) (by xent)
    (hdr1 hsi hh2)) ?_
  refine wpS_sat_conv (dup_from (X := GRO a.a.G a.a.g a.a.q)
    ((ROPlain.pointsToWords64RO _ _).sepConj (ROPlain.pointsTo64RO _ _)) (by xent) (gro_pins hdi)) ?_
  rw [words8 s.regs.rdi.toBitVec a.a.q.gw hG.1.len]
  have hrsi : RdOK s.regs.rsi.toBitVec (8 * a.a.hdr.length) := by rw [hsi]; exact hpa
  have hrdi : RdOK s.regs.rdi.toBitVec 64 := by rw [hdi]; exact hG.2.1
  have hrRD : RdOK (a.a.q.gw.getD 4 0#64) 24 := hG.2.2.2.2.1
  xrun hk
  have hr0 := s.regs.rsp.toBitVec.isLt
  have hr72 : (s.regs.rsp.toBitVec - 72#64).toNat = s.regs.rsp.toBitVec.toNat - 72 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hlo' : s.regs.rsp.toBitVec - 72#64 - BitVec.ofNat 64 ((s.regs.rsp.toBitVec - 72#64).toNat - a.lo.toNat) =
      a.lo := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hr72]; lia
  xcallRe hal0 with (⟨a.rb, a.rt, a.rl⟩ : AllocArgs)
  case room => exact (s.regs.rsp.toBitVec - 72#64).toNat - a.lo.toNat
  case hroom => rw [hr72]; lia
  case hD => lia
  case hmem =>
    simp only [Reg64s.get64, ibAllocC, callEntry_r14']
    rw [hlo', h14]
    xent
  case hal => show (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0; rw [hr72]; lia
  case hdf => exact hdf
  case hargs => exact hroom
  case hacc => show IbRoomAcc _ _ _; rw [callEntry_r14']; rw [h14]; exact hra
  case hstk =>
    have := (harea.below (n := 80) (by lia)).guard (slack := 0) (by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
    simp only [Reg64s.get64]
    rwa [show s.regs.rsp.toBitVec - 72#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 80 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h140
    · rw [F7.callEntry_r15]; exact h150
    · exact end_any' hm' (by xent)
  case hret =>
    intro s' hres
    obtain ⟨hrax, -⟩ := hres
    have hrax' : s'.regs.rax.toBitVec = a.rt := hrax
    have hw : (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64)).toNat = a.a.cvGs.length := hnR
    have hn8 := rdi_n hw
    have hr8 : round8 (8 + 32 * a.a.cvGs.length) = 8 + 32 * a.a.cvGs.length := by unfold round8; lia
    have hr13 := r13_n hw
    refine wpS_sat_pure (by
      conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun hal1 => ?_)
    simp only [Reg64s.get64, callEntry_r14', callEntry_rdi', hn8, hr8] at hal1 ⊢
    rw [hlo', h14]
    have hrl := a.rl.isLt
    have hrtl := hroom.le2
    have eR : memRegion a.rt 8 = memRegion s'.regs.rax.toBitVec 8 := by rw [hrax']
    rw [mr8 a.rt (32 * a.a.cvGs.length) (by lia), eR, hr13]
    have hwr : WrOK s'.regs.rax.toBitVec 8 := by
      rw [hrax']
      refine WrOK.within hra.2.2.2 ?_
      simp only [BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]
      lia
    xrun hk
    obtain ⟨hroom8, -⟩ := roomOK_alloc hroom hal1.1 (by lia)
    xcut (.loop ⟨0, a.σ, a.x, a.φ, top1 T a, [], []⟩)
    · unfold LoopRegs
      refine ⟨?_, ?_, ?_, ?_, ?_, h140, h150, by first | rfl | exact hdf, hkept, by rw [← h140]; exact h14,
        by rw [← h150]; exact h15, ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal, hG, hn32,
        by show a.rt.toNat + (8 + 32 * a.a.cvGs.length) ≤ a.rl.toNat; lia,
        Nat.zero_le _, rfl, rfl, MDone.zero mode a.fe _ _ _ _ _, (fun _ h => nomatch h), (fun _ h => nomatch h),
        hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka, ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩, Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom8⟩
      · rw [← hsp]; exact e72.symm
      all_goals first | rfl | simp [hrax'] | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · simp only [hbx0, hbp0, h120, h130, hcx, hdx, hdi, hrax'] at hm
      simp only [loopMem, frameMem, e72, e64, e56, e48, e40, e32, e24, e16, e8, entsW, segsP_nil, List.map_nil,
        Nat.mul_zero, Nat.add_zero, Nat.sub_zero, pointsToWords64_nil, pure_rfl, pure_true, xcOf, top1, nR,
        emp_sepConj, sepConj_emp]
      try xnormt
      refine sat_keep (J := ?J) ?g
      case g => xsep hm
    · show a.a.cvGs.length - 0 < 2 ^ 65
      lia

end ConLecheX86.F2.Prove.F11.G4.P7.RulesOk
