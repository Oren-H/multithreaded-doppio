import ConLecheX86.F2.Prove.Head.ArmLet

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head.ArmLam

open WmCode

section
variable [XHost] (L : Lim2) {W : KView} (hs : W.Stk) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns)
variable (n : Nat) (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (g : G W)

variable {L hs K C n y R ra t b g}
variable {T : MachineState → Prop} {M : Except Stop ((Handle × Bool) × RState)} {i : Nat} {wm : WMem (KView.withEnv W)}
variable {post : MachineState → Prop} {n₀ : Nat}

set_option maxHeartbeats 8000000 in
theorem r_letPut (hk : XInfixAt code i) {q₀ : MachineData} (h : Facts L hs K C wm n y t b M .disp g q₀) (A' : Area) (w1 : HW) (cx : Nat) (bd : Handle) :
    (cuts L K C n y R ra t b g).Region T (.letPut A' w1 cx bd) := by
  xenter hk
  obtain ⟨hr, hbx, h13, h12, hdi, hdx, h10, hcx, hcx32, hroom, hwA', ⟨ty, v, hv⟩, A0, hA0, hA0r, hwA0, hlw, hst, hhw⟩ := hpre
  obtain rfl := hr.rbp
  have hac := h.run.acc
  have hlow := h.run.low
  have hsb := h.safe.sb
  have hab := h.safe.a
  have hc4 := h.safe.c
  have hok := h.rep.1
  simp only [Area.nSlots] at hsb
  have hWr := hac.1
  have hRd := RdOK.of_wr hWr
  have h15s : s.regs.r15.toBitVec = y.B := by rw [hr.r15]; exact h.run.h15
  have hwB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by rw [h15s]; exact h.acc.1.2.1
  obtain ⟨hlbr, hlbr16⟩ := nodeLbr hok hv
  have hr16 : rng g < 65536 := hlbr16
  have hp1 : PtrAt s.regs.r10.toBitVec s.regs.rbp.toBitVec (g.s.a - 1) := ⟨h10⟩
  have ha1 := slot_wr hac (by lia) (IsSlot.here hp1)
  have hcx' : (BitVec.setWidth 32 s.regs.rcx.toBitVec).toNat = cx := by
    rw [hcx]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  simp only [Mem, G.put] at hmem ⊢
  xstep 1
  refine wpS_rdx (v := BitVec.ofNat 64 (rng g)) hdx ?_
  xrun hk
  ·
    rename_i _ hn0
    have hn0' : rng g = 0 := (zero32 (by lia)).mp hn0
    xcut (.letBody A0 w1 bd)
    · exact ⟨⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩, hbx, h13, hdi, by rw [hn0']; exact h10, hroom, hwA0, hlw, ⟨ty, v, hv⟩, A0, by rw [hn0']; rfl, hst, hhw⟩
    · rw [hcx'] at hm
      simp only [Mem, G.put]
      rw [area_congr hA0 hA0r]
      xsep hm
    all_goals lia
  ·
    rename_i _ hn0 _ _
    have hn0' : rng g ≠ 0 := by
      intro h0; rw [h0] at hn0; exact absurd hn0 (by decide)
    xcut (.letEnv A0 w1 bd 0)
    · exact ⟨⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩, hbx, h13, hdi, by rw [neg_shift, h10, slotAt_sub (by lia)], h10,
        by rw [Nat.sub_zero, ← h12]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), by lia, hroom, hwA0, hlw, ⟨ty, v, hv⟩, hst, hhw⟩
    · rw [hcx'] at hm
      simp only [Mem, G.put, Area.copyDown]
      rw [area_congr hA0 hA0r]
      xsep hm
    all_goals lia

set_option maxHeartbeats 8000000 in
/-- The let's entry: the room, the step, the value's record. -/
theorem r_let (hk : XInfixAt code i) (hkp : StepKeeps L (runP K C n y)) (hfl : StepFalls L (runP K C n y)) {q₀ : MachineData}
    (h : Facts L hs K C wm n y t b M .disp g q₀) (hms : wmMeas g.σ.store g.φ .disp g.s ≤ n₀ + 1) (v bd : Handle) :
    (cuts L K C n y R ra t b g).Region ((ConLecheX86.F2.Prove.Head.cuts L hs K C wm n y R ra t b M).Tgt post n₀) (.lett v bd) := by
  xenter hk
  obtain ⟨hr, hbx, h13, h12, ty, hv⟩ := hpre
  obtain rfl := hr.rbp
  have hac := h.run.acc
  have hlow := h.run.low
  have hsb := h.safe.sb
  have hab := h.safe.a
  have hc4 := h.safe.c
  have hok := h.rep.1
  simp only [Area.nSlots] at hsb
  have hWr := hac.1
  have hRd := RdOK.of_wr hWr
  have h15s : s.regs.r15.toBitVec = y.B := by rw [hr.r15]; exact h.run.h15
  have hwB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by rw [h15s]; exact h.acc.1.2.1
  obtain ⟨hlbr, hlbr16⟩ := nodeLbr hok hv
  have hr16 : rng g < 65536 := hlbr16
  obtain ⟨htg, hsp3, ht32⟩ := nodeTag hok hv
  obtain ⟨hvv, hbd, hlv, hlb, hsp8⟩ := nodeLet hok hv
  obtain ⟨vv, hvv'⟩ := Option.isSome_iff_exists.mp hlv
  obtain ⟨htgv, hspv, hv32⟩ := nodeTag hok hvv'
  obtain ⟨hlbv, hlbv16⟩ := nodeLbr hok hvv'
  have hbx' : s.regs.rbx.toBitVec.toNat = g.s.t := by rw [hbx, ofNat64_toNat ht32]
  have hsbw := h.hw.sb (by intro h; cases h)
  have hnx := h.hw.nx (by intro h; cases h)
  have hcw := h.hw.c_eq (.inl rfl)
  have hv64 := ofNat64_toNat hv32
  simp only [Mem, KCells, StoreCells2, HwC] at hmem ⊢
  rw [← h15s] at hmem ⊢
  xstep 2
  refine wpS_rdx (v := BitVec.ofNat 64 (rng g)) ?_ ?_
  · exact rangeW (by rw [hbx']; exact hlbr)
  xstep 15
  ·
    rename_i hroom
    rw [hsbw, h13, let_need _ hab, slot_room hac.2 hlow (by lia) (by lia)] at hroom
    simp only [decide_eq_true_eq] at hroom
    have hst : wmStepF2 L (runP K C n y) .disp g.s g.σ = .ok ((.hand, g.s), g.σ) := (step_disp hv).trans (rLet_hand (.inl (fun hh => by have h9 : g.s.sb - g.s.a + 1 + rng g ≤ g.s.a := hh.1; lia)))
    refine exit_out (exit_lab hkp hfl h hms .hand rfl (fun m' hm' => ?_))
    refine ⟨⟨_, g.σ, g.x, g.φ, g.w⟩, Did.same (.inl rfl) h ⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩ hst ⟨hbx, h13, h12, trivial⟩
      (h.hw.next (.inl rfl) rfl hsbw hnx rfl (.inl hcw) (by intro h; cases h))
      (by show (g.σ.store.viewE? _).isSome; rw [hv]; rfl)
      (fun _ _ _ => rfl) (Nat.le_refl _) rfl, ?_⟩
    simp only [Mem, KCells, StoreCells2, HwC]
    rw [← h15s]
    xsep hm'
  ·
    rename_i _ hrec
    rw [hnx] at hrec
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hrec
    have hnh := h.safe.wf.hi
    simp only [Area.recHi] at hnh
    have hst : wmStepF2 L (runP K C n y) .disp g.s g.σ = .ok ((.hand, g.s), g.σ) := (step_disp hv).trans (rLet_hand (.inl (fun hh => by have := hh.2; simp only [Area.recHi] at this; lia)))
    refine exit_out (exit_lab hkp hfl h hms .hand rfl (fun m' hm' => ?_))
    refine ⟨⟨_, g.σ, g.x, g.φ, g.w⟩, Did.same (.inl rfl) h ⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩ hst ⟨hbx, h13, h12, trivial⟩
      (h.hw.next (.inl rfl) rfl hsbw hnx rfl (.inl hcw) (by intro h; cases h))
      (by show (g.σ.store.viewE? _).isSome; rw [hv]; rfl)
      (fun _ _ _ => rfl) (Nat.le_refl _) rfl, ?_⟩
    simp only [Mem, KCells, StoreCells2, HwC]
    rw [← h15s]
    xsep hm'
  ·
    rename_i _ _ hz
    have hc0 : g.s.c = 0 := by
      rw [hcw] at hz
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hz
      lia
    have hst : wmStepF2 L (runP K C n y) .disp g.s g.σ = .ok ((.hand, g.s), g.σ) := (step_disp hv).trans (rLet_hand (.inr hc0))
    refine exit_out (exit_lab hkp hfl h hms .hand rfl (fun m' hm' => ?_))
    refine ⟨⟨_, g.σ, g.x, g.φ, { g.w with c := g.w.c - 1#64 }⟩, Did.same (.inl rfl) h ⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩ hst ⟨hbx, h13, h12, trivial⟩
      (h.hw.next (.inl rfl) rfl hsbw hnx rfl (.inr ⟨trivial, hc0, by rw [hcw, hc0]; decide⟩) (by intro h; cases h))
      (by show (g.σ.store.viewE? _).isSome; rw [hv]; rfl)
      (fun _ _ _ => rfl) (Nat.le_refl _) rfl, ?_⟩
    simp only [Mem, KCells, StoreCells2, HwC]
    rw [← h15s]
    xsep hm'
  rename_i hroom hrec hz
  rw [hsbw, h13, let_need _ hab, slot_room hac.2 hlow (by lia) (by lia)] at hroom
  simp only [decide_eq_false_iff_not, Nat.not_lt] at hroom
  have hnh := h.safe.wf.hi
  have hnl := h.safe.wf.lo
  simp only [Area.recHi] at hnh
  rw [hnx] at hrec
  simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hrec
  have hrm : g.s.A.nx ≤ 24848 := by lia
  have hrI : RecIn g.s.A.nx := ⟨hnl, hrm, h.safe.wf.al⟩
  have hc0 : g.s.c ≠ 0 := by
    intro hc0
    rw [hcw, hc0] at hz
    exact absurd hz (by decide)
  have hcw' : g.w.c - 1#64 = BitVec.ofNat 64 (g.s.c - 1) := by
    rw [hcw]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hst := (step_disp (L := L) (P := runP K C n y) hv).trans (rLet_go (v := v) (b := bd) hroom hrm hc0)
  have hp1 : PtrAt s.regs.r13.toBitVec s.regs.rbp.toBitVec g.s.a := ⟨h13⟩
  have hp2 : PtrRec s.regs.rbp.toBitVec g.w.nx s.regs.rbp.toBitVec g.s.A.nx := ⟨by rw [hnx]⟩
  have ha2 := slot2_wr hac (by lia) (IsSlot2.pred hp1 (by lia))
  have ha3 := rec_wr (m := 4) hac hrI (by lia) (IsRec.w0 hp2)
  have ha4 := rec_wr (m := 4) hac hrI (by lia) (IsRec.w1 hp2)
  have ha5 := rec_wr (m := 8) hac hrI (by lia) (IsRec.w2 hp2)
  have hwA := h.safe.wf
  rw [hcw']
  refine wpS_rcx (v := BitVec.ofNat 64 v) ?_ ?_
  · rw [hbx']; exact zext hvv
  xrun hk
  ·
    rename_i hz0
    have hz0' : g.σ.store.lbr v = 0 := by rw [← hlbv, ← range0, ← hv64]; exact hz0
    xcut (.letPut g.s.A (wc g) v bd)
    · refine ⟨⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩, hbx, h13, h12, hsbw, rfl, by rw [h13, slotAt_pred (by lia)], rfl, hv32, hroom, hwA, ⟨ty, v, hv⟩,
        g.s.A.setH (g.s.a - 1) v, rfl, rfl, hwA.setH _ _, ⟨fun i h1 h2 => Area.h_setH_ne _ (by lia), rfl⟩, ?_, h.hw.next (.inl rfl) rfl hsbw hnx rfl (.inl rfl) (by intro h; cases h)⟩
      rw [hst]; simp only [letA, ite_eq_left hz0']
    · simp only [Mem, G.put, KCells, StoreCells2, HwC, wc]
      rw [← h15s]
      xsep hm
    all_goals lia
  ·
    rename_i hz0 _
    have hz0' : g.σ.store.lbr v ≠ 0 := by
      intro h0
      rw [← hlbv, ← range0, ← hv64] at h0
      rw [h0] at hz0; simp at hz0
    have hoe : (BitVec.setWidth 32 (s.regs.r12.toBitVec - s.regs.rbp.toBitVec)).toNat = Area.off g.s.e := by
      have he := h.safe.e
      rw [h12]; simp only [slotAt]
      rw [show s.regs.rbp.toBitVec + BitVec.ofNat 64 (Area.off g.s.e) - s.regs.rbp.toBitVec = BitVec.ofNat 64 (Area.off g.s.e) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
    have hon : (BitVec.setWidth 32 g.w.nx).toNat = g.s.A.nx := by
      rw [hnx]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
    have hov : (BitVec.setWidth 32 (BitVec.ofNat 64 v)).toNat = v := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
    have hnx' : g.w.nx + 16#64 = BitVec.ofNat 64 (g.s.A.nx + 16) := by rw [hnx, ← BitVec.ofNat_add_ofNat]
    xcut (.letPut ((g.s.A.newRec v g.s.e 0).setP (g.s.a - 1) g.s.A.nx) { wc g with nx := g.w.nx + 16#64 } 0 bd)
    · refine ⟨⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩, hbx, h13, h12, hsbw, rfl, by rw [h13, slotAt_pred (by lia)], by first | rfl | trivial, by decide, hroom,
        (hwA.newRec (decide_eq_true hrm) _ _ _).setP _ _, ⟨ty, v, hv⟩,
        (g.s.A.newRec v g.s.e 0).setRec (g.s.a - 1) g.s.A.nx, ?_, rfl,
        ((hwA.newRec (decide_eq_true hrm) _ _ _).setH _ _).setP _ _,
        ⟨fun i h1 h2 => by
          show (((g.s.A.newRec v g.s.e 0).setH (g.s.a - 1) 0).setP (g.s.a - 1) g.s.A.nx).h i = _
          rw [Area.h_setP (by simp only [Area.nSlots]; lia), Area.h_setH_ne _ (by lia)]; rfl, rfl⟩, ?_,
        h.hw.next (.inl rfl) rfl hsbw hnx' rfl (.inl rfl) (by intro h; cases h)⟩
      · rw [Area.setP_setH _ (by lia)]; rfl
      · rw [hst]; simp only [letA, ite_eq_right hz0']
    · rw [hoe, hon, hov] at hm
      simp only [Mem, G.put, KCells, StoreCells2, HwC, wc]
      rw [← h15s]
      show SepProp.Satisfies _ _
      rw [area_congr (A := (g.s.A.newRec v g.s.e 0).setP (g.s.a - 1) g.s.A.nx) (B := ((((g.s.A.setR g.s.A.nx 0 v).setR g.s.A.nx 1 (Area.off g.s.e)).setR g.s.A.nx 2 0).setR g.s.A.nx 3 0).setP (g.s.a - 1) g.s.A.nx) rfl rfl]
      xsep hm
    all_goals lia

end

end ConLecheX86.F2.Prove.Head.ArmLam
