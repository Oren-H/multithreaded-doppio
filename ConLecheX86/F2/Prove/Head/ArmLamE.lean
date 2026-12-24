import ConLecheX86.F2.Prove.Head.ArmPeel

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
/-- The arm's entry: no argument, no step left, no environment to copy, no room for it, or its first slot. -/
theorem r_lam (hk : XInfixAt code i) (hkp : StepKeeps L (runP K C n y)) (hfl : StepFalls L (runP K C n y)) {q₀ : MachineData}
    (h : Facts L hs K C wm n y t b M .disp g q₀) (hms : wmMeas g.σ.store g.φ .disp g.s ≤ n₀ + 1) :
    (cuts L K C n y R ra t b g).Region ((ConLecheX86.F2.Prove.Head.cuts L hs K C wm n y R ra t b M).Tgt post n₀) .lam := by
  xenter hk
  obtain ⟨hr, hbx, h13, h12, ty, bd, hv⟩ := hpre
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
  obtain ⟨htg, hsp3, ht32⟩ := nodeTag hok hv
  obtain ⟨hlbr, hlbr16⟩ := nodeLbr hok hv
  have hr16 : rng g < 65536 := hlbr16
  have hbx' : s.regs.rbx.toBitVec.toNat = g.s.t := by rw [hbx, ofNat64_toNat ht32]
  have hsbw := h.hw.sb (by intro h; cases h)
  have hcw := h.hw.c_eq (.inl rfl)
  simp only [Mem, KCells, StoreCells2, HwC] at hmem ⊢
  rw [← h15s] at hmem ⊢
  xstep 8
  ·
    rename_i heq
    have heq' : g.s.a = g.s.sb := (slotAt_inj hac.2 (by lia) (by lia)).mp (by rw [← h13, heq, hsbw])
    have hst : wmStepF2 L (runP K C n y) .disp g.s g.σ = .ok ((.stop, g.s), g.σ) := (step_disp hv).trans (rLam_stop heq')
    refine exit_out (exit_lab hkp hfl h hms .stop rfl (fun m' hm' => ?_))
    refine ⟨⟨_, g.σ, g.x, g.φ, g.w⟩, Did.same (.inl rfl) h ⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩ hst ⟨hbx, h13, h12, trivial⟩
      (h.hw.next (.inl rfl) rfl hsbw (h.hw.nx (by intro h; cases h)) rfl (.inl hcw) (by intro h; cases h)) (by show (g.σ.store.viewE? _).isSome; rw [hv]; rfl)
      (fun _ _ _ => rfl) (Nat.le_refl _) rfl, ?_⟩
    simp only [Mem, KCells, StoreCells2, HwC]
    rw [← h15s]
    xsep hm'
  ·
    rename_i hne hz
    have hab' : g.s.a ≠ g.s.sb := by intro he; rw [h13, hsbw, he] at hne; simp at hne
    have hc0 : g.s.c = 0 := by
      rw [hcw] at hz
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hz
      lia
    have hst : wmStepF2 L (runP K C n y) .disp g.s g.σ = .ok ((.hand, g.s), g.σ) := (step_disp hv).trans (rLam_zero hab' hc0)
    refine exit_out (exit_lab hkp hfl h hms .hand rfl (fun m' hm' => ?_))
    refine ⟨⟨_, g.σ, g.x, g.φ, { g.w with c := g.w.c - 1#64 }⟩, Did.same (.inl rfl) h ⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩ hst ⟨hbx, h13, h12, trivial⟩
      (h.hw.next (.inl rfl) rfl hsbw (h.hw.nx (by intro h; cases h)) rfl (.inr ⟨trivial, hc0, by rw [hcw, hc0]; decide⟩) (by intro h; cases h))
      (by show (g.σ.store.viewE? _).isSome; rw [hv]; rfl)
      (fun _ _ _ => rfl) (Nat.le_refl _) rfl, ?_⟩
    simp only [Mem, KCells, StoreCells2, HwC]
    rw [← h15s]
    xsep hm'
  rename_i hne hz
  have hab' : g.s.a ≠ g.s.sb := by intro he; rw [h13, hsbw, he] at hne; simp at hne
  have hc0 : g.s.c ≠ 0 := by
    intro hc0
    rw [hcw, hc0] at hz
    exact absurd hz (by decide)
  have hcw' : g.w.c - 1#64 = BitVec.ofNat 64 (g.s.c - 1) := by
    rw [hcw]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [hcw']
  refine wpS_rdx (v := BitVec.ofNat 64 (rng g)) ?_ ?_
  · exact rangeW (by rw [hbx']; exact hlbr)
  xrun hk
  ·
    rename_i _ hn0 _ _ hroom
    have hn0' : rng g ≠ 0 := by
      intro h0; rw [h0] at hn0; exact absurd hn0 (by decide)
    rw [neg_shift, h13, slot_room hac.2 hlow (by lia) (by lia)] at hroom
    simp only [decide_eq_true_eq] at hroom
    have hst : wmStepF2 L (runP K C n y) .disp g.s g.σ = .ok ((.hand, { g.s with c := g.s.c - 1 }), g.σ) :=
      (step_disp hv).trans ((rLam_go hab' hc0).trans (lamStep_no (s := { g.s with c := g.s.c - 1 }) hn0' hroom))
    refine exit_out (exit_lab hkp hfl h hms .hand rfl (fun m' hm' => ?_))
    refine ⟨⟨_, g.σ, g.x, g.φ, wc g⟩, Did.same (.inl rfl) h ⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩ hst ⟨hbx, h13, h12, trivial⟩
      (h.hw.next (.inl rfl) rfl hsbw (h.hw.nx (by intro h; cases h)) rfl (.inl rfl) (by intro h; cases h))
      (by show (g.σ.store.viewE? _).isSome; rw [hv]; rfl)
      (fun _ _ _ => rfl) (Nat.le_refl _) rfl, ?_⟩
    simp only [Mem, KCells, StoreCells2, HwC, wc]
    rw [← h15s]
    xsep hm'
  ·
    rename_i _ hn0 _ _ hroom
    have hn0' : rng g ≠ 0 := by
      intro h0; rw [h0] at hn0; exact absurd hn0 (by decide)
    rw [neg_shift, h13, slot_room hac.2 hlow (by lia) (by lia)] at hroom
    simp only [decide_eq_false_iff_not, Nat.not_lt] at hroom
    xcut (.env 0)
    · exact ⟨⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩, hbx, h13, hsbw, by rw [neg_shift, h13, slotAt_sub hroom], h13,
        by rw [Nat.sub_zero, ← h12]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), by lia, hroom, by lia, hc0, ⟨ty, bd, hv⟩⟩
    · simp only [Mem, G.put, KCells, StoreCells2, HwC, wc, Area.copyDown]
      rw [← h15s]
      xsep hm
    all_goals lia
  ·
    rename_i _ hn0
    have hn0' : rng g = 0 := (zero32 (by lia)).mp hn0
    xcut (.peel g.s.t g.s.a)
    · exact ⟨⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩, hbx, h13, hsbw, by rw [hn0']; exact h13, h13, by lia, Nat.le_refl _, by lia, hc0, ⟨ty, bd, hv⟩, rfl, ⟨ty, bd, hv⟩⟩
    · simp only [Mem, G.put, KCells, StoreCells2, HwC, wc]
      rw [← h15s, hn0']
      simp only [Area.copyDown]
      xsep hm
    all_goals lia

end

end ConLecheX86.F2.Prove.Head.ArmLam
