import ConLecheX86.F2.Prove.Head.ArmLam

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

set_option maxHeartbeats 4000000 in
theorem r_letEnv (hk : XInfixAt code i) {q₀ : MachineData} (h : Facts L hs K C wm n y t b M .disp g q₀) (A0 : Area) (w1 : HW) (bd : Handle) (k : Nat) :
    (cuts L K C n y R ra t b g).Region T (.letEnv A0 w1 bd k) := by
  xenter hk
  obtain ⟨hr, hbx, h13, hdi, hdx, h10, h11, hkn, hroom, hwA0, hlw, hv, hst, hhw⟩ := hpre
  have hac := h.run.acc
  have hsb := h.safe.sb
  have hab := h.safe.a
  obtain ⟨hge, he⟩ : rng g + g.s.sb ≤ g.s.e ∧ g.s.e ≤ 1024 := (h.safe.range h.rep.1.wf (.inl rfl)).2 (by show rng g ≠ 0; omega)
  have hwA : (A0.copyDown (g.s.a - 1) g.s.e k).Wf := Area.wf_copyDown hwA0 _ _ _
  simp only [Area.nSlots] at hsb
  have hp1 : PtrAt s.regs.r10.toBitVec b (g.s.a - 1 - k) := ⟨h10⟩
  have hp2 : PtrSum s.regs.r10.toBitVec s.regs.r11.toBitVec b (g.s.e - k) := ⟨h11⟩
  have ha1 := slot_wr hac (by omega) (IsSlot.pred hp1 (by omega))
  have ha2 := slot2_wr hac (by omega) (IsSlot2.pred hp1 (by omega))
  have ha3 := RdOK.of_wr (slot_wr hac (by omega) (IsSlot.predSum hp2 (by omega)))
  have ha4 := RdOK.of_wr (slot2_wr hac (by omega) (IsSlot2.predSum hp2 (by omega)))
  have h10' : s.regs.r10.toBitVec - 4#64 = slotAt b (g.s.a - 1 - (k + 1)) := by rw [h10, slotAt_pred (by omega)]; congr 1
  have h11' : s.regs.r10.toBitVec - 4#64 + s.regs.r11.toBitVec = slotAt b (g.s.e - (k + 1)) := by
    rw [(IsSlot.predSum hp2 (by omega)).eq]; congr 1
  simp only [Mem, G.put] at hmem ⊢
  xrun hk
  ·
    rename_i hne
    have hne' : k + 1 ≠ rng g := by
      rintro he'
      rw [h10', hdx, ← he'] at hne
      simp at hne
    xcut (.letEnv A0 w1 bd (k + 1))
    · exact ⟨⟨hr.rbp, hr.rsp, hr.df, hr.r14, hr.r15⟩, hbx, h13, hdi, hdx, h10', h11', by omega, hroom, hwA0, hlw, hv, hst, hhw⟩
    · rw [Area.h_val, Area.p_val, Area.copy_eq] at hm
      simp only [Mem, G.put]
      rw [Area.copyDown_snoc]
      xsep hm
    all_goals omega
  ·
    rename_i heq
    have heq' : k + 1 = rng g := by
      rw [h10', hdx] at heq
      have := (slotAt_inj hac.2 (by omega) (by omega)).mp heq
      omega
    xcut (.letBody (A0.copyDown (g.s.a - 1) g.s.e (rng g)) w1 bd)
    · exact ⟨⟨hr.rbp, hr.rsp, hr.df, hr.r14, hr.r15⟩, hbx, h13, hdi, by rw [← heq']; exact h10', hroom, Area.wf_copyDown hwA0 _ _ _,
        ⟨fun i h1 h2 => (Area.h_copyDown _ (by omega) (by omega) h2).trans (hlw.1 i h1 h2), hlw.2⟩, hv, A0, rfl, hst, hhw⟩
    · rw [Area.h_val, Area.p_val, Area.copy_eq] at hm
      simp only [Mem, G.put]
      rw [← heq', Area.copyDown_snoc]
      xsep hm
    all_goals omega

set_option maxHeartbeats 8000000 in
theorem r_letBody (hk : XInfixAt code i) (hkp : StepKeeps L (runP K C n y)) (hfl : StepFalls L (runP K C n y)) {q₀ : MachineData}
    (h : Facts L hs K C wm n y t b M .disp g q₀) (hms : wmMeas g.σ.store g.φ .disp g.s ≤ n₀ + 1) (A1 : Area) (w1 : HW) (bd : Handle) :
    (cuts L K C n y R ra t b g).Region ((ConLecheX86.F2.Prove.Head.cuts L hs K C wm n y R ra t b M).Tgt post n₀) (.letBody A1 w1 bd) := by
  xenter hk
  obtain ⟨hr, hbx, h13, hdi, h10, hroom, hwA1, hlw, ⟨ty, v, hv⟩, A0, rfl, hst, hhw⟩ := hpre
  obtain rfl := hr.rbp
  have hac := h.run.acc
  have hsb := h.safe.sb
  have hab := h.safe.a
  have hok := h.rep.1
  simp only [Area.nSlots] at hsb
  have hWr := hac.1
  have hRd := RdOK.of_wr hWr
  have h15s : s.regs.r15.toBitVec = y.B := by rw [hr.r15]; exact h.run.h15
  have hwB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by rw [h15s]; exact RdOK.of_wr h.acc.1.2.1
  obtain ⟨htg, hsp3, ht32⟩ := nodeTag hok hv
  obtain ⟨-, hbd, -, hlb, hsp8⟩ := nodeLet hok hv
  have hbx' : s.regs.rbx.toBitVec.toNat = g.s.t := by rw [hbx, ofNat64_toNat ht32]
  have hnx := hhw.nx (by intro h; cases h)
  have hcc := hhw.c_eq (.inl rfl)
  simp only [Mem, G.put, KCells, StoreCells2, HwC] at hmem ⊢
  rw [← h15s] at hmem ⊢
  xstep 2
  refine wpS_rbx (v := BitVec.ofNat 64 bd) ?_ ?_
  · rw [hbx']; exact zext hbd
  simp only [letStep] at hst
  xrun hk
  ·
    rename_i heq
    have heq' : g.s.sb = g.s.a := (slotAt_inj hac.2 (by omega) (by omega)).mp (by rw [← hdi, heq, h13])
    rw [show g.s.sb - g.s.a = 0 by omega] at hst
    refine exit_out (exit_lab hkp hfl h hms .disp rfl (fun m' hm' => ?_))
    refine ⟨⟨_, g.σ, g.x, g.φ, { w1 with sb := s.regs.r10.toBitVec }⟩, Did.same (.inl rfl) h ⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩ hst ⟨rfl, h10, h13, trivial⟩
      (hhw.next (.inl rfl) rfl h10 (hnx.trans (by simp only [Area.copyDown_nx])) rfl (.inl hcc) (by intro h; cases h)) hlb hlw.1
      (by show g.s.a - 1 - rng g ≤ g.s.sb; omega) hlw.2, ?_⟩
    simp only [Mem, KCells, StoreCells2, HwC, Area.copyDown]
    rw [← h15s]
    xsep hm'
  ·
    rename_i hne
    have hne' : g.s.a ≠ g.s.sb := by
      intro he'
      rw [hdi, h13, he'] at hne
      simp at hne
    xcut (.rest (A0.copyDown (g.s.a - 1) g.s.e (rng g)) { w1 with sb := s.regs.r10.toBitVec } bd g.s.a (g.s.a - 1 - rng g) 0)
    · exact ⟨⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩, rfl, h13, hdi, h10, by omega, by omega, by omega, hlb, hwA1, by omega, hlw, hst,
        hhw.next (.inl rfl) rfl h10 (hnx.trans (by simp only [Area.copyDown_nx])) rfl (.inl hcc) (by intro h; cases h)⟩
    · simp only [Mem, G.put, KCells, StoreCells2, HwC]
      rw [← h15s]
      show SepProp.Satisfies _ _
      simp only [Area.copyDown]
      xsep hm
    all_goals omega

end

end ConLecheX86.F2.Prove.Head.ArmLam
