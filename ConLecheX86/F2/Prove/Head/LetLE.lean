import ConLecheX86.F2.Prove.Head.LetL

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head.LamL

open WmCode

section
variable [XHost] (L : Lim2) {W : KView} (hs : W.Stk) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns)
variable (n : Nat) (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (g : G W)

variable {L hs K C n y R ra t b g}
variable {T : MachineState → Prop} {M : Except Stop ((Handle × Bool) × RState)} {i : Nat} {wm : WMem (KView.withEnv W)}
variable {post : MachineState → Prop} {n₀ : Nat}

set_option maxHeartbeats 8000000 in
theorem r_letPut (hk : XInfixAt code i) {q₀ : MachineData} (h : Facts L hs K C wm n y t b M .ldisp g q₀) (A' : Area) (w1 : HW) (cx : Nat) (bd : Handle) :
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
/-- The value's record: the value, its environment, no range to shift, the levels; the slot gets its number. -/
theorem r_letRec (hk : XInfixAt code i) {q₀ : MachineData} (h : Facts L hs K C wm n y t b M .ldisp g q₀) (lw v bd : Handle) :
    (cuts L K C n y R ra t b g).Region T (.letRec lw v bd) := by
  xenter hk
  obtain ⟨hr, hbx, h13, h12, hdi, hdx, h10, hcx, hax, h9, hlw32, hv32, hroom, hrm, ⟨ty, hv⟩, hst⟩ := hpre
  obtain rfl := hr.rbp
  have hac := h.run.acc
  have hWr := hac.1
  have hlow := h.run.low
  have hsb := h.safe.sb
  have hab := h.safe.a
  have he := h.safe.e
  simp only [Area.nSlots] at hsb
  have hnl := h.safe.wf.lo
  simp only [Area.recHi] at hrm
  have hrI : RecIn g.s.A.nx := ⟨hnl, hrm, h.safe.wf.al⟩
  have hsbw := h.hw.sb (by intro h; cases h)
  have hnx := h.hw.nx (by intro h; cases h)
  have hp1 : PtrAt s.regs.r10.toBitVec s.regs.rbp.toBitVec (g.s.a - 1) := ⟨h10⟩
  have hp2 : PtrRec s.regs.rbp.toBitVec s.regs.rax.toBitVec s.regs.rbp.toBitVec g.s.A.nx := ⟨by rw [hax]⟩
  have ha2 := slot2_wr hac (by lia) (IsSlot2.here hp1)
  have ha3 := rec_wr (m := 4) hac hrI (by lia) (IsRec.w0 hp2)
  have ha4 := rec_wr (m := 4) hac hrI (by lia) (IsRec.w1 hp2)
  have ha5 := rec_wr (m := 4) hac hrI (by lia) (IsRec.w2 hp2)
  have ha6 := rec_wr (m := 4) hac hrI (by lia) (IsRec.w3 hp2)
  have hwA := h.safe.wf
  have hoe : (BitVec.setWidth 32 (s.regs.r12.toBitVec - s.regs.rbp.toBitVec)).toNat = Area.off g.s.e := by
    rw [h12]; simp only [slotAt]
    rw [show s.regs.rbp.toBitVec + BitVec.ofNat 64 (Area.off g.s.e) - s.regs.rbp.toBitVec = BitVec.ofNat 64 (Area.off g.s.e) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  have hon : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = g.s.A.nx := by
    rw [hax]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  have hov : (BitVec.setWidth 32 s.regs.rcx.toBitVec).toNat = v := by
    rw [hcx]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_mod_of_dvd _ (by decide), Nat.mod_eq_of_lt hv32]
  have hol : (BitVec.setWidth 32 s.regs.r9.toBitVec).toNat = lw := by
    rw [h9]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_mod_of_dvd _ (by decide), Nat.mod_eq_of_lt hlw32]
  have hnx' : s.regs.rax.toBitVec + 16#64 = BitVec.ofNat 64 (g.s.A.nx + 16) := by rw [hax, ← BitVec.ofNat_add_ofNat]
  simp only [Mem, G.put, HwC, wc] at hmem ⊢
  xrun hk
  xcut (.letPut ((g.s.A.newRec v g.s.e lw).setP (g.s.a - 1) g.s.A.nx) { wc g with nx := s.regs.rax.toBitVec + 16#64 } 0 bd)
  · refine ⟨⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩, hbx, h13, h12, hdi, hdx, h10, by first | rfl | trivial, by decide, hroom,
      (hwA.newRec (decide_eq_true hrm) _ _ _).setP _ _, ⟨ty, v, hv⟩,
      (g.s.A.newRec v g.s.e lw).setRec (g.s.a - 1) g.s.A.nx, ?_, rfl,
      ((hwA.newRec (decide_eq_true hrm) _ _ _).setH _ _).setP _ _,
      ⟨fun i h1 h2 => by
        show (((g.s.A.newRec v g.s.e lw).setH (g.s.a - 1) 0).setP (g.s.a - 1) g.s.A.nx).h i = _
        rw [Area.h_setP (by simp only [Area.nSlots]; lia), Area.h_setH_ne _ (by lia)]; rfl, rfl⟩, hst,
      h.hw.next (.inr rfl) rfl hsbw hnx' rfl (.inl rfl) (fun _ => h.hw.l rfl)⟩
    rw [Area.setP_setH _ (by lia)]; rfl
  · rw [hoe, hon, hov, hol] at hm
    simp only [Mem, G.put, HwC, wc]
    show SepProp.Satisfies _ _
    rw [area_congr (A := (g.s.A.newRec v g.s.e lw).setP (g.s.a - 1) g.s.A.nx) (B := ((((g.s.A.setR g.s.A.nx 0 v).setR g.s.A.nx 1 (Area.off g.s.e)).setR g.s.A.nx 2 0).setR g.s.A.nx 3 lw).setP (g.s.a - 1) g.s.A.nx) rfl rfl]
    xsep hm
  all_goals lia

end

end ConLecheX86.F2.Prove.Head.LamL
