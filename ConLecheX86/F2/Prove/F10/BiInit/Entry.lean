import ConLecheX86.F2.Prove.F10.BiInit.Cuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Prove.F10.BiInit (StackCells HCells RoCells stepsA nstepsA strlenA strsA)

namespace ConLecheX86.F2.Prove.F10.BiInit

variable [XHost]

theorem r_entry {k : Nat} (hk : XInfixAt code k) {T : BiTabs} (x : Args T) (R : SepProp) (ra : Int64)
    (t : MachineData) : (cuts x R ra t).Region (Post x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hok, hacc, hstk⟩ := hpre
  simp only [biInitC, BiCells, HCells, RoCells, MachineData.noMem, stepsA, nstepsA, strlenA, strsA] at hmem ⊢
  obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩ := hacc
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hstk.wr (by decide) (j := 8) (by decide) (by decide)
  have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := hstk.wr (by decide) (j := 16) (by decide) (by decide)
  have hw24 : WrOK (s.regs.rsp.toBitVec - 24#64) 8 := hstk.wr (by decide) (j := 24) (by decide) (by decide)
  have hw32 : WrOK (s.regs.rsp.toBitVec - 32#64) 8 := hstk.wr (by decide) (j := 32) (by decide) (by decide)
  simp only [stepsA, nstepsA, strlenA, strsA] at hA4 hA5 hA6 hA7
  xrun hk
  rename_i hc
  obtain ⟨hA, hB, hC, hD, hE, hF⟩ := hsaved
  obtain ⟨hst, hv, hhr, hrl, hfr, hw2, he2, hc3, hdc, hfl, hgall, hwl, hbl, hpd, hctx, hflo⟩ := hok
  xcut (.loop 0 ⟨x.img, x.vi, x.hs, x.r0, x.g0⟩)
  · rw [hE, hF] at hA1
    rw [hE] at hA2 hA3
    refine ⟨⟨by show s.regs.rsp.toBitVec - 40#64 = _; rw [hsp], hdf, hkept, hE, hF, rfl, rfl, rfl⟩,
      ⟨Nat.zero_le _, rfl, rfl, hgall, hst, hv, Geom.refl _, hrl, hfr, hhr, hw2, he2, hc3, hdc, hfl, hwl, hbl, hpd, hctx, hflo⟩,
      ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, by unfold StackOK at hstk ⊢; rw [← hsp]; exact hstk⟩, ?_⟩
    rw [← hsp]; exact hal
  · have h16 : memRegion (s.regs.rsp.toBitVec - 48#64) 16 =
        memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 48#64) 8 := by
      have h := memRegion_split_top (r := s.regs.rsp.toBitVec - 32#64) (n := 8) (d := 16) (by lia) (by lia)
      have e1 : s.regs.rsp.toBitVec - 32#64 - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e2 : s.regs.rsp.toBitVec - 32#64 - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [e1, e2] at h
      exact h
    rw [h16, hD, hC, hB, hA] at hm
    simp only [LoopMem, StackCells, BiCells, HCells, RoCells, stepsA, nstepsA, strlenA, strsA]
    rw [hE, hF]
    xnormt
    xsep hm
  · lia

end ConLecheX86.F2.Prove.F10.BiInit
