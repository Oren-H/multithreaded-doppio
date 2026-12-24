import ConLecheX86.Prove.F10.BiInit.Mem
import ConLecheX86.F2.Prove.F10.BiInit.Step
import ConLecheX86.F2.Prove.F10.BiInit.Common

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Prove.F10.BiInit (StackCells HCells RoCells stepsA nstepsA strlenA strsA rg idx4_eq ofNat_succ64
  hrel_upd)

namespace ConLecheX86.F2.Prove.F10.BiInit
variable [XHost]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem r_copy {k0 : Nat} (hk : XInfixAt code k0) {T : BiTabs} (x : Args T) (R : SepProp) (ra : Int64)
    (t : MachineData) (k : Nat) (c : LoopG T) : (cuts x R ra t).Region (Post x R ra t) (.arm .copy k c) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hdf, hkept, h14, h15, hbx, h13, h12⟩, hkN, hop, hdst, hbp, hdi, hsi⟩, hinv, hacc, hal⟩ := hpre
  have hacc0 := hacc
  obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, hstk⟩ := hacc
  simp only [LoopMem, StackCells, BiCells, HCells, RoCells, stepsA, nstepsA, strlenA, strsA] at hmem ⊢
  rw [← h14, ← h15] at hA1; rw [← h14] at hA2 hA3
  have hhl : c.hs.length = 4096 := hinv.hrel.1
  have hbpl : s.regs.rbp.toBitVec.toNat < c.hs.length := by
    rw [hhl]; simp only [rg] at hbp; rw [hbp]; exact hdst
  xstep 3
  rotate_right 1
  · rename_i hlt
    have hb : s.regs.rdi.toBitVec.toNat < c.hs.length := by
      rw [hhl]
      have ha : (decStep (x.mws.getD k 0)).a < 2 ^ 20 := by simp only [decStep]; omega
      simp only [rg] at hdi
      simp only [BitVec.ult, BitVec.toNat_setWidth, decide_eq_true_eq] at hlt
      rw [Nat.mod_eq_of_lt (by omega)] at hlt
      simpa using hlt
    xrun hk
    obtain ⟨h, hhs, hstep⟩ := copy_model hinv hkN hop
    simp only [rg] at hbp hdi
    have hdl : (decStep (x.mws.getD k 0)).dst < c.hs.length := by rw [hhl]; exact hdst
    obtain ⟨g', hinv'⟩ := inv_succ hinv hkN hstep (img' := c.img) (vi' := c.vi)
      (hs' := c.hs.set (decStep (x.mws.getD k 0)).dst (c.hs.getD (decStep (x.mws.getD k 0)).a 0))
      hinv.img hinv.vok (Geom.refl _) (hrel_upd hinv.hrel hdl hhs) hinv.w2 hinv.e2 hinv.c3 hinv.fl hinv.pads
    xcut (.loop (k + 1) ⟨c.img, c.vi, c.hs.set (decStep (x.mws.getD k 0)).dst
      (c.hs.getD (decStep (x.mws.getD k 0)).a 0), { c.r with H := upd c.r.H (decStep (x.mws.getD k 0)).dst h }, g'⟩)
    · refine ⟨⟨hsp, hdf, hkept, h14, h15, hbx, h13, ?_⟩, hinv', hacc0, hal⟩
      show s.regs.r12.toBitVec + 1#64 = _
      rw [h12, ofNat_succ64]
    · have ha20 : s.regs.rdi.toBitVec.toNat < 2 ^ 62 := by omega
      have hb20 : s.regs.rbp.toBitVec.toNat < 2 ^ 62 := by omega
      rw [idx4_eq _ _ ha20, idx4_eq _ _ hb20, hbp, hdi] at hm
      simp only [LoopMem, StackCells, BiCells, HCells, RoCells, stepsA, nstepsA, strlenA, strsA]
      xsep hm
    · omega
  ·
    xrun hk
    xend
    exact bi_exh h14 h15 hdf hkept hm

end ConLecheX86.F2.Prove.F10.BiInit
