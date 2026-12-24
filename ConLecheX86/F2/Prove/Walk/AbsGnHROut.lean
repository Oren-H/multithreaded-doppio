import ConLecheX86.F2.Prove.Walk.AbsGnHStep
import ConLecheX86.F2.Prove.Walk.AbsGoROut
import ConLecheX86.F2.Prove.Walk.AbsGnHEnds
import ConLecheX86.F2.Prove.Walk.KeyRule
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.AbsGnH
open ConLecheX86.F2.Prove.Walk.AbsGoH (tcut_iff tcut_false tmask_hi awrE_tcut proj_tcut)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsGo
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.AbsGnHCode
open ConLecheX86.F2.Prove.Walk.AbsGo (out_region2 out_region3 out_region1 awrE_cut awrE_go awr_leaf awr_fvar_in awr_fvar_out awr_app_run awr_lam_run awr_forallE_run awr_letE_run awr_proj_run internE2_self awr_app_same awr_lam_same awr_forallE_same awr_letE_same awr_proj_same node_words fv_bit AbsP.mono grow_tr awrE_grows')

variable [XHost]

set_option maxHeartbeats 1000000 in
theorem r_out2 {k : Nat} (hk : XInfixAt code_gnh k) (V : Tables2) (mk dd : Nat) (x : AbnArgs V) (pl : BitVec 64) (R : SepProp)
    (ra : Int64) (t : MachineData) (hpl : PlOK pl) (r : Nat) (ls : LS V) :
    (cuts V mk dd x pl R ra t).Region (OutW V mk dd x R ra t) (.out2 r ls) := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc, hhd, hcut, hacc,
    hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp, h12, hrun, hrax, hr32, hls⟩ := hpre
  obtain ⟨i, hi, rfl⟩ := hpl
  have hnum : ls.nst.num = x.nst.num := num_of hls.fix
  have hwN' : WrOK (s.regs.r14.toBitVec + Wn.oWn) (8 * Wn.wnWords) := by rw [h14]; exact hwA.2.1
  have hwK : ConLecheX86.Hand.Kept.WkTab.WkAcc s.regs.r14.toBitVec := by rw [h14]; exact hwA.2.2.1
  have hres : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = r := by rw [BitVec.toNat_setWidth, hrax]; exact Nat.mod_eq_of_lt hr32
  have hs : AbsQ x.d x.k ls.st ls.nst.num (keyOf x t) (BitVec.setWidth 32 s.regs.rax.toBitVec) := by
    rw [keyOf, ← hnum]; exact AbsQ.of_run hls.memo.2 hh32 hc hiok.wf hhd (by rw [hres]; exact hrun) hls.img.wf
  have hkN : Wn.Key.KeyOf ls.nst.num (keyOf x t) := by rw [keyOf, ← hnum]; exact absKeyN_of hls.memo.2 hh32 hc
  have hput := AbsKeep.put hls.memo.2 hi hkN hs
  simp only [Mem2L, Pushed2, LSCells]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hrs, hws⟩ := stack_top hstk (n := 16) (by lia)
  rw [← hsp] at hrs hws
  rw [ht]
  xnormt
  as_aux_lemma =>
    xstep 3
    refine Wn.Key.wpS_putK (c := ls.nst) (i := i) (F := ?F) (S := s.regs.r14.toBitVec) rfl hls.memo.2.ok hi ?hcx hwN' hwK ?hF ?_
    case hcx => rfl
    case hF => xent
    xrun hk
    xend
    refine go_ret (by show s.regs.rsp.toBitVec + 24#64 = t.regs.rsp.toBitVec + 8#64; rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept (by lia) ?_
    rw [ht, out_region2 _ (by lia) hd64]
    refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left (post_of_awr ls.st ls.img ls.vi ls.ws (Wn.Key.putK ls.nst i (keyOf x t) (BitVec.setWidth 32 s.regs.rax.toBitVec)) hiok.wf hhd
        ⟨by rw [hrax]; exact hrun, hls.img, hls.vok, hls.vacc, hls.grow, hls.len, ⟨hls.memo.1, hput⟩, hls.stamps, hls.live, (fixN_putK _ _ _ _).trans hls.fix⟩)))) ?_
    rw [h14, h15] at hm
    xsep hm

set_option maxHeartbeats 1000000 in
theorem r_out {k : Nat} (hk : XInfixAt code_gnh k) (V : Tables2) (mk dd : Nat) (x : AbnArgs V) (pl : BitVec 64) (R : SepProp)
    (ra : Int64) (t : MachineData) (r : Nat) (ls : LS V) :
    (cuts V mk dd x pl R ra t).Region (OutW V mk dd x R ra t) (.out r ls) := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc, hhd, hcut, hacc,
    hwA, hnw, hstk, hiok, hd64⟩, hrun, hrax, hr32, hls⟩ := hpre
  simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hrs, hws⟩ := stack_top hstk (n := 40) (by lia)
  rw [← hsp] at hrs hws
  rw [ht]
  xnormt
  as_aux_lemma =>
    xrun hk
    xcut (.out2 r ls)
    · refine ⟨⟨?_, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc, hhd, hcut, hacc,
        hwA, hnw, hstk, hiok, hd64⟩, rfl, rfl, rfl, hrun, hrax, hr32, hls⟩
      rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · simp only [Mem2L, Pushed2, LSCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
      rw [ht, out_region3 _ (by lia) hd64, ← h14, ← h15]
      xnormt
      xsep hm

set_option maxHeartbeats 1000000 in
theorem r_outA {k : Nat} (hk : XInfixAt code_gnh k) (V : Tables2) (mk dd : Nat) (x : AbnArgs V) (pl : BitVec 64) (R : SepProp)
    (ra : Int64) (t : MachineData) (r : Nat) (ls : LS V) :
    (cuts V mk dd x pl R ra t).Region (OutW V mk dd x R ra t) (.outA r ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc, hhd, hcut, hacc,
    hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hrun, hrax, hr32, hls⟩ := hpre
  simp only [Mem3, Pushed3, LSCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hrs, hws⟩ := stack_top hstk (n := 24) (by lia)
  rw [← hsp] at hrs hws
  rw [ht]
  xnormt
  as_aux_lemma =>
    xrun hk
    xcut (.out2 r ls)
    · refine ⟨⟨?_, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc, hhd, hcut, hacc,
        hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp, rfl, hrun, hrax, hr32, hls⟩
      show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec - 16#64
      rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · simp only [Mem2L, Pushed2, LSCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
      rw [ht, out_region1 _ (by lia) hd64, ← h14, ← h15]
      xnormt
      xsep hm

end ConLecheX86.F2.Prove.Walk.AbsGnH
