import ConLecheX86.F2.Prove.Walk.LnEnds
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.Ln
open ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.LnCode

variable [XHost]

set_option maxHeartbeats 1000000 in
theorem r_out {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (x : LnArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (r : Nat) (ls : LS V) :
    (cuts V mk dd x R ra t).Region (LnPost V mk dd x R ra t) (.out r ls) := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64⟩, hrun, hrax, hr32, hls⟩ := hpre
  have hwN : WrOK (s.regs.r14.toBitVec + Wn.oWn) (8 * Wn.wnWords) := by rw [h14]; exact hwA.1
  have hwK : ConLecheX86.Hand.Kept.WkTab.WkAcc s.regs.r14.toBitVec := by rw [h14]; exact hwA.2.2
  have hres : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = r := by rw [BitVec.toNat_setWidth, hrax]; exact Nat.mod_eq_of_lt hr32
  have hm2 : LnMemo x.amount ls.st x.nst (Wn.Key.putK ls.nst x.pl (keyOf x t) (BitVec.setWidth 32 s.regs.rax.toBitVec)) := hls.memo.put hnw (e := hOf t) (d := cOf t) (r := BitVec.setWidth 32 s.regs.rax.toBitVec) hh32 (Nat.le_of_lt hc)
    (by unfold LiftNP; rw [hres]; exact Stable.of_run hiok.wf hhd hrun (Ext.refl _) hls.img.wf)
  simp only [Mem5, Pushed5, LSCells, LnCells, slotAddr]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hrs, hws⟩ := stack_top hstk (n := 40) (by lia)
  rw [← hsp] at hrs hws
  rw [ht]
  xnormt
  as_aux_lemma =>
    xstep 6
    refine Wn.Key.wpS_putK (c := ls.nst) (i := x.pl) (F := ?F) (S := s.regs.r14.toBitVec) rfl hls.memo.1.ok hnw ?hcx hwN hwK ?hF ?_
    case hcx => rfl
    case hF => xent
    xrun hk
    xend
    refine go_ret (by show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64; rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept (by lia) ?_
    rw [ht, region5 _ (by lia) hd64]
    refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left (post_of ls.st ls.img ls.vi _
        ⟨by rw [hrax]; exact hrun, hls.img, hls.vok, hls.vacc, hls.grow, hm2⟩)))) ?_
    rw [h14, h15] at hm
    simp only [LnCells]
    xsep hm

end ConLecheX86.F2.Prove.Walk.Ln
