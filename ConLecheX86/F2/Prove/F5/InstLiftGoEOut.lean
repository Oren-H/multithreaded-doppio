import ConLecheX86.F2.Prove.F5.InstLiftGoECuts
import ConLecheX86.F2.Prove.Walk.KeyRule

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F5.InstLift.Go.E

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift ConLecheX86.Prove.F5.InstLift.Go

variable [XHost]

set_option maxHeartbeats 1000000 in
theorem r_out {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go_e k) (V : Tables2) (mk dd : Nat) (x : GoArgs V) (pl : BitVec 64) (hpl : PlOK pl)
    (R : SepProp) (ra : Int64) (t : MachineData) (r : Nat) (ls : LS V) :
    (cuts V mk dd x pl R ra t).Region (OutE V mk dd x R ra t) (.out r ls) := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hlimr, hlim48, hh32, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64, htop, hcs, hracc, hls0⟩, hrun, hrax, hr32, hls⟩ := hpre
  obtain ⟨i, hi, rfl⟩ := hpl
  have hwN : WrOK (s.regs.r14.toBitVec + Walk.Wn.oWn) (8 * Walk.Wn.wnWords) := by rw [h14]; exact hwA.2.1
  have hwK : ConLecheX86.Hand.Kept.WkTab.WkAcc s.regs.r14.toBitVec := by rw [h14]; exact hwA.2.2.2
  have hres : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = r := by rw [BitVec.toNat_setWidth, hrax]; exact Nat.mod_eq_of_lt hr32
  have hm2 := il_out_memo hiok.wf (il_vsOK hcs) hhd hh32 (Nat.le_refl satLbr) hrun hls.img.wf hls.memo hi hres
  simp only [Mem, Pushed, LSCells, ILCells, ILRange]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hrs, hws⟩ := il_stack_top hstk (n := 40) (by lia)
  rw [← hsp] at hrs hws
  rw [ht]
  xnormt
  as_aux_lemma =>
    xstep 6
    refine Walk.Wn.Key.wpS_putK (c := ls.gen.nst) (i := i) (F := ?F) (S := s.regs.r14.toBitVec) rfl hls.memo.1.ok hi ?hcx hwN hwK ?hF ?_
    case hcx => rfl
    case hF => xent
    xrun hk
    xend
    refine go_ret (by show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64; rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept (by lia) ?_
    rw [ht, il_region5 _ (by lia) hd64]
    refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left (post_of (ls := ⟨ls.st, ls.img, ls.vi, putGen ls.gen i (eKey x t) (BitVec.setWidth 32 s.regs.rax.toBitVec), ls.ws⟩) (by rw [hrax]; exact hrun)
        ⟨hls.img, hls.vok, hls.vacc, hls.grow, hls.ext, hls.len, hm2, hls.stamps, hls.live⟩)))) ?_
    rw [h14, h15] at hm
    simp only [LSCells, ILCells, ILRange, putGen]
    xsep hm

end ConLecheX86.F2.Prove.F5.InstLift.Go.E
