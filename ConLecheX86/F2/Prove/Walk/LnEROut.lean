import ConLecheX86.F2.Prove.Walk.LnECuts
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Ln.E
open ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Ln
open ConLecheX86.F2.Prove.Walk.LnCode

variable [XHost]

set_option maxHeartbeats 1000000 in
theorem r_out {k : Nat} (hk : XInfixAt code k) {dd : Nat} (x : LnEArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hx : Ctx dd x t) (nst : Wn.NumSt) :
    (cuts dd x R ra t).Region (LnEPost dd x R ra t) (.out nst) := by
  xenter hk
  obtain ⟨h3, hself, hw⟩ := hpre
  obtain ⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept, hge, hbx⟩ := h3
  have hdd := hx.room hge
  have hlim := hx.lim
  have hd64 := hx.d64
  have hh32 : ConLecheX86.Prove.Walk.LiftGo.hOf t < 2 ^ 32 := hx.h32
  have hbx' : s.regs.rbx.toBitVec.toNat = ConLecheX86.Prove.Walk.LiftGo.hOf t := by rw [hbx]
  have hwN : WrOK (s.regs.r14.toBitVec + Wn.oWn) (8 * Wn.wnWords) := by rw [h14]; exact hx.wr.1
  have hwK : ConLecheX86.Hand.Kept.WkTab.WkAcc s.regs.r14.toBitVec := by rw [h14]; exact hx.wr.2.2
  have hres : (BitVec.setWidth 32 s.regs.rbx.toBitVec).toNat = ConLecheX86.Prove.Walk.LiftGo.hOf t := by
    rw [BitVec.toNat_setWidth, hbx']; exact Nat.mod_eq_of_lt hh32
  have hm2 : LnMemo x.amount x.st x.nst (Wn.Key.putK nst x.pl (keyE x t) (BitVec.setWidth 32 s.regs.rbx.toBitVec)) := hw.memo.put hx.nw (e := ConLecheX86.Prove.Walk.LiftGo.hOf t) (d := 65535) (r := BitVec.setWidth 32 s.regs.rbx.toBitVec) hh32 (Nat.le_refl _)
    (by unfold LiftNP; rw [hres]; exact hself)
  simp only [Mem3, Cells, LnCells]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hrs, hws⟩ := stack_top hx.stk (n := 24) (by lia)
  have e24 : t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec := by rw [hsp]
  rw [e24] at hrs hws
  rw [ht]
  xnormt
  as_aux_lemma =>
    xstep 5
    refine Wn.Key.wpS_putK (c := nst) (i := x.pl) (F := ?F) (S := s.regs.r14.toBitVec) rfl hw.memo.1.ok hx.nw ?hcx hwN hwK ?hF ?_
    case hcx => rfl
    case hF => xent
    xrun hk
    xend
    refine e_ret (by show s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8#64; rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      hdf ⟨rfl, hbp, h12, h13, h14, h15⟩ hkept (by lia) ?_ hself ⟨hm2⟩ ?_
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth]
      rw [hbx']
      show _ = ConLecheX86.Prove.Walk.LiftGo.hOf t
      lia
    · rw [ht, room3 _ (by lia) hd64]
      rw [h14, h15] at hm
      simp only [Cells, LnCells]
      xnormt
      xsep hm

end ConLecheX86.F2.Prove.Walk.Ln.E
