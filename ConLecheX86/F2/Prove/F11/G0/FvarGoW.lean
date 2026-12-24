import ConLecheX86.F2.Prove.F11.G0.FvarGo
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.G0.FvarGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0

open ConLecheX86.Prove.F11.G0.Fvar ConLecheX86.Prove.F11.G0.FvarGo

open ConLecheX86.F2.Prove.F11.G0.FvarRangeCode
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc Place IsPlace oWn wnWords wnSlots keyP nKey nRes numW wpS_nload)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Says Memo KLookRuns putK wpS_ask0 wpS_putK wpS_lookK)

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_write {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KWalk) (R : SepProp) (ra : Int64)
    (t : MachineData) (r : Nat) (w : NumSt) (pl : Place) :
    (cuts n x R ra t).Region (Fin n x R ra t) (.write r w pl) := by
  xenter hk
  unfold Frame EntryOK at hpre
  obtain ⟨⟨hsp, hbp, hbx, h13, h14, h15, hdf, hkept, ⟨hal, hargs, hacc, hg⟩, hfv⟩, hr12, hr, haf, hpl⟩ := hpre
  obtain ⟨hwf, har, hn, h32, hve, hwk⟩ := id hargs
  obtain ⟨hB, hS4, hNA, hSA⟩ := id hacc
  obtain ⟨hmm, hslack⟩ := id hwk
  obtain ⟨hwT, -, hwW⟩ := id hNA
  have hlo32 : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hr8 := t.regs.rsp.toBitVec.isLt
  have hWs : WrOK s.regs.rsp.toBitVec 32 := hSA.2.2.within (by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have hRs : RdOK s.regs.rsp.toBitVec 32 := RdOK.of_wr hWs
  rw [← h14] at hS4 hwT hwW
  have hS3640 : RdOK (s.regs.r14.toBitVec + 3640#64) 4 := RdOK.of_wr (hS4.sub 3640 4 (by decide))
  have hko := ConLecheX86.F2.Prove.Walk.Wn.keyP_of h32 (Nat.zero_le 65535) hmm.pos hmm.ok.num
  have hkey : s.regs.rbp.toBitVec + BitVec.setWidth 64 (numW w.num) <<< 32 = keyA x t := by
    unfold numW
    rw [BitVec.add_comm, haf.memo.num]
    exact ConLecheX86.F2.Prove.Walk.Wn.keyP_reg0 hmm.pos hmm.ok.num h32 (by rw [hbp])
  have haf' : KAfter (FvQ x.st x.c.num) x.c (putK w pl (keyA x t) (BitVec.setWidth 32 s.regs.r12.toBitVec)) :=
    haf.put hpl hko (Says.mkP h32 (Nat.zero_le _) hmm.pos hmm.ok.num (by
      show (BitVec.setWidth 32 s.regs.r12.toBitVec).toNat = _
      rw [BitVec.toNat_setWidth, hr12, hr]))
  rw [frameMem_at hsp]
  simp only [KWalkCells]
  rw [← h14]
  have hrd : X86WP.MemRd (Satisfies (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ pl.off) ∗
      ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws ∗ (((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ NumCells s.regs.r14.toBitVec w) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat)) ∗ R))) (s.regs.r14.toBitVec + 3640#64) .W32 (numW w.num) :=
    MemRd.of_pts32 (F := _) (by unfold NumCells; xent)
  xstep 6
  rw [hkey]
  generalize keyA x t = K at haf' ⊢
  refine wpS_putK (c := w) (i := pl) (F := ?F) (S := s.regs.r14.toBitVec) rfl haf.memo.ok hpl rfl hwT hwW ?hF ?_
  case hF => xent
  xrun hk
  xend
  refine go_ret _ ?_ hdf ⟨hbx, rfl, rfl, h13, h14, h15⟩ hkept haf' ?_ (frameMem_ret (w := putK w pl K (BitVec.setWidth 32 s.regs.r12.toBitVec)) (i := pl) hlo32 ?_)
  · show s.regs.rsp.toBitVec + 32#64 = _
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · show s.regs.r12.toBitVec.toNat = _
    rw [hr12]; exact hr
  · rw [frameMem_at hsp]
    simp only [KWalkCells]
    rw [← h14]
    xsep hm

end ConLecheX86.F2.Prove.F11.G0.FvarGo
