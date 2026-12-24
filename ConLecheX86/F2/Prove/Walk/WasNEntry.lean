import ConLecheX86.F2.Prove.Walk.WnGEntry
import ConLecheX86.F2.Prove.Walk.WasNDefs
import ConLecheX86.F2.Prove.Walk.WnRule
import ConLecheX86.Hand.Memo.TagByte
import ConLecheX86.F2.Prove.Walk.WasNBase
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.WasNCuts
import ConLecheX86.F2.Prove.Walk.GoMemoLemmas
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Walk.WnWasCode
import ConLecheX86.F2.Prove.Walk.WasNWay
open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN.Was
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NInvQ Bnd FitsQ OldOK NumCells numW keyN slotN nPut nKey nRes wnWords wnSlots oWn)
open ConLecheX86.F2.Prove.Walk.GoM (node_at units_pos')
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.WnWasCode.code_inst_rev_was_n k) {V : Tables2} {dm dd : Nat}
    (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hown⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hsa, hva, hwW, hrA, hwT, -⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, hr13, hrest⟩ := id hargs
  simp only [MachineData.noMem] at hdi32 hdec hsi1 hcut hrsp hsa hva hwT
  have hc0 : StOK x t.regs.r14.toBitVec (St.init x) := StOK.init hargs hva
  have hsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  obtain ⟨hno, hnum, hg1, hni, hold⟩ := hc0.memo
  have hkey : s.regs.r13.toBitVec + s.regs.rdi.toBitVec = keyOf x t := by
    rw [h13, hdi]; exact ConLecheX86.F2.Prove.Walk.Wn.keyN_add hdi32 hsi1 hg1 (hnum ▸ hno.num) (hr13 rfl) rfl
  have hj := ConLecheX86.F2.Prove.Walk.Wn.slotW_lt (t.regs.rbp.toBitVec <<< 32 + t.regs.rdi.toBitVec)
  have hpk : s.regs.rbp.toBitVec <<< 32 + s.regs.rdi.toBitVec = t.regs.rbp.toBitVec <<< 32 + t.regs.rdi.toBitVec := by rw [hsi, hdi]
  have hrR : RdOK s.regs.rsp.toBitVec 8 := by
    have := hstk.1.sub dd 8 (by lia)
    rwa [BitVec.sub_add_cancel, ← hsp'] at this
  have hwT' : WrOK (s.regs.r14.toBitVec + oWn) (8 * wnWords) := by rw [h14]; exact hwT
  simp only [cellsAt, WalkCellsM, WalkCells]
  rw [← h14, ← h15]
  obtain ⟨K, hK⟩ : ∃ K : BitVec 64, K = keyOf x t := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Nat, J = ConLecheX86.F2.Prove.Walk.Wn.slotW (t.regs.rbp.toBitVec <<< 32 + t.regs.rdi.toBitVec) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : BitVec 64, Y = BitVec.ofNat 64 (2 * J) := ⟨_, rfl⟩
  rw [← hK] at hkey
  rw [← hJ] at hj
  xstep 8
  rw [hkey, BitVec.add_comm s.regs.rdi.toBitVec, hpk, ConLecheX86.F2.Prove.Walk.Wn.slotW_reg, ← hJ, ← hY]
  refine ConLecheX86.F2.Prove.Walk.Wn.wpS_ncmp (c := (St.init x).ws.nst) (j := J) (F := ?F) (S := s.regs.r14.toBitVec) rfl hno.len hj hY hwT' ?hF ?_
  case hF => simp only [OldPart]; xent
  xstep 1
  ·
    xcut .miss
    · exact ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hK, by rw [hY, hJ, slotAddr, hown]; rfl⟩
    · rw [hsp', h14, h15] at hm
      simp only [cellsAt, WalkCellsM, WalkCells, OldPart]
      xsep hm
  ·
    have hke : ConLecheX86.F2.Prove.Walk.Wn.nKey (St.init x).ws.nst.wn (J) = K := by
      assumption
    refine ConLecheX86.F2.Prove.Walk.Wn.wpS_nload (c := (St.init x).ws.nst) (j := J) (F := ?F) (S := s.regs.r14.toBitVec) rfl hno.len hj hY hwT' ?hF ?_
    case hF => xent
    obtain ⟨W, hW⟩ : ∃ W : BitVec 32, W = ConLecheX86.F2.Prove.Walk.Wn.nRes (St.init x).ws.nst.wn (J) := ⟨_, rfl⟩
    rw [← hW]
    have hst : Run x t W.toNat (St.init x).st := by
      have h := hni.hit_at hj (e := t.regs.rdi.toBitVec.toNat) (d := t.regs.rbp.toBitVec.toNat) hdi32 hsi1 (by rw [hK] at hke; exact hke) hdec hrest.1.1.mine
      show instRevGoF2 _ _ _ _ _ _ _ = _
      rw [hW]
      exact (run_whole (args_size x ▸ Nat.le_refl _) hkn hok.wf hAD hdec hrest.1).trans h
    xrun hk
    xend
    refine go_ret (v := ra.toBitVec) hdd (St.init x) ?_ hdf hsaved hkept ?_ hc0 ?_
    · show s.regs.rsp.toBitVec + 8#64 = _
      rw [hsp']
    · show Run x t (BitVec.setWidth 64 W).toNat (St.init x).st
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := W.isLt; lia)]
      exact hst
    · rw [hsp', h14, h15] at hm
      simp only [cellsAt, WalkCellsM, WalkCells, OldPart]
      xsep hm

end ConLecheX86.F2.Prove.Walk.GoN.Was
