import ConLecheX86.F2.Prove.Walk.WnGDefs
import ConLecheX86.F2.Prove.Walk.WnRule
import ConLecheX86.Hand.Memo.TagByte
import ConLecheX86.F2.Prove.Walk.WnGBase
import ConLecheX86.F2.Prove.Walk.WnWay
import ConLecheX86.F2.Prove.Walk.VarRead
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.WnGCuts
import ConLecheX86.F2.Prove.Walk.GoMemoLemmas
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NInvQ Bnd FitsQ OldOK NumCells numW keyN slotN nPut nKey nRes wnWords wnSlots oWn)
open ConLecheX86.F2.Prove.Walk.GoM (addr_sub any_absorb cut_of_jbe fold2 frame2 nocut_of_jbe node_at stack_kid tag_of_eq view_tag1)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

omit [XHost] in
theorem args_get' {V : Tables2} (x : GoMArgs V) {i : Nat} (hi : i < x.vs.length) :
    x.args[i]? = some (x.vs.getD i 0#32).toNat := by
  simp [GoMArgs.args, List.getD_eq_getElem?_getD, hi]

set_option maxHeartbeats 8000000 in
theorem r_bvar {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.WnCode.code_inst_rev_go_n k) {V : Tables2}
    {dm dd : Nat} (x : GoMArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem)
    (hstk : StackOK dd t) (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) .bvar := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hbp, -, -⟩, htag⟩ := hpre
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -, hrest⟩ :=
    id hargs
  simp only [MachineData.noMem] at hdi32 hdec hsi1 hcut hrsp
  xstep 1
  obtain ⟨hbx, -, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hsa, hva, hwW, hrA, -⟩ := id hacc
  simp only [MachineData.noMem] at hsa hva
  have hc0 : StOK x t.regs.r14.toBitVec (ConLecheX86.F2.Prove.Walk.GoN.St.init x) :=
    ConLecheX86.F2.Prove.Walk.GoN.StOK.init hargs hva
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.state
  have hwB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hsa.arena
  have hsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hsw : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd + 8) := by rw [hsp']; exact hstk.2
  have hsr : RdOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd + 8) := by rw [hsp']; exact hstk.1
  obtain ⟨v, hv, htg, hfl, hspan⟩ := node_at hok hdec
  obtain ⟨i, rfl⟩ := view_tag1 (tag_of_eq (by omega) htg htag)
  obtain ⟨hdi', hi16⟩ := bvar_facts hok.wf hv hcut hsi1
  rw [← hdi] at hdec hv htg hfl hspan hdi32 hcut
  rw [← hbp] at hsi1 hdi' hcut
  have hw2 : s.regs.rdi.toBitVec.toNat + 6 ≤ x.img.us.length := by
    have := hspan; simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ↓reduceIte] at this; omega
  have hw3 : s.regs.rdi.toBitVec.toNat + 2 + 1 < x.img.us.length := by omega
  have hfl' : u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 i := hfl
  have hrA' : RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) := hrA
  obtain ⟨hj', hsh⟩ := hc0.var hargs hv hdec (by rw [hbp]; exact hrest.1.1) hdi'
  have hjn : x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat) < x.vs.length := by omega
  have hag := args_get' x hjn
  simp only [cellsAt, ConLecheX86.F2.Prove.Walk.GoN.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
  rw [← h14, ← h15, ← hsp']
  refine wpS_var (us := x.img.us) (vs := x.vs) (top := x.top) (i := i) (by xent) (by xent) (by xent) hwB hwS hrA' htop hw3 hfl' hdi' hi16 (by omega) ?_
  obtain ⟨vw, hvw⟩ : ∃ vw, x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32 = vw := ⟨_, rfl⟩
  rw [hvw] at hag ⊢
  have hvw32 := vw.isLt
  xrun hk
  xend
  refine go_ret (v := ra.toBitVec) hdd (ConLecheX86.F2.Prove.Walk.GoN.St.init x) ?_ hdf hsaved hkept ?_ hc0 ?_
  · show s.regs.rsp.toBitVec + 8#64 = _
    rw [hsp']
  · show Run x t (BitVec.setWidth 64 vw).toNat x.st
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    exact go_bvar_arg (by rw [← hdi]; exact hv) (by rw [← hbp]; exact hj') hkn (args_size x ▸ Nat.le_refl _) (by rw [← hbp]; exact hag)
      (Or.inr (hsh _ hag _)) (by rw [← hbp]; exact hdi')
  · rw [hsp', h14, h15] at hm
    simp only [cellsAt, ConLecheX86.F2.Prove.Walk.GoN.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
    xsep hm

end ConLecheX86.F2.Prove.Walk.GoN
