import ConLecheX86.F2.Prove.Walk.WnGBinTv
import ConLecheX86.F2.Prove.Walk.WnGBinBase
import ConLecheX86.F2.Prove.Walk.VarRead
import ConLecheX86.F2.Prove.Walk.WasNCuts
import ConLecheX86.F2.Prove.Walk.WasNBase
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
open ConLecheX86.F2.Prove.Walk.GoM (BvKid any_absorb binNode bvar_noLP cut_of_jbe cut_of_ne enter_bvar_arg eq_of_range frame2 frame5 hot_call kid_binL kid_binR nocut_of_eq nocut_of_jbe node_at node_span range_of_eq stack_kid stage_tag tag_of_eq units_pos' view_tag1)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM
variable [XHost]

set_option maxHeartbeats 8000000 in
theorem r_binTv {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.WnWasCode.code_inst_rev_was_n k) {V : Tables2}
    {dm dd : Nat} (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (lam : Bool) (ty b : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.binTv lam ty b) := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hbx, hbp, hdi, hv, hcutT, ⟨i, hvi⟩, hdecT⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA, -⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only [MachineData.noMem] at hdi32 hdec hbpL hcut hrsp hsa hva
  have hc0 : StOK x t.regs.r14.toBitVec (St.init x) := StOK.init hargs hva
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hth, hbh, ⟨et, het⟩, ⟨eb, heb⟩⟩ := ConLecheX86.F2.Prove.Walk.GoM.kids_bin hdec hv
  have ht32 : ty < 2 ^ 32 := handle_lt32 hok.wf het
  obtain ⟨vt, hvt, -, hflt, hspant⟩ := node_at hok het
  rw [hvi] at hvt
  cases hvt
  have hbpB : s.regs.rbp.toBitVec = t.regs.rbp.toBitVec := by rw [hbp]
  have hbpL' : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hbpB]; exact hbpL
  have hnt : lbrCut x.st ty s.regs.rbp.toBitVec.toNat = false := by rw [hbpB]; exact hcutT
  obtain ⟨hdi', hi16⟩ := bvar_facts hok.wf hvi hnt hbpL'
  have hfl' : u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 i := by rw [hdi]; exact hflt.1
  have hw2 : s.regs.rdi.toBitVec.toNat + 6 ≤ x.img.us.length := by
    have := hspant; simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ↓reduceIte] at this; lia
  have hw3 : s.regs.rdi.toBitVec.toNat + 2 + 1 < x.img.us.length := by lia
  have hrA' : RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) := hrA
  have hsa' := hsa
  rw [← h14, ← h15] at hsa'
  have hS := hsa'.state
  have hB := hsa'.arena
  obtain ⟨hj', hsh⟩ := hc0.var hargs hvi het (hc0.noLP hargs hv (kidS_bin lam ty b) het het) (by rw [← hbp]; exact hdi')
  rw [← hbp] at hj' hsh
  have hjn : x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat) < x.vs.length := by lia
  have hag := rbin_args_get x hjn
  obtain ⟨Ew, hEw⟩ : ∃ Ew, x.st.decodeE (x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32).toNat = some Ew := rbin_arg_dec hAD hag
  simp only [frame5, cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
  rw [← h14, ← h15, ← hsp]
  xstep 1
  refine wpS_var (us := x.img.us) (vs := x.vs) (top := x.top) (i := i) (by xent) (by xent) (by xent) hB hS hrA' htop hw3 hfl' hdi' hi16 (by lia) ?_
  obtain ⟨vw, hvw⟩ : ∃ vw, x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32 = vw := ⟨_, rfl⟩
  rw [hvw] at hEw hag ⊢
  have hvw32 := vw.isLt
  xrun hk
  xcut (.binT lam ty b (St.init x) vw.toNat)
  · refine ⟨⟨by rw [hsp], h13, h14, h15, hdf, hkept⟩, hg, hbx, hbp, ?_, hv, ?_, hc0⟩
    · simp only [BitVec.toNat_setWidth]; lia
    · exact enter_bvar_arg hcutT hvi (by rw [← hbp]; exact hj') hkn (args_size x ▸ Nat.le_refl _) (by rw [← hbp]; exact hag) (Or.inr (hsh _ hag _))
        (by rw [← hbp]; exact hdi')
  · rw [hsp, h14, h15] at hm
    simp only [frame5, cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
    xsep hm

end ConLecheX86.F2.Prove.Walk.GoN.Was
