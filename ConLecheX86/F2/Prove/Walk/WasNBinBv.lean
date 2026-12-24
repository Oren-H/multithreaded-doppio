import ConLecheX86.F2.Prove.Walk.WnGBinBv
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
theorem r_binBv {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.WnWasCode.code_inst_rev_was_n k) {V : Tables2}
    {dm dd : Nat} (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (lam : Bool) (b : Nat) (c : St V)
    (ty' : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.binBv lam b c ty') := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hbx, hrbp, hd1, hr12, hdi, ⟨ty, hv⟩, ⟨hcutB, ⟨i, hvi⟩, hdecB⟩,
    hcont, hty', hc⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA, -⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only [MachineData.noMem] at hdi32 hdec hbpL hcut hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨eb, heb⟩ := Option.isSome_iff_exists.mp hdecB
  have hbd : Bnd x.r (s.regs.rbp.toBitVec.toNat + x.b) eb := by
    obtain ⟨-, -, -, ⟨eb0, heb0⟩⟩ := ConLecheX86.F2.Prove.Walk.GoM.kids_bin hdec hv
    rw [hrbp]
    exact hc.noLPb hargs hv (kid_binR lam ty b) heb0 heb
  obtain ⟨et, het⟩ := Option.isSome_iff_exists.mp hty'
  have hb32 : b < 2 ^ 32 := handle_lt32 hc.ok.wf heb
  have ht32 : ty' < 2 ^ 32 := handle_lt32 hc.ok.wf het
  obtain ⟨vb, hvb, -, hflb, hspanb⟩ := node_at hc.ok heb
  rw [hvi] at hvb
  cases hvb
  have hd1' : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hrbp]; exact hd1
  have hnb : lbrCut c.st b s.regs.rbp.toBitVec.toNat = false := by rw [hrbp]; exact hcutB
  obtain ⟨hdi', hi16⟩ := bvar_facts hc.ok.wf hvi hnb hd1'
  have hfl' : u64At c.img.us (s.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 i := by rw [hdi]; exact hflb.1
  have hw2 : s.regs.rdi.toBitVec.toNat + 6 ≤ c.img.us.length := by
    have := hspanb; simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ↓reduceIte] at this; lia
  have hw3 : s.regs.rdi.toBitVec.toNat + 2 + 1 < c.img.us.length := by lia
  have hrA' : RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) := hrA
  have hsac := StoreAcc2.of_grow hsa hc.grow
  rw [← h14, ← h15] at hsac
  have hS := hsac.state
  have hB := hsac.arena
  obtain ⟨hj', hsh⟩ := hc.var hargs hvi heb hbd hdi'
  have hjn : x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat) < x.vs.length := by lia
  have hag := rbin_args_get x hjn
  obtain ⟨Ew, hEw⟩ : ∃ Ew, c.st.decodeE (x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32).toNat = some Ew := rbin_arg_dec hc.args hag
  simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
  rw [← h14, ← h15, ← hsp]
  xstep 1
  refine wpS_var (us := c.img.us) (vs := x.vs) (top := x.top) (i := i) (by xent) (by xent) (by xent) hB hS hrA' htop hw3 hfl' hdi' hi16 (by lia) ?_
  obtain ⟨vw, hvw⟩ : ∃ vw, x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32 = vw := ⟨_, rfl⟩
  rw [hvw] at hEw hag ⊢
  have hvw32 := vw.isLt
  have hen : Enter x b (t.regs.rbp.toBitVec.toNat + 1) c.st vw.toNat c.st :=
    enter_bvar_arg hcutB hvi (by rw [← hrbp]; exact hj') hkn (args_size x ▸ Nat.le_refl _) (by rw [← hrbp]; exact hag) (Or.inr (hsh _ hag _))
      (by rw [← hrbp]; exact hdi')
  xrun hk
  xcut (.binB lam c ty' vw.toNat)
  · refine ⟨⟨by rw [hsp], h13, h14, h15, hdf, hkept⟩, hg, hbx, hr12, ?_, ⟨ty, b, hv⟩, fun r st3 hmk => hcont _ _ _ _ hen hmk, hty', by rw [hEw]; rfl, hc⟩
    simp only [BitVec.toNat_setWidth]; lia
  · rw [hsp, h14, h15] at hm
    simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
    xsep hm

end ConLecheX86.F2.Prove.Walk.GoN.Was
