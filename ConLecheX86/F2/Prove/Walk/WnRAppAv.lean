import ConLecheX86.F2.Prove.Walk.WnBAppAv
import ConLecheX86.F2.Prove.Walk.WnRBase
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN.B.R
open ConLecheX86.F2.Prove.Walk.GoN.Q (frame1 fold1 swk_call1 ret_end)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NInvQ Bnd FitsQ OldOK NumCells numW keyN slotN nPut nKey nRes wnWords wnSlots oWn)
open ConLecheX86.F2.Prove.Walk.GoM (any_absorb bvar_noLP cut_of_jbe enter_bvar_arg nocut_of_jbe node_at node_span stack_kid stage_word tag_of_eq view_tag1 wpS_open2')
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

set_option maxHeartbeats 8000000 in
theorem r_appAv {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.SpineCode.code_inst_rev_go_r k) {V : Tables2}
    {dm dd : Nat} (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64)
    (hcr : ClassRoom dm dd t.regs.rsp.toBitVec.toNat x.img.us t.regs.rdi.toBitVec.toNat) (hfr : 48 + dm ≤ dd ∧ 48 + dm ≤ t.regs.rsp.toBitVec.toNat) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (a : Nat) (c : St V) (f' : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.appAv a c f') := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hbx, hdi, ⟨fA, hvN⟩, ⟨hcutA, ⟨i, hvA⟩, hdA⟩, hcont, hf', hc⟩ :=
    hpre
  obtain ⟨hsa, hva, hwW, hrA, -⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only at hdi32 hdec hsi1 hcut hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hfr.1; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨Ea, hEa⟩ := Option.isSome_iff_exists.mp hdA
  obtain ⟨-, -, -, ⟨ea0, hea0⟩⟩ := ConLecheX86.F2.Prove.Walk.GoM.kids_app hdec hvN
  have hbA := hc.noLP hargs hvN (Or.inr rfl) hea0 hEa
  obtain ⟨v, hv, -, hfl, hspan⟩ := node_at hc.ok hEa
  rw [hvA] at hv; cases hv
  obtain ⟨hdi', hi16⟩ := bvar_facts hc.ok.wf hvA hcutA hsi1
  subst hdi
  rw [← hbp] at hsi1 hdi' hcutA hcont
  obtain ⟨ef, hEf'⟩ := Option.isSome_iff_exists.mp hf'
  have hsa' := hsa.of_grow hc.grow
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa'.state
  have hB : RdOK s.regs.r15.toBitVec (4 * c.img.us.length) := by rw [h15]; exact hsa'.arena
  have hw2 : s.regs.rdi.toBitVec.toNat + 6 ≤ c.img.us.length := by
    have := hspan; simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ↓reduceIte] at this; lia
  have hw3 : s.regs.rdi.toBitVec.toNat + 2 + 1 < c.img.us.length := by lia
  have hfl' : u64At c.img.us (s.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 i := hfl.1
  have hrA' : RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) := hrA
  obtain ⟨hj', hsh⟩ := hc.var hargs hvA hEa (by rw [hbp]; exact hbA) hdi'
  have hjn : x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat) < x.vs.length := by lia
  have hag := app_args_get x hjn
  obtain ⟨Ew, hEw⟩ : ∃ Ew, c.st.decodeE (x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32).toNat = some Ew := app_arg_dec hc.args hag
  simp only [frame1, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15, ← hsp]
  xstep 1
  refine wpS_var (us := c.img.us) (vs := x.vs) (top := x.top) (i := i) (by xent) (by xent) (by xent) hB hS hrA' htop hw3 hfl' hdi' hi16 (by lia) ?_
  xrun hk
  xcut (.appA c f' (x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32).toNat)
  · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hbx, MkApp.zext_toNat _, ?_, hf', by rw [hEw]; rfl, hc⟩
    intro r st3 hm
    exact hcont _ _ r st3 (enter_bvar_arg hcutA hvA hj' hkn (args_size x ▸ Nat.le_refl _) hag (Or.inr (hsh _ hag _))) hm
  · rw [hsp, h14, h15] at hm
    simp only [frame1, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
    xsep hm

end ConLecheX86.F2.Prove.Walk.GoN.B.R
