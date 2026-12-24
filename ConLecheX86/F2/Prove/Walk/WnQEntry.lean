import ConLecheX86.F2.Prove.Walk.WnQBase
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN.Q
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NInvQ Bnd FitsQ OldOK NumCells numW keyN slotN nPut nKey nRes wnWords wnSlots oWn)
open ConLecheX86.F2.Prove.Walk.GoM (any_absorb cut_of_jbe nocut_of_jbe node_at stack_kid tag_of_eq view_tag5)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.SpineCode.code_inst_rev_go_q k) {V : Tables2}
    {dm dd : Nat} (ih : GoBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t) (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hn : ∀ s, Same t s → (cuts V dd x R ra t).mem .entry s s.dmem → Runs (Kraken.Labels.label! "inst_rev_go_n") s (Post V dm dd x R ra t))
    (hr : ∀ s, Same t s → (cuts V dd x R ra t).mem .entry s s.dmem → cls x.img.us t.regs.rdi.toBitVec.toNat < 15 →
      Runs (Kraken.Labels.label! "inst_rev_go_r") s (Post V dm dd x R ra t)) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi⟩ := id hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ := id hargs
  simp only [MachineData.noMem] at hdi32 hdec hsi1 hcut hrsp hsa hva
  have hc0 : StOK x t.regs.r14.toBitVec (ConLecheX86.F2.Prove.Walk.GoN.St.init x) := ConLecheX86.F2.Prove.Walk.GoN.StOK.init hargs hva
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  have hwB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hsa.2.1
  have hsw : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd + 8) := by rw [hsp]; exact hstk.2
  have hsr : RdOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd + 8) := by rw [hsp]; exact hstk.1
  obtain ⟨v, hv, htg, hfl, hspan⟩ := node_at hok hdec
  rw [← hdi] at hdec hv htg hfl hspan hdi32
  rw [← hsi] at hsi1
  have hw3 : s.regs.rdi.toBitVec.toNat + 3 ≤ x.img.us.length := by
    have := three_le_unitsM v; (try simp only [Handle] at hspan); lia
  have hw1 : s.regs.rdi.toBitVec.toNat < x.img.us.length := by lia
  refine wpS_law (fun hmk => ?_)
  replace hmk : x.lim.toNat ≤ x.ws.nst.wk.mark.toNat := hmk
  simp only [cellsAt, ConLecheX86.F2.Prove.Walk.GoN.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_mark]
  rw [← h14, ← h15]
  xrun hk
  ·
    refine exit_runs (fun m hm => Runs.mono (hn _ ⟨hsp, hsaved, hdf, hkept, hdi, hsi⟩ ?_) (fun _ h => Or.inl h))
    rw [h14, h15] at hm
    simp only [cuts, cellsAt, ConLecheX86.F2.Prove.Walk.GoN.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_mark]
    xsep hm
  ·
    refine exit_runs (fun m hm => Runs.mono (hr _ ⟨hsp, hsaved, hdf, hkept, hdi, hsi⟩ ?_ (cls_of_byte (by rw [← hdi]; assumption))) (fun _ h => Or.inl h))
    rw [h14, h15] at hm
    simp only [cuts, cellsAt, ConLecheX86.F2.Prove.Walk.GoN.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_mark]
    xsep hm
  ·
    refine exit_runs (fun m hm => Runs.mono (hn _ ⟨hsp, hsaved, hdf, hkept, hdi, hsi⟩ ?_) (fun _ h => Or.inl h))
    rw [h14, h15] at hm
    simp only [cuts, cellsAt, ConLecheX86.F2.Prove.Walk.GoN.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_mark]
    xsep hm
  ·
    rename_i h5 hcl hlt
    have hg : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hlt; rw [← hsp]; exact Nat.le_trans hmk hlt
    have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; lia
    have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
    xrun hk
    obtain ⟨f, a, rfl⟩ := view_tag5 (tag_of_eq (by lia) htg (by first | exact h5 | exact byte64_eq h5))
    obtain ⟨hfh, hah, ⟨ef, hef⟩, ⟨ea, hea⟩⟩ := ConLecheX86.F2.Prove.Walk.GoM.kids_app hdec hv
    have hf32 : f < 2 ^ 32 := handle_lt32 hok.wf hef
    have hfw : f < x.img.us.length := by
      have := (MkApp.kid_facts2 hok (by rw [hef]; rfl)).2.1; lia
    have heq : BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32) = BitVec.ofNat 64 f :=
      BitVec.eq_of_toNat_eq (by rw [GoP.kid_val hfl.1 hf32, BitVec.toNat_ofNat]; lia)
    rw [heq]
    have ef32 : (BitVec.ofNat 64 f).toNat = f := by rw [BitVec.toNat_ofNat]; lia
    xrun hk
    ·
      rename_i hlt
      rw [ef32] at hlt ⊢
      have hcf := cut_of_jbe hok hef hsi1 rfl hlt
      xcut (.appFc f a)
      · refine ⟨⟨by rw [hsp], hsi, h12, h13, h14, h15, hdf, hkept⟩, hg, hdi, ef32, by rw [← hdi]; exact hv,
          by rw [← hsi]; exact hcf⟩
      · rw [hbx, hsp, h14, h15] at hm
        simp only [frame1, cellsAt, ConLecheX86.F2.Prove.Walk.GoN.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_mark]
        xsep hm
    ·
      rename_i hlt
      rw [ef32] at hlt ⊢
      have hnc := nocut_of_jbe hok hef hsi1 rfl hlt
      refine kid_call1 (x := x) (c := ConLecheX86.F2.Prove.Walk.GoN.St.init x) (E := ef)
        (F := (s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec ∗ s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ R)
        ih (by xtgt) (by lia) hdd ⟨by lia, by
          show dm ≤ (s.regs.rsp.toBitVec - 8#64 - 8).toNat
          rw [hsp]
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)⟩
        ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_ ?_
      · simp only [cellsAt, ConLecheX86.F2.Prove.Walk.GoN.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_mark]
        xent
      · show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · refine kid_args hargs hc0 (hc0.noLP hargs (v := .app f a) (hdi ▸ hv) (Or.inl rfl) hef hef) (by first | rfl | exact hbp | (simp only [callEntry, MachineData.noMem]; exact hbp)) ?_ ?_ ?_ ?_ ?_
        · show (BitVec.ofNat 64 f).toNat < 2 ^ 32
          lia
        · show x.st.decodeE (BitVec.ofNat 64 f).toNat = some ef
          rw [ef32]; exact hef
        · exact hsi1
        · show lbrCut x.st (BitVec.ofNat 64 f).toNat s.regs.rbp.toBitVec.toNat = false
          rw [ef32]; exact hnc
        · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8#64 - 8).toNat →
            (s.regs.rsp.toBitVec - 8#64 - 8).toNat + 48 + dm ≤ dd - 16 + x.lim.toNat
          have := hrsp hg
          rw [hsp]
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · exact kid_acc hacc hc0 h14 h15
      · exact stack_kid hstk (j := 16) (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      · intro ra' a' s' h1 h2 h3 h4 h5 hm'
        subst h1
        exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4
          (ConLecheX86.F2.Prove.Walk.GoM.Kept.trans' hkept h5) (any_absorb (any_absorb hm'))))
      · intro s' c' hpc g14 g15 gdf hc' hl hm'
        rw [ef32, hsi] at hl
        rw [h14] at hc'
        refine Runs.done (Or.inl (go_back1 (bx := t.regs.rbx.toBitVec) (by lia) hdd hpc (g14.trans h14) (g15.trans h15) gdf (hc0.of_kid hc') (left_app1 (hdi ▸ hv) (hdi ▸ hfh) (hdi ▸ hah) (hsi ▸ hnc) hef hl) ?_))
        rw [hbx, hsp, h14, h15] at hm'
        simp only [frame1]
        xsep hm'
      · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
        rw [ef32] at hrun
        obtain ⟨hc1, hen, -, -⟩ := hc0.kid hkn hsi1 hnc hef hrun hok' hvok' (by rw [← h14]; exact hva') hgr
          hwl' hm' hsl'
        xrun hk
        xcut (.appFw f a ⟨st', img', vi', gen', ws'⟩ s2.regs.rax.toBitVec.toNat)
        · exact ⟨⟨by rw [hsp], hsi, h12, h13, h14, h15, rfl, hkept⟩, hg, hdi, rfl, by rw [← hdi]; exact hv,
            by rw [← hsi]; exact hen, hc1⟩
        · rw [hbx, hsp, h14, h15] at hm
          simp only [frame1, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
          xsep hm

set_option maxHeartbeats 8000000 in
theorem r_out {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.SpineCode.code_inst_rev_go_q k) {V : Tables2} {dm dd : Nat}
    (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (goMC V dm true dd).args x t.noMem) (hstk : StackOK dd t) (hdd : dd < 2 ^ 64) (c : St V) (r : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.out c r) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hax, hrun, hc⟩ := hpre
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlim, hrsp, -⟩ := id hargs
  simp only at hrsp
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; lia
  have hrd : RdOK s.regs.rsp.toBitVec 16 := by
    have := StackOK.rd hstk hdd (j := 8) (n := 16) (by lia) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec by rw [hsp]] at this
  have e8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec := hsp.symm
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [frame1]
  rw [e8, e0]
  xrun hk
  xend
  refine ret_end (t := t) hdd (by lia) c ?_ hdf ⟨rfl, hbp, h12, h13, h14, h15⟩ hkept hax hrun hc ?_
  · show s.regs.rsp.toBitVec + 16#64 = _
    rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · rw [← e0, ← e8] at hm
    xsep hm

end ConLecheX86.F2.Prove.Walk.GoN.Q
