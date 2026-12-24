import ConLecheX86.F2.Prove.Walk.WnGMark
import ConLecheX86.F2.Prove.Walk.WnGDefs
import ConLecheX86.F2.Prove.Walk.ClassRoom
import ConLecheX86.F2.Prove.Walk.WnRule
import ConLecheX86.Hand.Memo.TagByte
import ConLecheX86.F2.Prove.Walk.WnGBase
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.WnGCuts
import ConLecheX86.F2.Prove.Walk.GoMemoLemmas
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Prove.Store.MkApp2Kids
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
open ConLecheX86.F2.Prove.Walk.GoM (any_absorb any_frame cut_of_jbe fold2 frame2 frame3 nocut_of_jbe node_at stack_kid tag_of_eq tag_of_ne view_tag1 view_tag11 view_tag5 view_tag6 view_tag7 view_tag8)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

/-- A node has at least three units. -/
theorem three_le_unitsM (v : NodeE) : 3 ≤ (Node.e v).units :=
  Nat.le_trans (by cases v <;> simp only [Node.words] <;> (try split) <;> lia) (Node.words_le_units _)

variable [XHost]

set_option maxHeartbeats 8000000 in
theorem r_miss {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.WnCode.code_inst_rev_go_n k) {V : Tables2}
    {dm dd : Nat} (ih : GoQBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64)
    (hb : ∀ s, (cuts V dd x R ra t).pre .miss s → (cuts V dd x R ra t).mem .miss s s.dmem → cls x.img.us t.regs.rdi.toBitVec.toNat < 15 →
      Runs (Kraken.Labels.label! "inst_rev_go_b__miss") s (Post V dm dd x R ra t))
    (hd : ∀ s, (cuts V dd x R ra t).pre .miss s → (cuts V dd x R ra t).mem .miss s s.dmem → Runs (Kraken.Labels.label! "inst_rev_go_d") s (Post V dm dd x R ra t))
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) .miss := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hcx⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only [MachineData.noMem] at hdi32 hdec hsi1 hcut hrsp hsa hva
  have hc0 : StOK x t.regs.r14.toBitVec (ConLecheX86.F2.Prove.Walk.GoN.St.init x) :=
    ConLecheX86.F2.Prove.Walk.GoN.StOK.init hargs hva
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  have hwB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hsa.2.1
  have hsw : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd + 8) := by rw [hsp]; exact hstk.2
  have hsr : RdOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd + 8) := by rw [hsp]; exact hstk.1
  obtain ⟨v, hv, htg, hfl, hspan⟩ := node_at hok hdec
  rw [← hdi] at hdec hv htg hfl hspan hdi32
  rw [← hsi] at hsi1
  refine wpS_law fun hlaw => ?_
  have hw3 : s.regs.rdi.toBitVec.toNat + 3 ≤ x.img.us.length := by
    have := three_le_unitsM v; (try simp only [Handle] at hspan); lia
  have hw1 : s.regs.rdi.toBitVec.toNat < x.img.us.length := by lia
  simp only [cellsAt, ConLecheX86.F2.Prove.Walk.GoN.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM,
    WalkCells, StateCells, oldPart_mark]
  rw [← h14, ← h15, ← hsp]
  xrun hk
  ·
    refine exit_runs (fun m hm => Runs.mono (hb _ ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hcx⟩ ?_ (cls_of_byte (by rw [← hdi]; assumption))) (fun _ h => Or.inl h))
    rw [hsp, h14, h15] at hm
    simp only [cuts, cellsAt, ConLecheX86.F2.Prove.Walk.GoN.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_mark]
    xsep hm
  ·
    refine exit_runs (fun m hm => Runs.mono (hd _ ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hcx⟩ ?_) (fun _ h => Or.inl h))
    rw [hsp, h14, h15] at hm
    simp only [cuts, cellsAt, ConLecheX86.F2.Prove.Walk.GoN.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_mark]
    xsep hm
  ·
    rename_i h5 hlt
    have hg : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hlt; rw [← hsp]; exact Nat.le_trans hlaw hlt
    have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; lia
    have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
    xrun hk
    obtain ⟨f, a, rfl⟩ := view_tag5 (tag_of_eq (by lia) htg (by first | exact h5 | exact byte64_eq h5))
    obtain ⟨hfh, hah, ⟨ef, hef⟩, ⟨ea, hea⟩⟩ := ConLecheX86.F2.Prove.Walk.GoM.kids_app hdec hv
    have hf32 : f < 2 ^ 32 := handle_lt32 hok.wf hef
    have ha32 : a < 2 ^ 32 := handle_lt32 hok.wf hea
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
      · rw [hdx, hcx, hbx, hsp, h14, h15] at hm
        rw [show dd - 8 - 8 - 8 = dd - 24 by lia] at hm
        simp only [frame3, cellsAt, ConLecheX86.F2.Prove.Walk.GoN.St.init, StoreCells2, HotCellsApp2, HotCells,
          WalkCellsM, WalkCells, StateCells, oldPart_mark]
        xsep hm
    ·
      rename_i hlt
      rw [ef32] at hlt ⊢
      have hnc := nocut_of_jbe hok hef hsi1 rfl hlt
      refine kid_call3 (x := x) (c := ConLecheX86.F2.Prove.Walk.GoN.St.init x) (E := ef)
        (F := (s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rbx.toBitVec ∗
          (s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rcx.toBitVec ∗
          (s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdx.toBitVec ∗ s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ R)
        ih (by xtgt) (by lia) hdd ⟨by lia, by
          show dm ≤ (s.regs.rsp.toBitVec - 24#64 - 8).toNat
          rw [hsp]
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)⟩
        ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_ ?_
      · simp only [cellsAt, ConLecheX86.F2.Prove.Walk.GoN.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM,
          WalkCells, StateCells, oldPart_mark]
        rw [show dd - 8 - 8 - 8 = dd - 24 by lia]
        xent
      · show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · refine kid_args hargs hc0 (hc0.noLP hargs (v := .app f a) (hdi ▸ hv) (Or.inl rfl) hef hef) (by first | rfl | exact hbp | exact hbpB | (simp only [callEntry, MachineData.noMem]; exact hbp)) ?_ ?_ ?_ ?_ ?_
        · show (BitVec.ofNat 64 f).toNat < 2 ^ 32
          lia
        · show x.st.decodeE (BitVec.ofNat 64 f).toNat = some ef
          rw [ef32]; exact hef
        · exact hsi1
        · show lbrCut x.st (BitVec.ofNat 64 f).toNat s.regs.rbp.toBitVec.toNat = false
          rw [ef32]; exact hnc
        · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 24#64 - 8).toNat →
            (s.regs.rsp.toBitVec - 24#64 - 8).toNat + 48 + dm ≤ dd - 32 + x.lim.toNat
          have := hrsp hg
          rw [hsp]
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · exact kid_acc hacc hc0 h14 h15
      · exact stack_kid hstk (j := 32) (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      · intro ra' a' s' h1 h2 h3 h4 h5 hm'
        subst h1
        exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4
          (ConLecheX86.F2.Prove.Walk.GoM.Kept.trans' hkept h5) (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
      ·
        intro s' c' hpc h1 h2 h3 hc' hl hm'
        refine Runs.done (Or.inl (go_back3 (c := c') (key := keyOf x t) (sa := slotAddr x t) (bx := t.regs.rbx.toBitVec) (by lia) hdd hpc
          (h1.trans h14) (h2.trans h15) h3 (hc0.of_kid (E := ef) (by rw [← h14]; exact hc')) ?_ ?_))
        · show Left _ _ _ _ _ _ _
          rw [← hdi, ← hsi]
          refine left_app1 hv hfh hah hnc hef ?_
          rw [← ef32]; exact hl
        · rw [hdx, hcx, hbx, hsp, h14, h15] at hm'
          simp only [frame3]
          xsep hm'
      · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
        rw [ef32] at hrun
        obtain ⟨hc1, hen, -, -⟩ := hc0.kid hkn hsi1 hnc hef hrun hok' hvok' (by rw [← h14]; exact hva') hgr
          hwl' hm' hsl'
        xrun hk
        xcut (.appFw f a ⟨st', img', vi', gen', ws'⟩ s2.regs.rax.toBitVec.toNat)
        · exact ⟨⟨by rw [hsp], hsi, h12, h13, h14, h15, rfl, hkept⟩, hg, hdi, rfl, by rw [← hdi]; exact hv,
            by rw [← hsi]; exact hen, hc1⟩
        · rw [hdx, hcx, hbx, hsp, h14, h15] at hm
          simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_mark]
            at hm ⊢
          xsep hm
  ·
    rename_i h5 h6
    obtain ⟨ty, b, rfl⟩ := view_tag6 (tag_of_eq (by lia) htg h6)
    xcut (.bin true ty b)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hcx⟩, by rw [← hdi]; exact hv⟩
    · rw [hsp, h14, h15] at hm
      simp only [cellsAt, ConLecheX86.F2.Prove.Walk.GoN.St.init, StoreCells2, HotCellsApp2, HotCells,
        WalkCellsM, WalkCells, StateCells, oldPart_mark]
      xsep hm
  ·
    rename_i h5 h6 h7
    obtain ⟨ty, b, rfl⟩ := view_tag7 (tag_of_eq (by lia) htg h7)
    xcut (.bin false ty b)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hcx⟩, by rw [← hdi]; exact hv⟩
    · rw [hsp, h14, h15] at hm
      simp only [cellsAt, ConLecheX86.F2.Prove.Walk.GoN.St.init, StoreCells2, HotCellsApp2, HotCells,
        WalkCellsM, WalkCells, StateCells, oldPart_mark]
      xsep hm
  ·
    rename_i h5 h6 h7 h1
    xcut .bvar
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hcx⟩, by rw [← hdi]; exact h1⟩
    · rw [hsp, h14, h15] at hm
      simp only [cellsAt, ConLecheX86.F2.Prove.Walk.GoN.St.init, StoreCells2, HotCellsApp2, HotCells,
        WalkCellsM, WalkCells, StateCells, oldPart_mark]
      xsep hm
  ·
    rename_i h5 h6 h7 h1 h8
    obtain ⟨ty, y, b, rfl⟩ := view_tag8 (tag_of_eq (by lia) htg h8)
    xcut (.letE ty y b)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hcx⟩, by rw [← hdi]; exact hv⟩
    · rw [hsp, h14, h15] at hm
      simp only [cellsAt, ConLecheX86.F2.Prove.Walk.GoN.St.init, StoreCells2, HotCellsApp2, HotCells,
        WalkCellsM, WalkCells, StateCells, oldPart_mark]
      xsep hm
  ·
    rename_i h5 h6 h7 h1 h8 h11
    obtain ⟨sn, i, e, rfl⟩ := view_tag11 (tag_of_eq (by lia) htg h11)
    xcut (.proj sn i e)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hcx⟩, by rw [← hdi]; exact hv⟩
    · rw [hsp, h14, h15] at hm
      simp only [cellsAt, ConLecheX86.F2.Prove.Walk.GoN.St.init, StoreCells2, HotCellsApp2, HotCells,
        WalkCellsM, WalkCells, StateCells, oldPart_mark]
      xsep hm
  ·
    rename_i h5 h6 h7 h1 h8 h11
    have hrun := go_leaf (args := x.args) (n := x.vs.length) (k := x.k) (d := s.regs.rbp.toBitVec.toNat) hv
      (tag_of_ne htg h1) (tag_of_ne htg (by first | exact h5 | exact byte64_ne h5)) (tag_of_ne htg h6)
      (tag_of_ne htg h7) (tag_of_ne htg h8)
      (tag_of_ne htg h11)
    xend
    refine go_ret (v := ra.toBitVec) hdd (ConLecheX86.F2.Prove.Walk.GoN.St.init x) ?_ hdf hsaved hkept ?_ hc0 ?_
    · show s.regs.rsp.toBitVec + 8#64 = _
      rw [hsp]
    · show Run x t (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat x.st
      simp only [BitVec.toNat_setWidth, Run]
      rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia), ← hdi, ← hsi]
      exact hrun
    · rw [hsp, h14, h15] at hm
      simp only [cellsAt, ConLecheX86.F2.Prove.Walk.GoN.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM,
        WalkCells, StateCells, oldPart_mark]
      xsep hm

end ConLecheX86.F2.Prove.Walk.GoN
