import ConLecheX86.F2.Prove.Walk.WnGLetE
import ConLecheX86.F2.Prove.Walk.WnBBase
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN.B
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NInvQ Bnd FitsQ OldOK NumCells numW keyN slotN nPut nKey nRes wnWords wnSlots oWn)
open ConLecheX86.F2.Prove.Walk.GoM (addr_sub any_absorb any_frame cut_of_jbe cut_of_ne eq_of_range frame2 frame5 kd48_dec kd48_inc nocut_of_eq nocut_of_jbe node_at range_of_eq stack_kid)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

set_option maxHeartbeats 8000000 in
theorem r_letE {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.WnBCode.code_inst_rev_go_b k) {V : Tables2}
    {dm dd : Nat}
    (ih : GoBBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64)
    (hcr : ClassRoom dm dd t.regs.rsp.toBitVec.toNat x.img.us t.regs.rdi.toBitVec.toNat) (hfr : 48 + dm ≤ dd ∧ 48 + dm ≤ t.regs.rsp.toBitVec.toNat) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (ty w b : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.letE ty w b) := by
  xenter hk
  obtain ⟨hh, hv⟩ := hpre
  xstep 1
  refine wpS_two hargs hacc hstk hdd hfr hh (fun s hpre => ?_)
  clear hh
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hg⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hsa, hva, hwW, hrA, -⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only at hdi32 hdec hsi1 hcut hrsp hsa hva
  have hc0 : StOK x t.regs.r14.toBitVec (St.init x) := StOK.init hargs hva
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  have hwB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hsa.2.1
  have hdd48 : 48 + dm ≤ dd := by have := hfr.1; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have htsp : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsn : s.regs.rsp.toBitVec.toNat + 16 = t.regs.rsp.toBitVec.toNat := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hbase : t.regs.rsp.toBitVec - BitVec.ofNat 64 dd = s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 16) := by
    rw [hsp, addr_sub (a := 16) (by lia) hdd]
  have hsw : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 16)) (dd + 8) := by rw [← hbase]; exact hstk.2
  have hsr : RdOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 16)) (dd + 8) := by rw [← hbase]; exact hstk.1
  have e40 : s.regs.rsp.toBitVec - 24#64 = t.regs.rsp.toBitVec - 40#64 := by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  obtain ⟨vv, hvv, -, hfl, hspan⟩ := node_at hok hdec
  rw [hv] at hvv
  cases hvv
  obtain ⟨hty, hwv, hbb, ⟨et, het⟩, ⟨ev, hev⟩, ⟨eb, heb⟩⟩ := ConLecheX86.F2.Prove.Walk.GoM.kids_letE hdec hv
  have ht32 : ty < 2 ^ 32 := handle_lt32 hok.wf het
  have hw32 : w < 2 ^ 32 := handle_lt32 hok.wf hev
  have htw : ty + 3 ≤ x.img.us.length := (MkApp.kid_facts2 hok (by rw [het]; rfl)).2.1
  rw [← hdi] at hv hfl hspan hdi32
  rw [← hsi] at hsi1
  rw [show (Node.e (.letE ty w b)).units = 8 from rfl] at hspan
  obtain ⟨hu2, -⟩ := GoP.pack_units hfl.1 ht32 hw32
  have hu2' : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 ty := hu2
  have hlo : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = ty :=
    GoP.kid_val hu2' ht32
  have hw2 : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by lia
  have hfw : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat <
      x.img.us.length := by rw [hlo]; lia
  have hdect : x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat =
      some et := by rw [hlo]; exact het
  simp only [frame2, cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
  rw [← h14, ← h15, htsp]
  xnormt
  xrun hk
  ·
    have hj : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult ((x.img.us.getD (BitVec.setWidth 64
        (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat 0#32 >>> 16).setWidth 16) = false := by
      assumption
    have hct := cut_of_jbe hok hdect hsi1 rfl hj
    rw [hlo] at hct
    xcut (.letT ty w b (St.init x) ty)
    · refine ⟨⟨e40, h13, h14, h15, hdf, hkept⟩, hg, hdi, hsi, hlo, by rw [← hdi]; exact hv,
        by rw [← hsi]; exact enter_cut hct, hc0⟩
    · rw [hbx, hbp, h12, h14, h15, show dd - 16 - 8 - 8 - 8 = dd - 40 by lia] at hm
      simp only [frame5, cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells,
        StateCells, oldPart_open]
      rw [htsp]
      xnormt
      xsep hm
  ·
    have hj : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult ((x.img.us.getD (BitVec.setWidth 64
        (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat 0#32 >>> 16).setWidth 16) = true := by
      assumption
    have hnc := nocut_of_jbe hok hdect hsi1 rfl hj
    rw [hlo] at hnc
    refine kid_call (x := x) (c := St.init x) (E := et)
      (F := (s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec ∗ (s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec ∗
        (s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec ∗ (s.regs.rsp.toBitVec + 16#64) ↦₆₄ ra.toBitVec ∗
        (s.regs.rsp.toBitVec + 8#64) ↦₆₄ keyOf x t ∗ s.regs.rsp.toBitVec ↦₆₄ slotAddr x t ∗ R)
      ih (by xtgt) (by lia) hdd (by
        refine ClassRoom.at (hcr.let_t hok hc0.grow (show x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.letE ty w b) from hdi ▸ hv) (by lia) ?_) hlo
        show t.regs.rsp.toBitVec.toNat ≤ (s.regs.rsp.toBitVec - 24#64 - 8).toNat + 48
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
      rw [show dd - 16 - 8 - 8 - 8 = dd - 40 by lia]
      xent
    · show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · refine kid_args hargs hc0 (hc0.noLP hargs (v := .letE ty w b) (hdi ▸ hv) (Or.inl rfl) het het) (by first | rfl | exact hbp | exact hbpB | (simp only [callEntry, MachineData.noMem]; exact hbp)) ?_ ?_ ?_ ?_ ?_
      · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat < 2 ^ 32
        rw [hlo]; exact ht32
      · show x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = some et
        exact hdect
      · exact hsi1
      · show lbrCut x.st (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat
          s.regs.rbp.toBitVec.toNat = false
        rw [hlo]; exact hnc
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 24#64 - 8).toNat →
          (s.regs.rsp.toBitVec - 24#64 - 8).toNat + 48 + dm ≤ dd - 48 + x.lim.toNat
        have := hrsp; have := hfr
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · exact kid_acc hacc hc0 h14 h15
    · exact stack_kid hstk (j := 48) (by lia) hdd (by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    · intro ra' a' s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (ConLecheX86.F2.Prove.Walk.GoM.Kept.trans' hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
    ·
      intro s' c' hpc h1 h2 h3 hc' hl hm'
      refine Runs.done (Or.inl (go_back5 (c := c') (key := keyOf x t) (sa := slotAddr x t) (bx := t.regs.rbx.toBitVec) (bp := t.regs.rbp.toBitVec) (r12 := t.regs.r12.toBitVec) (by lia) hdd hpc
        (h1.trans h14) (h2.trans h15) h3 (hc0.of_kid (E := et) (by rw [← h14]; exact hc')) ?_ ?_))
      · show Left _ _ _ _ _ _ _
        rw [← hdi, ← hsi]
        refine left_let1 hv (by rw [hdi]; exact hty) (by rw [hdi]; exact hwv) (by rw [hdi]; exact hbb) hsi1 hnc het ?_
        rw [← hlo]; exact hl
      · rw [hbx, hbp, h12, h14, h15] at hm'
        simp only [frame5]
        rw [htsp]
        xnormt
        xsep hm'
    · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
      rw [hlo] at hrun
      obtain ⟨hc1, hen, ⟨E', hE'⟩, -⟩ := hc0.kid hkn hsi1 hnc het hrun hok' hvok' (by rw [← h14]; exact hva') hgr
        hwl' hm' hsl'
      have hr32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hok'.wf hE'
      xrun hk
      xcut (.letT ty w b ⟨st', img', vi', gen', ws'⟩ s2.regs.rax.toBitVec.toNat)
      · refine ⟨⟨e40, h13, h14, h15, rfl, hkept⟩, hg, hdi, hsi, ?_, by rw [← hdi]; exact hv,
          by rw [← hsi]; exact hen, hc1⟩
        simp only [BitVec.toNat_setWidth]; lia
      · rw [hbx, hbp, h12, h14, h15] at hm
        simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open] at hm ⊢
        rw [htsp]
        xnormt
        xsep hm

end ConLecheX86.F2.Prove.Walk.GoN.B
