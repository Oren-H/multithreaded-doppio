import ConLecheX86.F2.Prove.Walk.GoEBase
import ConLecheX86.F2.Prove.Walk.GoMBase
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.GoMCuts
import ConLecheX86.F2.Prove.Walk.GoMemoLemmas
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.Walk.GoPLemmas
import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

set_option maxHeartbeats 8000000 in
theorem r_letE {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_m k) {V : Tables2}
    {dm dd : Nat}
    (ih : GoBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (ty w b : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.letE ty w b) := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hg, hv⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only at hdi32 hdec hsi1 hcut hrsp hsa hva
  have hc0 : StOK x t.regs.r14.toBitVec (St.init x) := StOK.init hargs hva
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  have hwB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hsa.2.1
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; lia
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
  obtain ⟨hty, hwv, hbb, ⟨et, het⟩, ⟨ev, hev⟩, ⟨eb, heb⟩⟩ := kids_letE hdec hv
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
  simp only [frame2, cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15, htsp]
  xnormt
  xstep 5
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.img.us) (by xent) hwB (fun hU => ?_)
  obtain ⟨rn2, an2⟩ := hU.unit s.regs.rdi.toBitVec 8 2 rfl hw2
  obtain ⟨rkh, akh⟩ := hU.high (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)) hfw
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
        StateCells]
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
      ih (by xtgt) (by lia) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      rw [show dd - 16 - 8 - 8 - 8 = dd - 40 by lia]
      xent
    · show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · refine kid_args hargs hc0 (hc0.noLP hargs (v := .letE ty w b) (hdi ▸ hv) (Or.inl rfl) het het) (by kd_rbp) ?_ ?_ ?_ ?_ ?_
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
        have := hrsp hg
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · exact kid_acc hacc hc0 h14 h15
    · exact stack_kid hstk (j := 48) (by lia) hdd (by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    · intro ra' a' s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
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
        simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
        rw [htsp]
        xnormt
        xsep hm

set_option maxHeartbeats 8000000 in
theorem r_letT {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_m k) {V : Tables2}
    {dm dd : Nat}
    (ih : GoBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (ty w b : Nat) (c : St V) (ty' : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.letT ty w b c ty') := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hbx, hbp, hdi', hv, hen, hc⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only at hdi32 hdec hsi1 hcut hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hty, hwv, hbb, ⟨et, het⟩, ⟨ev, hev⟩, ⟨eb, heb⟩⟩ := kids_letE hdec hv
  have ht32 : ty < 2 ^ 32 := handle_lt32 hok.wf het
  have hw32 : w < 2 ^ 32 := handle_lt32 hok.wf hev
  obtain ⟨-, -, -, et', het'⟩ := enter_spec' (args_size x ▸ Nat.le_refl _) hkn hsi1 hok.wf hAD het hen
  have hty'32 : ty' < 2 ^ 32 := handle_lt32 hc.ok.wf het'
  have hdecw : c.st.decodeE w = some ev := decodeE_ext hc.ext hev
  have hdecc := decodeE_ext hc.ext hdec
  obtain ⟨vv, hvv, -, hfl, hspan⟩ := node_at hc.ok hdecc
  rw [hc.ext.viewE? hv] at hvv
  cases hvv
  rw [show (Node.e (.letE ty w b)).units = 8 from rfl] at hspan
  obtain ⟨-, hu3⟩ := GoP.pack_units hfl.1 ht32 hw32
  have hu3' : c.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32 = BitVec.ofNat 32 w := by rw [hbx]; exact hu3
  have hhi : (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = w :=
    GoP.kid_val hu3' hw32
  have hww : w + 3 ≤ c.img.us.length := (MkApp.kid_facts2 hc.ok (by rw [hdecw]; rfl)).2.1
  have hw3 : s.regs.rbx.toBitVec.toNat + 3 < c.img.us.length := by rw [hbx]; lia
  have hfw : (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat <
      c.img.us.length := by rw [hhi]; lia
  have hdecw' : c.st.decodeE (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat =
      some ev := by rw [hhi]; exact hdecw
  have hsac := hsa.of_grow hc.grow
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsac.1
  have hwB : RdOK s.regs.r15.toBitVec (4 * c.img.us.length) := by rw [h15]; exact hsac.2.1
  have hrp : s.regs.rbp.toBitVec.toNat = t.regs.rbp.toBitVec.toNat := by rw [hbp]
  have hsiP : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hrp]; exact hsi1
  have hr12 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = ty' := by
    simp only [BitVec.toNat_setWidth]; lia
  simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15]
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := c.img.us) (by xent) hwB (fun hU => ?_)
  obtain ⟨rn3, an3⟩ := hU.unit s.regs.rbx.toBitVec 12 3 rfl hw3
  obtain ⟨rkh, akh⟩ := hU.high (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)) hfw
  xrun hk
  ·
    have hj : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult ((c.img.us.getD (BitVec.setWidth 64
        (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat 0#32 >>> 16).setWidth 16) = false := by
      assumption
    have hct := cut_of_jbe hc.ok hdecw' hsiP rfl hj
    rw [hhi, hrp] at hct
    xcut (.letV b c ty' w)
    · refine ⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hbx, hbp, hr12, hhi, ⟨ty, w, hv⟩, ?_, by rw [het']; rfl,
        by rw [hdecw]; rfl, hc⟩
      intro b' st3 r st4 h3 hmk
      exact go_letE_runE hv hty hwv hbb hsi1 hen (enter_cut hct) h3 hmk
    · rw [h14, h15] at hm
      simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm
  ·
    have hj : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult ((c.img.us.getD (BitVec.setWidth 64
        (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat 0#32 >>> 16).setWidth 16) = true := by
      assumption
    have hnc := nocut_of_jbe hc.ok hdecw' hsiP rfl hj
    rw [hhi] at hnc
    refine kid_call (x := x) (c := c) (E := ev)
      (F := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t) ∗
        ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        R)
      ih (by xtgt) (by lia) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      rw [hsp]
      xent
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · refine kid_args hargs hc  (hc.noLP hargs hv (Or.inr (Or.inl rfl)) hev hdecw) (by kd_rbp) ?_ ?_ ?_ ?_ ?_
      · show (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat < 2 ^ 32
        rw [hhi]; exact hw32
      · exact hdecw'
      · exact hsiP
      · show lbrCut c.st (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat
          s.regs.rbp.toBitVec.toNat = false
        rw [hhi]; exact hnc
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 48 + x.lim.toNat
        have := hrsp hg
        rw [hsp]
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · exact kid_acc hacc hc h14 h15
    · exact stack_kid hstk (j := 48) (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    · intro ra' a' s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
    · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
      rw [hhi] at hrun
      obtain ⟨hc1, hen2, ⟨E', hE'⟩, hx2⟩ := hc.kid hkn hsiP hnc hdecw hrun hok' hvok' (by rw [← h14]; exact hva')
        hgr hwl' hm' hsl'
      rw [hrp] at hen2
      have hr32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hok'.wf hE'
      xrun hk
      xcut (.letV b ⟨st', img', vi', gen', ws'⟩ ty' s2.regs.rax.toBitVec.toNat)
      · refine ⟨⟨hsp, h13, h14, h15, rfl, hkept⟩, hg, hbx, hbp, hr12, ?_, ⟨ty, w, hv⟩, ?_,
          by rw [decodeE_ext hx2 het']; rfl, by rw [hE']; rfl, hc1⟩
        · simp only [BitVec.toNat_setWidth]; lia
        · intro b' st3 r st4 h3 hmk
          exact go_letE_runE hv hty hwv hbb hsi1 hen hen2 h3 hmk
      · rw [hsp, h14, h15] at hm
        simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
        xsep hm

/-- The frame and the tables dropped at an exhausted end: `m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))` gives `m ⊨ anyHeap ∗ R`. -/
macro "xdropM " h:ident : tactic => `(tactic| (
  have h0 := any_frame $h
  repeat (first | with_reducible exact h0 | replace h0 := any_absorb h0)))

/-- The callee's arguments on the body child, the callee's depth named `D`. -/
theorem let_kid_argsB [XHost] {V : Tables2} {dm dd dd' : Nat} {x : GoMArgs V} {t t' : MachineData} {S : BitVec 64}
    {c : St V} {E : Expr} {D : Nat} (hx : (goMC V dm true dd).args x t) (hc : StOK x S c)
    (hlp : x.q.on = true → E.hasLevelParam = false)
    (hD : t'.regs.rbp.toBitVec.toNat = D)
    (hdi : t'.regs.rdi.toBitVec.toNat < 2 ^ 32) (hdec : c.st.decodeE t'.regs.rdi.toBitVec.toNat = some E)
    (hsi : t'.regs.rbp.toBitVec.toNat < satLbr)
    (hcut : lbrCut c.st t'.regs.rdi.toBitVec.toNat t'.regs.rbp.toBitVec.toNat = false)
    (hrsp : x.lim.toNat ≤ t'.regs.rsp.toBitVec.toNat → t'.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd' + x.lim.toNat)
    (h13 : t'.regs.r13 = t.regs.r13 := by kd_r13) :
    (goMC V dm true dd').args (kidArgsW x c E (kd48 x.k D)) t' := by
  subst hD
  exact kid_argsB hx hc hlp hdi hdec hsi hcut hrsp h13

set_option maxHeartbeats 8000000 in
theorem r_letV {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_m k) {V : Tables2}
    {dm dd : Nat}
    (ih : GoBelow V dm dd)
    (he : GoEBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (b : Nat) (c : St V) (ty' v' : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.letV b c ty' v') := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hbx, hbp, h12', hdi', ⟨ty, w, hv⟩, hcont, hdt, hdv, hc⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only at hdi32 hdec hsi1 hcut hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hty, hwv, hbb, ⟨et, het⟩, ⟨ev, hev⟩, ⟨eb, heb⟩⟩ := kids_letE hdec hv
  have hb32 : b < 2 ^ 32 := handle_lt32 hok.wf heb
  have hty'32 : ty' < 2 ^ 32 := (MkApp.kid_facts2 hc.ok hdt).2.2
  have hv'32 : v' < 2 ^ 32 := (MkApp.kid_facts2 hc.ok hdv).2.2
  have hdecb : c.st.decodeE b = some eb := decodeE_ext hc.ext heb
  have hdecc := decodeE_ext hc.ext hdec
  obtain ⟨vv, hvv, -, hfl, hspan⟩ := node_at hc.ok hdecc
  rw [hc.ext.viewE? hv] at hvv
  cases hvv
  rw [show (Node.e (.letE ty w b)).units = 8 from rfl] at hspan
  obtain ⟨hu6, -⟩ := GoP.pack_units hfl.2 hb32 (by decide)
  have hu6' : c.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32 = BitVec.ofNat 32 b := by rw [hbx]; exact hu6
  have hhi : (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat = b :=
    GoP.kid_val hu6' hb32
  have hbw : b + 3 ≤ c.img.us.length := (MkApp.kid_facts2 hc.ok (by rw [hdecb]; rfl)).2.1
  have hw6 : s.regs.rbx.toBitVec.toNat + 6 < c.img.us.length := by rw [hbx]; lia
  have hfw : (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat <
      c.img.us.length := by rw [hhi]; lia
  have hdecb' : c.st.decodeE (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat =
      some eb := by rw [hhi]; exact hdecb
  have hsac := hsa.of_grow hc.grow
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsac.1
  have hwB : RdOK s.regs.r15.toBitVec (4 * c.img.us.length) := by rw [h15]; exact hsac.2.1
  have hrp : s.regs.rbp.toBitVec.toNat = t.regs.rbp.toBitVec.toNat := by rw [hbp]
  have hrp1 : (s.regs.rbp.toBitVec + 1#64).toNat = t.regs.rbp.toBitVec.toNat + 1 := by
    have : t.regs.rbp.toBitVec.toNat < 2 ^ 64 - 1 := by unfold satLbr at hsi1; lia
    rw [BitVec.toNat_add, hrp]; simp only [BitVec.toNat_ofNat]; lia
  have hq : (s.regs.r12.toBitVec ||| s.regs.rdi.toBitVec <<< 32) = pack ty' v' := by
    rw [BitVec.or_comm]; exact key_regs h12' hdi' hty'32 hv'32
  simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15]
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := c.img.us) (by xent) hwB (fun hU => ?_)
  obtain ⟨rn6, an6⟩ := hU.unit s.regs.rbx.toBitVec 24 6 rfl hw6
  obtain ⟨rkh, akh⟩ := hU.high (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)) hfw
  xrun hk
  ·
    have hj : (BitVec.setWidth 16 (s.regs.rbp.toBitVec + 1#64)).ult ((c.img.us.getD (BitVec.setWidth 64
        (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat 0#32 >>> 16).setWidth 16) = false := by
      assumption
    have hg1 : (s.regs.rbp.toBitVec + 1#64).ult 65535#64 = true := by assumption
    have hd1 : t.regs.rbp.toBitVec.toNat + 1 < satLbr := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, hrp1] at hg1; unfold satLbr; lia
    have hct := cut_of_jbe hc.ok hdecb' (by rw [hrp1]; exact hd1) rfl hj
    rw [hhi, hrp1] at hct
    xcut (.letB c ty' v' b)
    · refine ⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hq, hhi, ?_, hdt, hdv, by rw [hdecb]; rfl, hc⟩
      intro r st4 hmk
      exact hcont b c.st r st4 (enter_cut hct) hmk
    · rw [h14, h15] at hm
      simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm
  ·
    have hj : (BitVec.setWidth 16 (s.regs.rbp.toBitVec + 1#64)).ult ((c.img.us.getD (BitVec.setWidth 64
        (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat 0#32 >>> 16).setWidth 16) = true := by
      assumption
    have hg1 : (s.regs.rbp.toBitVec + 1#64).ult 65535#64 = true := by assumption
    have hd1 : t.regs.rbp.toBitVec.toNat + 1 < satLbr := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, hrp1] at hg1; unfold satLbr; lia
    have hsiP : (s.regs.rbp.toBitVec + 1#64).toNat < satLbr := by rw [hrp1]; exact hd1
    have hnc := nocut_of_jbe hc.ok hdecb' hsiP rfl hj
    rw [hhi] at hnc
    have hc48' : x.c48 = kd48 x.k t.regs.rbp.toBitVec.toNat := hc48 rfl
    have hd16 : t.regs.rbp.toBitVec.toNat + 1 < 2 ^ 16 := by unfold satLbr at hd1; lia
    rw [hc48', kd48_inc hd16]
    refine kid_callB (x := x) (c := c) (E := eb) (cw := kd48 x.k (t.regs.rbp.toBitVec.toNat + 1))
      (F := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t) ∗
        ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        R)
      ih (by xtgt) (by lia) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [cellsAtW, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      rw [hsp]
      xent
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · refine let_kid_argsB hargs hc (hc.noLP hargs hv (Or.inr (Or.inr rfl)) heb hdecb) ?_ ?_ ?_ ?_ ?_ ?_
      · show (s.regs.rbp.toBitVec + 1#64).toNat = _
        exact hrp1
      · show (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat < 2 ^ 32
        rw [hhi]; exact hb32
      · exact hdecb'
      · exact hsiP
      · show lbrCut c.st (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat
          (s.regs.rbp.toBitVec + 1#64).toNat = false
        rw [hhi]; exact hnc
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 48 + x.lim.toNat
        have := hrsp hg
        rw [hsp]
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · exact kid_accW hacc hc h14 h15
    · exact stack_kid hstk (j := 48) (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    · intro ra' a' s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
    · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
      simp only [cellsAtW, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      rw [hhi] at hrun
      obtain ⟨hc1, hen3, ⟨E', hE'⟩, hx3⟩ := hc.kid hkn hsiP hnc hdecb hrun hok' hvok' (by rw [← h14]; exact hva')
        hgr hwl' hm' hsl'
      rw [hrp1] at hen3
      have hr32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hok'.wf hE'
      obtain ⟨E1, hE1⟩ := Option.isSome_iff_exists.1 hdt
      obtain ⟨E2, hE2⟩ := Option.isSome_iff_exists.1 hdv
      xrun hk
      xcut (.letB ⟨st', img', vi', gen', ws'⟩ ty' v' s2.regs.rax.toBitVec.toNat)
      · refine ⟨⟨hsp, h13, h14, h15, rfl, hkept⟩, hg, hq, ?_, ?_, by rw [decodeE_ext hx3 hE1]; rfl,
          by rw [decodeE_ext hx3 hE2]; rfl, by rw [hE']; rfl, hc1⟩
        · simp only [BitVec.toNat_setWidth]; lia
        · intro r st4 hmk
          exact hcont _ st' r st4 hen3 hmk
      ·
        rw [kd48_dec hd16, ← hc48'] at hm
        rw [hsp, h14, h15] at hm
        simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
        xsep hm
  ·
    have hg1 : (s.regs.rbp.toBitVec + 1#64).ult 65535#64 = false := by assumption
    have hsat : t.regs.rbp.toBitVec.toNat + 1 = satLbr := by
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat, hrp1] at hg1
      unfold satLbr at hsi1 ⊢; lia
    have hcb : lbrCut c.st b satLbr = true := by
      refine cut_of_ne hc.ok hdecb (fun h => ?_)
      rw [← hhi] at h
      exact absurd (eq_of_range h) (beq_eq_false_iff_ne.mp (by assumption))
    have hen3 : Enter x b (t.regs.rbp.toBitVec.toNat + 1) c.st b c.st := by rw [hsat]; exact enter_cut hcb
    xcut (.letB c ty' v' b)
    · refine ⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hq, hhi, ?_, hdt, hdv, by rw [hdecb]; rfl, hc⟩
      intro r st4 hmk
      exact hcont b c.st r st4 hen3 hmk
    · rw [h14, h15] at hm
      simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm
  ·
    have hg1 : (s.regs.rbp.toBitVec + 1#64).ult 65535#64 = false := by assumption
    have hsat : t.regs.rbp.toBitVec.toNat + 1 = satLbr := by
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat, hrp1] at hg1
      unfold satLbr at hsi1 ⊢; lia
    have hsat' : (s.regs.rbp.toBitVec + 1#64).toNat = satLbr := by rw [hrp1]; exact hsat
    have hnc : lbrCut c.st b satLbr = false := by
      refine nocut_of_eq hc.ok hdecb ?_
      rw [← hhi]
      exact range_of_eq (by assumption)
    have hc48' : x.c48 = kd48 x.k t.regs.rbp.toBitVec.toNat := hc48 rfl
    have hd16 : t.regs.rbp.toBitVec.toNat + 1 < 2 ^ 16 := by rw [hsat]; decide
    rw [hc48', kd48_inc hd16, hsat]
    refine kid_callE (x := x) (c := c) (E := eb) (cw := kd48 x.k satLbr)
      (F := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t) ∗
        ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        R)
      he (by xtgt) (by lia) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [cellsAtW, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      rw [hsp]
      xent
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · refine kid_argsE hargs hc (hc.noLP hargs hv (Or.inr (Or.inr rfl)) heb hdecb) ?_ ?_ ?_ ?_ ?_
      · show (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat < 2 ^ 32
        rw [hhi]; exact hb32
      · exact hdecb'
      · exact hsat'
      · show lbrCut c.st (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat satLbr = false
        rw [hhi]; exact hnc
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 48 + x.lim.toNat
        have := hrsp hg
        rw [hsp]
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · exact kid_accE hacc hc h14 h15
    · exact stack_kid hstk (j := 48) (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    · intro ra' a' s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
    · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
      simp only [cellsAtW, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      have hrun' : instRevGoF2 memoNever x.args x.vs.length x.k b satLbr
          { st := c.st } = some (s2.regs.rax.toBitVec.toNat, { st := st' }) := by
        rw [← hhi, ← hsat']; exact hrun
      obtain ⟨hc1, hen3, ⟨E', hE'⟩, hx3⟩ := hc.kidE hkn hnc hdecb hrun' hok' hvok' (by rw [← h14]; exact hva')
        hgr hwl' hm' hsl'
      rw [← hsat] at hen3
      have hr32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hok'.wf hE'
      obtain ⟨E1, hE1⟩ := Option.isSome_iff_exists.1 hdt
      obtain ⟨E2, hE2⟩ := Option.isSome_iff_exists.1 hdv
      xrun hk
      xcut (.letB ⟨st', img', vi', gen', ws'⟩ ty' v' s2.regs.rax.toBitVec.toNat)
      · refine ⟨⟨hsp, h13, h14, h15, rfl, hkept⟩, hg, hq, ?_, ?_, by rw [decodeE_ext hx3 hE1]; rfl,
          by rw [decodeE_ext hx3 hE2]; rfl, by rw [hE']; rfl, hc1⟩
        · simp only [BitVec.toNat_setWidth]; lia
        · intro r st4 hmk
          exact hcont _ st' r st4 hen3 hmk
      ·
        rw [← hsat, kd48_dec hd16, ← hc48'] at hm
        rw [hsp, h14, h15] at hm
        simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
        xsep hm

omit [XHost] in
theorem sat_open3' {α β γ : Type} {A F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

/-- The post of a maker in the `mkVC2` form (three ghosts under one pure fact), opened. -/
theorem wpS_open3' {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3' hm; h a b c hφ m hm'

set_option maxHeartbeats 8000000 in
theorem r_letB {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_m k) {V : Tables2}
    {dm dd : Nat}
    (cal : CalleesM V dm) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (c : St V) (ty' v' b' : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.letB c ty' v' b') := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hq12, hdi', hcont, hdt, hdv, hdb, hc⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only at hdi32 hdec hsi1 hcut hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hty'32 : ty' < 2 ^ 32 := (MkApp.kid_facts2 hc.ok hdt).2.2
  have hv'32 : v' < 2 ^ 32 := (MkApp.kid_facts2 hc.ok hdv).2.2
  have hb'32 : b' < 2 ^ 32 := (MkApp.kid_facts2 hc.ok hdb).2.2
  have hsac := hsa.of_grow hc.grow
  rw [← h14, ← h15] at hsac
  have hvac := hc.vacc
  rw [← h14] at hvac
  have h12n : s.regs.r12.toBitVec.toNat = ty' + v' * 2 ^ 32 := by rw [hq12, pack_toNat hty'32 hv'32]
  have hr12' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec)).toNat = ty' := by
    simp only [BitVec.toNat_setWidth]; lia
  have hsi' : (s.regs.r12.toBitVec >>> 32).toNat = v' := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; lia
  have hdi'' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = b' := by
    simp only [BitVec.toNat_setWidth]; lia
  simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15]
  xrun hk
  xcallRe cal.letE with (⟨c.st, c.img, c.vi⟩ : MkArgs2 V)
  case frame =>
    exact WalkCellsM s.regs.r14.toBitVec x.toGoArgs x.gen c.ws x.c48 ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t) ∗
      ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ t.regs.r12.toBitVec) ∗ R
  case room => exact dd - 40
  case hroom => lia
  case hD => lia
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, StoreCells2, HotCellsApp2, HotCells, WalkCellsM,
      WalkCells, StateCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, sepConj_emp]
    rw [hsp]
    xent
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    exact ⟨hc.ok, hc.vok, by rw [hr12']; exact hdt, by rw [hsi']; exact hdv, by rw [hdi'']; exact hdb⟩
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    exact ⟨hsac, hvac, trivial⟩
  case hstk =>
    show StackAt dm (s.regs.rsp.toBitVec - 8)
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact StackAt.mono (stack_kid hstk (j := 48) (by lia) hdd rfl) (by lia) (by lia)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨rfl, -, h14', h15', hdf', hk'⟩ := hends
    exact Runs.done (Or.inl (go_exh (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
      (by have h0 := hm'; repeat (first | with_reducible exact h0 | replace h0 := any_absorb h0))))
  case hret =>
    intro s' _
    simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2]
    refine wpS_open3' (fun st' img' vi' hφ => ?_)
    simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hφ
    obtain ⟨hmk, hok', hvok', hva', hgr, -⟩ := hφ
    rw [hr12', hsi', hdi''] at hmk
    obtain ⟨et', het'⟩ := Option.isSome_iff_exists.1 hdt
    obtain ⟨ev', hev'⟩ := Option.isSome_iff_exists.1 hdv
    obtain ⟨eb', heb'⟩ := Option.isSome_iff_exists.1 hdb
    obtain ⟨-, hxt, -⟩ := mkLetE2_spec hc.ok.wf het' hev' heb' hmk
    have hc' := hc.maker hok' hvok' (by rw [← h14]; exact hva') hgr hxt
    xrun hk
    xcut (.out3 ⟨st', img', vi', c.gen, c.ws⟩ s'.regs.rax.toBitVec.toNat)
    · exact ⟨⟨hsp, h13, h14, h15, rfl, hkept⟩, hg, rfl, hcont _ _ hmk, hc'⟩
    · rw [hsp, h14, h15] at hm
      simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
      xsep hm

end ConLecheX86.F2.Prove.Walk.GoM
