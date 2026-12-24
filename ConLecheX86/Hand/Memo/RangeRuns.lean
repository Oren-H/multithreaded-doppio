import ConLecheX86.Hand.Memo.RangeCalls
import ConLecheX86.F2.Prove.Walk.WnShare

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.RangeMF3
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Range
open ConLecheX86.Prove.Walk (memo_bump memo_wrap clearStamps length_clearStamps StampsLe aWords)
open ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo
open ConLecheX86.F2.Prove.Walk.Wn (NInvQ_none NumSt NumOK NumIn NumOut NumRose nextNum NumCells NArgs Fits numW keyN keyN_again oWn goWC goDC rangeWC)
open ConLecheX86.Hand.Kept.WkTab (doorT)

variable [XHost]

/-- The numbered walk's arguments: the whole array (`lows` in front of the call's values, `Al` their terms), the call's values live, the counter's state `c`. -/
def gArgsN {V : Tables2} {G : TblImg} {en : BitVec 32} (g : Gh) (Al : Array Expr) (x : Args (imT0E V G en)) (t : MachineData) (c : NumSt) (b : Nat) : NArgs (doorT V en) :=
  ⟨⟨x.st, x.img, x.vi.1, Al, g.lows ++ x.vs, t.regs.rsi.toBitVec, x.vs.length, x.E, x.ws, x.wbase, x.gen, x.lim, true⟩, x.c0, c, b, g.B, ConLecheX86.F2.Prove.Walk.Rest.none⟩

/-- **The whole array is there**: what the call says of `lows` with what it says of its own values. -/
theorem numIn_whole {V : Tables2} {g : Gh} {x : Args V} {top : BitVec 64} {d : Nat} (h : NumIn g.lows (g.args x) top d) (hd : ArgsDec x.st x.args x.As)
    (hl : 4 * x.vs.length ≤ top.toNat) (hr : RdOK (top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length)) : Whole g.lows x top := by
  rcases h.2.2 with h0 | ⟨hn, hdec, hle, hrd⟩
  · rw [h0]
    exact ⟨⟨x.As, hd⟩, hl, hr, fun h1 => ⟨Nat.pos_of_ne_zero h1, Or.inr rfl⟩⟩
  · exact ⟨hdec, hle, hrd, fun h1 => ⟨Nat.pos_of_ne_zero h1, Or.inl (Nat.lt_of_le_of_lt (by rw [List.length_append]; exact Nat.le_add_left _ _) hn)⟩⟩

omit [XHost] in
/-- The register `r13` of the walk's call: the number and the depth. -/
theorem numKey {N : Nat} (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) {r : BitVec 64} (hr : r.toNat < satLbr) : (BitVec.setWidth 64 (numW N) - r) <<< 32 - r * 40503#64 = keyN 0 r.toNat N := by
  rw [show numW N = BitVec.ofNat 32 (N * 65536) by unfold numW; rfl]
  exact keyN_again hr hN1 hN rfl

omit [XHost] in
theorem numRose_out {en : BitVec 32} {N : Nat} {c c' : NumSt} (hN : c.num = nextNum N) (h : NumRose en c c') : c'.num = nextNum N ∨ (en ≠ 2#32 ∧ c'.num = nextNum (nextNum N)) :=
  h.imp (fun h => h.trans hN) fun h => ⟨h.1, h.2.trans (congrArg nextNum hN)⟩

set_option maxHeartbeats 4000000 in
/-- The region `run`: the numbered walk at the view `V` (the memo tables in the frame), the return. -/
theorem MB.r_run {V : Tables2} {G : TblImg} {en : BitVec 32} {dm dd : Nat} {lows : Gh}
    (hgo : (goDC (ConLecheX86.Hand.Kept.WkTab.doorT V en) en (ConLecheX86.F2.Prove.Walk.classRoom dm) (dd - 32)).Meets (dd - 32) (Kraken.Labels.label! "wk_walk_n")) {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Kept.RangeCodeF3.code_inst_rev_range_c k) (x : Args (imT0E V G en))
    (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) :
    (cutsN V G dm dd lows x R ra t).Region ((rangeWC (imT0E V G en) dm dd lows.lows en).Outcome dd (lows.args x) R ra t) (.run c) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hbp, hbx, h12, h13, h14, h15, hdf, hkept⟩, hF, ⟨⟨hk0, hcut⟩, hlook⟩, hcx, hmk, ⟨hNn, hNok, hN1, hNo, hNi, hNw⟩, hroot⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, ⟨hsl, hnin, hngeo, hnw, hsh⟩, hlim48, hdd32, hrsp32, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  have hW := numIn_whole hnin hargs htop hracc
  obtain ⟨Al, hAl⟩ := hW.dec
  obtain ⟨hvok1, htok, hsame⟩ := id hvok
  obtain ⟨hvacc1, htacc⟩ := id hvacc
  have hS : WrOK s.regs.r14.toBitVec 4096 := by
    have hacc' := hacc
    rw [← h14, ← h15] at hacc'
    exact hacc'.1
  have hrd3640 : RdOK (s.regs.r14.toBitVec + 3640#64) 4 := RdOK.of_wr (hS.sub 3640 4 (by lia))
  have hkey := numKey hN1 hNok.num (r := s.regs.rbp.toBitVec) (by rw [hbp]; exact hcx)
  have hr' : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 32 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hroom := hlimr hlook
  simp only [CallMemR, Cells, NumCells]
  rw [← h14]
  obtain ⟨T, hT⟩ : ∃ T : SepProp, T = ((s.regs.r14.toBitVec + oWn) ↦₆₄* c.wn) := ⟨_, rfl⟩
  rw [← hT]
  xrun hk
  xcallHe hgo with (gArgsN lows Al x t c (x.st.lbr t.regs.rdi.toBitVec.toNat - t.regs.rcx.toBitVec.toNat)) (frame := Fp)
  case Fp =>
    exact ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
      (((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        (memRegion s.regs.rsp.toBitVec 8 ∗ (tblCellsD s.regs.r14.toBitVec x.vi.2 ∗ R))))
  case hd => lia
  case hmem =>
    simp only [goDC, goWC, gArgsN, doorT, tblCellsE, NumCells, WalkCellsM, WalkCells, StateCells, StoreCells2, HotCellsApp2, HotCells,
      callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [lowCells_join, hT]
    xent
  case hal => rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [goDC, goWC, gArgsN, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨hok, hvok1, hAl, by simp only [List.length_append]; lia, hW.key hk0, hW.le,
      by rw [hdi]; exact hrdi, by rw [hdi]; exact hdec, by rw [hbp]; exact hcx, by rw [hdi, hbp]; exact hcut, hkey, hN1, hlen,
      hwb, hsl, hNok, NInvQ_none.mpr hNi, hNw, fun e => absurd e (Nat.ne_of_lt hNo), by show 48 + ConLecheX86.F2.Prove.Walk.classRoom dm ≤ x.lim.toNat; unfold ConLecheX86.F2.Prove.Walk.classRoom; lia, ?_, ⟨⟨by rw [hbp]; exact (hroot.bound hF).1, nofun⟩, (hroot.bound hF).2.1, hroot.2⟩,
      shut_whole lows.lows (hroot.bound hF).2.2 hroot.2, by unfold ConLecheX86.F2.Prove.Walk.classRoom; lia,
      by unfold ConLecheX86.F2.Prove.Walk.classRoom; rw [hr']; lia⟩, by unfold ConLecheX86.F2.Prove.Walk.classRoom; lia, by unfold ConLecheX86.F2.Prove.Walk.classRoom; rw [hr']; lia,
      by rw [h14]; exact hngeo⟩
    intro hl
    rw [hr'] at hl ⊢
    have := hlimr (by lia)
    unfold ConLecheX86.F2.Prove.Walk.classRoom; lia
  case hacc =>
    simp only [goDC, goWC, gArgsN, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14, h15]
    exact ⟨hacc, hvacc1, hwacc, hW.rd, hnw⟩
  case hstk =>
    show StackAt (dd - 32) (s.regs.rsp.toBitVec - 8)
    rw [hsp]; exact stk_call32 hstk (by lia) hdd (Nat.le_refl _)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
    exact Runs.done (Or.inl (rng_exhW (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
      (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm')))))))
  case hret =>
    intro s' _
    simp only [goDC]
    refine wpS_openE fun st' => wpS_openE fun img' => wpS_openE fun vi' => wpS_openE fun gen' =>
      wpS_openE fun ws' => wpS_openE fun c' => wpS_openE fun nst' => wpS_pure fun hφ => ?_
    obtain ⟨hrun, hok', hvok', hvacc', hgr, hlen', hsl', hnn', hNok', hNi', hNw', -⟩ := hφ
    clear hkey
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    obtain ⟨NC, hNC⟩ : ∃ NC : SepProp, NC = NumCells s.regs.r14.toBitVec nst' := ⟨_, rfl⟩
    rw [← hNC]
    have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hrR : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := by rw [← ht]; exact hrS
    have e8 : s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec - 16#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e16 : s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec - 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hrQ : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := by
      rw [e8]; exact hstk.rd hdd (j := 16) (by lia) (by lia)
    have hrP : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := by
      rw [e16]; exact hstk.rd hdd (j := 8) (by lia) (by lia)
    have hrP' : RdOK (s.regs.rsp.toBitVec + 8#64 + 8#64) 8 := by
      rw [show s.regs.rsp.toBitVec + 8#64 + 8#64 = s.regs.rsp.toBitVec + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; exact hrP
    have hrR' : RdOK (s.regs.rsp.toBitVec + 8#64 + 8#64 + 8#64) 8 := by
      rw [show s.regs.rsp.toBitVec + 8#64 + 8#64 + 8#64 = s.regs.rsp.toBitVec + 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; exact hrR
    xrun hk
    xend
    simp only [gArgsN, callEntry, Reg64s.get64, Reg64s.set64, afterCall] at hrun hvacc' hgr hnn' hNi' hNw'
    rw [hdi, hbp] at hrun
    have hrun := (revGo_whole lows.lows x _ _ _).symm.trans hrun
    have hout : NumOut en lows.lows (lows.args x) t.regs.rdi.toBitVec.toNat st' nst' := Or.inr (Or.inr ⟨hmk, numRose_out hNn hnn', hNok', NInvQ_none.mp hNi', hNw'⟩)
    have hq := range_go x.size_args hk0 hcut hcx hrun
    have hx : Ext x.st st' := range_ext hok.wf hdec hargs hq
    refine rangeWC_ret st' img' ((vi', x.vi.2) : V.Img × TblImg) t.regs.rsi.toBitVec (BitVec.ofNat 64 x.vs.length)
      gen' ws' c' nst' hdd ?_ rfl ⟨hbx, rfl, h12, rfl, h14, h15⟩ hkept
      ⟨hq, hok', ⟨hvok', htok.ext hok.wf hx, hsame⟩, ⟨by rw [← h14]; exact hvacc', htacc⟩, hgr, hlen', hsl', hout⟩ ?_
    · show s.regs.rsp.toBitVec + 32#64 = _
      rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · rw [ht, grant5' _ (by lia) hdd, ← h14, ← h15, imT0_cells]
      simp only [Cells, StoreCells2, HotCellsApp2, HotCells, tblCellsE]
      simp only [gArgsN, doorT, hNC, WalkCellsM, WalkCells, StateCells, StoreCells2, HotCellsApp2, HotCells] at hm
      rw [lowCells_join] at hm
      xsep hm

set_option maxHeartbeats 4000000 in
theorem MB.r_mmrun_of (hpp : pend_post_stmt) {V : Tables2} {G : TblImg} {en : BitVec 32} {dm dd : Nat} {lows : Gh}
    (hgo : (goDC (ConLecheX86.Hand.Kept.WkTab.doorT V en) en (ConLecheX86.F2.Prove.Walk.classRoom dm) (dd - 32)).Meets (dd - 32) (Kraken.Labels.label! "wk_walk_n")) {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Kept.RangeCodeF3.code_inst_rev_range_c k) (x : Args (imT0E V G en))
    (R : SepProp) (ra : Int64) (t : MachineData) (τ : Pend) (c : NumSt) :
    (cutsN V G dm dd lows x R ra t).Region ((rangeWC (imT0E V G en) dm dd lows.lows en).Outcome dd (lows.args x) R ra t) (.mmrun τ c) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hbp, hbx, h12, h13, h14, h15, hdf, hkept⟩, hF, ⟨⟨hk0, hcut⟩, hlook⟩, hcx, hk12, hmk, ⟨hNn, hNok, hN1, hNo, hNi, hNw⟩, hpend, hroot⟩ :=
    hpre
  obtain ⟨hdft, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, ⟨hsl, hnin, hngeo, hnw, hsh⟩, hlim48, hdd32, hrsp32, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  have hW := numIn_whole hnin hargs htop hracc
  obtain ⟨Al, hAl⟩ := hW.dec
  obtain ⟨hvok1, htok, hsame⟩ := id hvok
  obtain ⟨hvacc1, htacc⟩ := id hvacc
  have hS : WrOK s.regs.r14.toBitVec 4096 := by
    have hacc' := hacc
    rw [← h14, ← h15] at hacc'
    exact hacc'.1
  have hrd3640 : RdOK (s.regs.r14.toBitVec + 3640#64) 4 := RdOK.of_wr (hS.sub 3640 4 (by lia))
  have hkey := numKey hN1 hNok.num (r := s.regs.rbp.toBitVec) (by rw [hbp]; exact hcx)
  have hr' : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 32 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hroom := hlimr hlook
  simp only [CallMemR, Cells, NumCells]
  rw [← h14]
  obtain ⟨T, hT⟩ : ∃ T : SepProp, T = ((s.regs.r14.toBitVec + oWn) ↦₆₄* c.wn) := ⟨_, rfl⟩
  rw [← hT]
  xrun hk
  xcallHe hgo with (gArgsN lows Al x t c (x.st.lbr t.regs.rdi.toBitVec.toNat - t.regs.rcx.toBitVec.toNat)) (frame := Fp)
  case Fp =>
    exact ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
      (((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        (memRegion s.regs.rsp.toBitVec 8 ∗ (tblCellsD s.regs.r14.toBitVec (τ.run x.vi.2) ∗ R))))
  case hd => lia
  case hmem =>
    simp only [goDC, goWC, gArgsN, doorT, tblCellsE, NumCells, WalkCellsM, WalkCells, StateCells, StoreCells2, HotCellsApp2, HotCells,
      callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [lowCells_join, hT]
    xent
  case hal => rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [goDC, goWC, gArgsN, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨hok, hvok1, hAl, by simp only [List.length_append]; lia, hW.key hk0, hW.le,
      by rw [hdi]; exact hrdi, by rw [hdi]; exact hdec, by rw [hbp]; exact hcx, by rw [hdi, hbp]; exact hcut, hkey, hN1, hlen,
      hwb, hsl, hNok, NInvQ_none.mpr hNi, hNw, fun e => absurd e (Nat.ne_of_lt hNo), by show 48 + ConLecheX86.F2.Prove.Walk.classRoom dm ≤ x.lim.toNat; unfold ConLecheX86.F2.Prove.Walk.classRoom; lia, ?_, ⟨⟨by rw [hbp]; exact (hroot.bound hF).1, nofun⟩, (hroot.bound hF).2.1, hroot.2⟩,
      shut_whole lows.lows (hroot.bound hF).2.2 hroot.2, by unfold ConLecheX86.F2.Prove.Walk.classRoom; lia,
      by unfold ConLecheX86.F2.Prove.Walk.classRoom; rw [hr']; lia⟩, by unfold ConLecheX86.F2.Prove.Walk.classRoom; lia, by unfold ConLecheX86.F2.Prove.Walk.classRoom; rw [hr']; lia,
      by rw [h14]; exact hngeo⟩
    intro hl
    rw [hr'] at hl ⊢
    have := hlimr (by lia)
    unfold ConLecheX86.F2.Prove.Walk.classRoom; lia
  case hacc =>
    simp only [goDC, goWC, gArgsN, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14, h15]
    exact ⟨hacc, hvacc1, hwacc, hW.rd, hnw⟩
  case hstk =>
    show StackAt (dd - 32) (s.regs.rsp.toBitVec - 8)
    rw [hsp]; exact stk_call32 hstk (by lia) hdd (Nat.le_refl _)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
    exact Runs.done (Or.inl (rng_exhW (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
      (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm')))))))
  case hret =>
    intro s' _
    simp only [goDC]
    refine wpS_openE fun st' => wpS_openE fun img' => wpS_openE fun vi' => wpS_openE fun gen' =>
      wpS_openE fun ws' => wpS_openE fun c' => wpS_openE fun nst' => wpS_pure fun hφ => ?_
    obtain ⟨hrun, hok', hvok', hvacc', hgr, hlen', hsl', hnn', hNok', hNi', hNw', -⟩ := hφ
    clear hkey
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    obtain ⟨NC, hNC⟩ : ∃ NC : SepProp, NC = NumCells s.regs.r14.toBitVec nst' := ⟨_, rfl⟩
    rw [← hNC]
    have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hrR : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := by rw [← ht]; exact hrS
    have e8 : s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec - 16#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e16 : s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec - 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hrQ : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := by
      rw [e8]; exact hstk.rd hdd (j := 16) (by lia) (by lia)
    have hrP : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := by
      rw [e16]; exact hstk.rd hdd (j := 8) (by lia) (by lia)
    have hrP' : RdOK (s.regs.rsp.toBitVec + 8#64 + 8#64) 8 := by
      rw [show s.regs.rsp.toBitVec + 8#64 + 8#64 = s.regs.rsp.toBitVec + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; exact hrP
    have hrR' : RdOK (s.regs.rsp.toBitVec + 8#64 + 8#64 + 8#64) 8 := by
      rw [show s.regs.rsp.toBitVec + 8#64 + 8#64 + 8#64 = s.regs.rsp.toBitVec + 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; exact hrR
    have hrd3584 : RdOK (s.regs.r14.toBitVec + 3584#64) 8 := RdOK.of_wr (hS.sub 3584 8 (by lia))
    simp only [gArgsN, callEntry, Reg64s.get64, Reg64s.set64, afterCall] at hrun hvacc' hgr hnn' hNi' hNw'
    rw [hdi, hbp] at hrun
    have hrun := (revGo_whole lows.lows x _ _ _).symm.trans hrun
    have hout : NumOut en lows.lows (lows.args x) t.regs.rdi.toBitVec.toNat st' nst' := Or.inr (Or.inr ⟨hmk, numRose_out hNn hnn', hNok', NInvQ_none.mp hNi', hNw'⟩)
    have hq := range_go x.size_args hk0 hcut hcx hrun
    have hpp' := hpp x t τ hvok hok.wf hargs hdec hrdi hcx htacc hpend _ st' hq
    cases τ with
    | t1 Y ws1 =>
      obtain ⟨⟨hY32, hYlen⟩, hl1, -, -⟩ := id hpend
      have hgend := MB.geom_end1 htok.geom
      have hY24 : (Y + 24#64).toNat = Y.toNat + 24 := MB.toNat_add_c (by lia)
      have hi3 : (Y.toNat + 24) / 8 = Y.toNat / 8 + 3 := by lia
      have e24 : (Y.toNat + 24) % 8 = 0 := by lia
      have hw24 : WrOK (x.vi.2.base + Y + 24#64) 8 := MB.slot_wr htacc.1 24 (by lia)
      obtain ⟨htok', hsame', htacc'⟩ := hpp'
      simp only [tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.run, Pend.img, Pend.P]
      xrun hk
      xend
      refine rangeWC_ret st' img' ((vi', Pend.fin x.vi.2 s'.regs.rax.toBitVec (.t1 Y ws1)) : V.Img × TblImg)
        t.regs.rsi.toBitVec (BitVec.ofNat 64 x.vs.length) gen' ws' c' nst' hdd ?_ rfl ⟨hbx, rfl, h12, rfl, h14, h15⟩
        hkept ⟨hq, hok', ⟨hvok', htok', hsame'⟩, ⟨by rw [← h14]; exact hvacc', htacc'⟩, hgr, hlen', hsl', hout⟩ ?_
      · show s.regs.rsp.toBitVec + 32#64 = _
        rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · rw [ht, grant5' _ (by lia) hdd, ← h14, ← h15, imT0_cells]
        simp only [Cells, StoreCells2, HotCellsApp2, HotCells, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.fin]
        simp only [gArgsN, doorT, hNC, WalkCellsM, WalkCells, StateCells, StoreCells2, HotCellsApp2, HotCells, hi3, e24,
          putW_W64] at hm
        rw [lowCells_join] at hm
        xsep hm
    | t2 Y ws2 =>
      obtain ⟨⟨hY64, hYlen⟩, ⟨hl2, -⟩, -⟩ := id hpend
      have hgend := MB.geom_end2 htok.geom
      have hY32 : (Y + 8#64 + 24#64).toNat = Y.toNat + 32 := by
        rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; lia
      have hY8 : (Y + 8#64).toNat = Y.toNat + 8 := MB.toNat_add_c (c := 8) (by lia)
      have hi4 : ((Y + 8#64).toNat + 24) / 8 = Y.toNat / 8 + 4 := by lia
      have e32 : ((Y + 8#64).toNat + 24) % 8 = 0 := by lia
      have hw32 : WrOK (x.vi.2.base2 + (Y + 8#64) + 24#64) 8 := by
        have := MB.slot_wr (Y := Y) htacc.2.1 32 (by lia)
        have e : x.vi.2.base2 + (Y + 8#64) + 24#64 = x.vi.2.base2 + Y + BitVec.ofNat 64 32 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e]; exact this
      obtain ⟨htok', hsame', htacc'⟩ := hpp'
      simp only [tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.run, Pend.img, Pend.P, MB.slot2_assoc]
      xrun hk
      xend
      refine rangeWC_ret st' img' ((vi', Pend.fin x.vi.2 s'.regs.rax.toBitVec (.t2 Y ws2)) : V.Img × TblImg)
        t.regs.rsi.toBitVec (BitVec.ofNat 64 x.vs.length) gen' ws' c' nst' hdd ?_ rfl ⟨hbx, rfl, h12, rfl, h14, h15⟩
        hkept ⟨hq, hok', ⟨hvok', htok', hsame'⟩, ⟨by rw [← h14]; exact hvacc', htacc'⟩, hgr, hlen', hsl', hout⟩ ?_
      · show s.regs.rsp.toBitVec + 32#64 = _
        rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · rw [ht, grant5' _ (by lia) hdd, ← h14, ← h15, imT0_cells]
        simp only [Cells, StoreCells2, HotCellsApp2, HotCells, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.fin,
          MB.slot2_assoc]
        simp only [gArgsN, doorT, hNC, WalkCellsM, WalkCells, StateCells, StoreCells2, HotCellsApp2, HotCells, hi4, e32,
          putW_W64] at hm
        rw [lowCells_join] at hm
        xsep hm
    | t3 B Y ws3 =>
      obtain ⟨hB, ⟨hY144, hYl⟩, ⟨hl2, -⟩, -⟩ := id hpend
      have hlen3 := htok.long.len
      have hB' : s.regs.r14.toBitVec + 2490368#64 = B := by rw [h14]; exact hB.symm
      have hY8 : (Y + 8#64).toNat = Y.toNat + 8 := MB.toNat_add_c (c := 8) (by lia)
      have hi1 : (Y.toNat + 8) / 8 = Y.toNat / 8 + 1 := by lia
      have e8' : (Y.toNat + 8) % 8 = 0 := by lia
      have hw8 : WrOK (B + Y + 8#64) 8 := by
        have := MB.slot_wr (Y := Y) htacc.2.2.1.1 8 (by lia)
        rw [hB]; exact this
      obtain ⟨htok', hsame', htacc'⟩ := hpp'
      simp only [tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.run, Pend.img, Pend.P]
      rw [hB']
      xrun hk
      xend
      refine rangeWC_ret st' img' ((vi', Pend.fin x.vi.2 s'.regs.rax.toBitVec (.t3 B Y ws3)) : V.Img × TblImg)
        t.regs.rsi.toBitVec (BitVec.ofNat 64 x.vs.length) gen' ws' c' nst' hdd ?_ rfl ⟨hbx, rfl, h12, rfl, h14, h15⟩
        hkept ⟨hq, hok', ⟨hvok', htok', hsame'⟩, ⟨by rw [← h14]; exact hvacc', htacc'⟩, hgr, hlen', hsl', hout⟩ ?_
      · show s.regs.rsp.toBitVec + 32#64 = _
        rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · rw [ht, grant5' _ (by lia) hdd, ← h14, ← h15, imT0_cells]
        simp only [Cells, StoreCells2, HotCellsApp2, HotCells, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.fin]
        rw [hB']
        simp only [gArgsN, doorT, hNC, WalkCellsM, WalkCells, StateCells, StoreCells2, HotCellsApp2, HotCells, hi1, e8',
          putW_W64] at hm
        rw [lowCells_join] at hm
        xsep hm

/-- The region `run`, as the cut file states it. -/
theorem r_run : r_run_stmt := fun hgo hk x R ra t c => MB.r_run hgo hk x R ra t c

end ConLecheX86.F2.Prove.Kept.RangeMF3
