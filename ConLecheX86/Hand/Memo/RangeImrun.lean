import ConLecheX86.Hand.Memo.RangeBound

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.RangeMF3
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Range
open ConLecheX86.Prove.Walk (memo_bump memo_wrap clearStamps length_clearStamps StampsLe aWords)
open ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells goWC clearC rangeWC numW wnWords oWn)

variable [XHost]

/-- The state with `r9` written as the value it is known to hold. -/
theorem MB.wpS_r9 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {a : BitVec 64} (h9 : s.regs.r9.toBitVec = a)
    (hw : wpS p Q E { s with regs := { s.regs with r9 := ⟨a⟩ } } M) : wpS p Q E s M := by
  subst h9
  exact hw

set_option maxHeartbeats 4000000 in
theorem MB.r_imrun {V : Tables2} {G : TblImg} {en : BitVec 32} {dm dd : Nat} {lows : Gh} (hcl : clearC.Meets 16 (Kraken.Labels.label! "wk_clear")) {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Kept.RangeCodeF3.code_inst_rev_range_c k) (x : Args (imT0E V G en))
    (R : SepProp) (ra : Int64) (t : MachineData) (τ : Pend) :
    (cutsN V G dm dd lows x R ra t).Region ((rangeWC (imT0E V G en) dm dd lows.lows en).Outcome dd (lows.args x) R ra t) (.imrun τ) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hcx'⟩, hk12, hr9, hpend⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd32, hrsp32, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨-, hnin, hng, ⟨hwT, hwK⟩, hsh⟩ := id hsl
  have hrdy : ConLecheX86.F2.Prove.Walk.Wn.NumReady (arrOf (lows.lows ++ x.vs)) (lows.lows ++ x.vs).length lows.B x.st lows.nst := hnin.2.1
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hng' : ConLecheX86.F2.Prove.Walk.Wn.NumGeom s.regs.r14.toBitVec := by rw [h14]; exact hng
  have hwT' : WrOK (s.regs.r14.toBitVec + oWn) (8 * wnWords) := by rw [h14]; exact hwT
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := (hacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf.cap_le
  have hdec' := hdec
  rw [← hdi] at hdec'
  obtain ⟨-, hdiw, -⟩ := MkApp.kid_facts2 hok (by rw [hdec']; rfl)
  have hrdi' : s.regs.rdi.toBitVec.toNat < x.img.us.length := by lia
  have hdxv : s.regs.rdx.toBitVec = BitVec.ofNat 64 x.vs.length := by rw [hdx]; exact rdx_eq hrdx
  have hpw : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    rw [hsp]; exact hstk.wr hdd (j := 8) (by lia) (by lia)
  have hpw2 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := by
    rw [hsp]; exact hstk.wr hdd (j := 16) (by lia) (by lia)
  have hpw2' : WrOK (s.regs.rsp.toBitVec - 8#64 - 8#64) 8 := by rw [sub8_8]; exact hpw2
  refine MB.wpS_r9 hr9 ?_
  simp only [MemF]
  rw [grant3 _ (by lia) hdd]
  simp only [Cells, StoreCells2, HotCellsApp2, HotCells, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, frameN, NumCells]
  rw [← h14]
  generalize hN0 : numW lows.nst.num = n0
  generalize hO0 : numW lows.nst.old = o0
  have hrootOf : s.regs.rdx.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16))) - s.regs.rcx.toBitVec) = false →
      RootIn x t := fun h => rootIn_kept hok.wf hdec hcx' hL.2 hL.1 hk12 hsh (by rw [hdx]; exact hrdx) (by rw [hcx]) (by rw [range_lbr hok hdec', hdi]) h
  have hlookOf : (s.regs.rsp.toBitVec + 4096#64).ult x.lim = false → x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat + 4096 := fun h => by
    simp only [BitVec.ult, decide_eq_false_iff_not, hsp, BitVec.toNat_add, BitVec.toNat_ofNat] at h; lia
  xrun hk
  ·
    xend
    exact rng_exhW (g := lows) h14 h15 hdf hkept (SepProp.Satisfies.mono (by repeat (first | exact ConLecheX86.F2.Prove.Kept.RangeMF3.af_base | refine ConLecheX86.F2.Prove.Kept.RangeMF3.af_cons ?_)) hm)
  ·
    xcut (.genm τ)
    · exact ⟨⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hcx, hbx, h12, h13, h14, h15, hdf, hkept⟩, hsi, hdx, hcx⟩, hF, ⟨hL, hlookOf (by with_reducible assumption)⟩, hcx', hk12, hpend⟩
    · show Satisfies (CallMemE dd x (frameN lows x t R) ra t _ x.gen x.ws x.c0 (τ.run x.vi.2)) _
      simp only [CallMemE, Cells, StoreCells2, HotCellsApp2, HotCells, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.run, frameN, NumCells]
      rw [hbp] at hm
      rw [BitVec.sub_add_cancel, sub8_8, ← h14, hN0, hO0]
      xsep hm
  ·
    have hroot := hrootOf (by assumption)
    xcut (.mmplain τ)
    · exact ⟨⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hcx, hbx, h12, h13, h14, h15, hdf, hkept⟩, hsi, hdx, hcx⟩,
        hF, ⟨hL, hlookOf (by with_reducible assumption)⟩, hcx', hk12, by have h := markOf_lt (us := x.img.us) (h := s.regs.rdi.toBitVec.toNat) (by assumption); rwa [hdi] at h, hpend, hroot⟩
    · show Satisfies (CallMemE dd x (frameN lows x t R) ra t _ x.gen x.ws x.c0 (τ.run x.vi.2)) _
      simp only [CallMemE, Cells, StoreCells2, HotCellsApp2, HotCells, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.run, frameN, NumCells]
      rw [hbp] at hm
      rw [BitVec.sub_add_cancel, sub8_8, ← h14, hN0, hO0]
      xsep hm
  ·
    have hroot := hrootOf (by assumption)
    have hnc : lows.nst.num + 1 < 2 ^ 16 := by
      have h4 : decide (4294967296 ≤ 65536 + n0.toNat) = false := by assumption
      rw [← hN0, ConLecheX86.F2.Prove.Walk.Wn.numW_toNat hrdy.num] at h4
      simp only [decide_eq_false_iff_not] at h4; lia
    have hmk : 240 ≤ (markOf x.img.us t.regs.rdi.toBitVec.toNat).toNat := by have h := markOf_ge (us := x.img.us) (h := s.regs.rdi.toBitVec.toNat) (by assumption); rwa [hdi] at h
    xcut (.mmrun τ { lows.nst with num := lows.nst.num + 1 })
    · exact ⟨⟨(by first
          | (show s.regs.rsp.toBitVec - 24#64 = _; rw [hsp])
          | (show s.regs.rsp.toBitVec - 8#64 - 8#64 - 8#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
          | (show s.regs.rsp.toBitVec - 16#64 - 8#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))),
        hdi, hcx, hbx, h12, h13, h14, h15, hdf, hkept⟩, hF, ⟨hL, hlookOf (by with_reducible assumption)⟩, hcx', hk12, hmk, numRun_step hrdy hnc, hpend, hroot⟩
    · show Satisfies (CallMemR dd x (NumCells t.regs.r14.toBitVec { lows.nst with num := lows.nst.num + 1 } ∗ (lowCells t.regs.rsi.toBitVec lows.lows x.vs ∗ R)) ra t _
        x.gen x.ws x.c0 (τ.run x.vi.2)) _
      simp only [CallMemR, Cells, StoreCells2, HotCellsApp2, HotCells, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.run, NumCells]
      rw [← numW_succ hnc, ← h14, hN0, hO0]
      rw [hsi, hdxv, hbp, h13] at hm
      try rw [hcx] at hm
      try simp only [sub8_8, sub16_8, sub24_8] at hm
      rw [grant3 (s.regs.rsp.toBitVec - 16#64) (dd := dd - 16) (by lia) (by lia),
        show dd - 16 - 16 = dd - 32 by lia] at hm
      simp only [sub16_8, sub24_8] at hm
      simp only [sub8_8, sub16_8, sub24_8, sub24_add24, sub24_add16, sub24_add8]
      xsep hm
  ·
    have hroot := hrootOf (by assumption)
    have hc : ¬ lows.nst.num + 1 < 2 ^ 16 := by
      have h4 : decide (4294967296 ≤ 65536 + n0.toNat) = true := by assumption
      rw [← hN0, ConLecheX86.F2.Prove.Walk.Wn.numW_toNat hrdy.num] at h4
      simp only [decide_eq_true_eq] at h4; lia
    have hmk : 240 ≤ (markOf x.img.us t.regs.rdi.toBitVec.toNat).toNat := by have h := markOf_ge (us := x.img.us) (h := s.regs.rdi.toBitVec.toNat) (by assumption); rwa [hdi] at h
    have h0 : n0 + 65536#32 = numW 0 := by rw [← hN0]; exact numW_last hrdy.num hc
    rw [h0]
    xcallHe hcl with (⟨0, lows.nst.old, lows.nst.wn, lows.nst.wk⟩ : NumSt) (frame := Fw)
    case Fw =>
      exact ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
        ((s.regs.r14.toBitVec + 456#64) ↦₆₄ s.regs.rdx.toBitVec) ∗
        ((s.regs.r14.toBitVec + 448#64) ↦₆₄ s.regs.rsi.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 32#64 - BitVec.ofNat 64 (dd - 32)) (dd - 32) ∗
        StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi.1 ∗
        tblCellsE s.regs.r14.toBitVec (τ.run x.vi.2) en ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
        ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* x.ws) ∗ ((s.regs.r14.toBitVec + 3840#64) ↦₆₄ x.c0) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (t.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * x.vs.length)) x.vs ∗ (lowCells t.regs.rsi.toBitVec lows.lows x.vs ∗ R)
    case hd => decide
    case hmem =>
      simp only [clearC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, StoreCells2, HotCellsApp2, HotCells, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells,
        tbl3Cells, tagCells, Pend.run, NumCells]
      rw [hO0, sub8_8', sub16_16r, region16r, grant3 (s.regs.rsp.toBitVec - 16#64) (dd := dd - 16) (by lia) (by lia), show dd - 16 - 16 = dd - 32 by lia]
      simp only [sub16_8, sub24_8]
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs => exact ⟨hrdy.len, hng'⟩
    case hacc => exact ⟨hwS, hwT'⟩
    case hstk =>
      show StackAt 16 (s.regs.rsp.toBitVec - 8#64 - 8)
      rw [hsp]; exact stk_call16 hstk (by lia) hdd (by lia)
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
      exact Runs.done (Or.inl (rng_exhW (g := lows) (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
        (SepProp.Satisfies.mono (by repeat (first | exact ConLecheX86.F2.Prove.Kept.RangeMF3.af_base | refine ConLecheX86.F2.Prove.Kept.RangeMF3.af_cons ?_)) hm')))
    case hret =>
      intro s' _
      simp only [clearC]
      refine wpS_pure fun hφ => ?_
      obtain ⟨hdi', -, -, -, -, htn⟩ := hφ
      xrun hk
      xcut (.mmrun τ lows.nst.cleared)
      · exact ⟨⟨(by first
          | (show s.regs.rsp.toBitVec - 24#64 = _; rw [hsp])
          | (show s.regs.rsp.toBitVec - 8#64 - 8#64 - 8#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
          | (show s.regs.rsp.toBitVec - 16#64 - 8#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))),
          hdi'.trans hdi, hcx, hbx, h12, h13, h14, h15, rfl, hkept⟩, hF, ⟨hL, hlookOf (by with_reducible assumption)⟩, hcx', hk12, hmk, numRun_clear hc hrdy.wk htn, hpend, hroot⟩
      · show Satisfies (CallMemR dd x (NumCells t.regs.r14.toBitVec lows.nst.cleared ∗ (lowCells t.regs.rsi.toBitVec lows.lows x.vs ∗ R)) ra t _
          x.gen x.ws x.c0 (τ.run x.vi.2)) _
        simp only [CallMemR, Cells, StoreCells2, HotCellsApp2, HotCells, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.run, NumCells]
        simp only [StoreCells2, HotCellsApp2, HotCells, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.run, NumCells, ConLecheX86.F2.Prove.Walk.Wn.NumSt.cleared] at hm ⊢
        rw [← h14]
        rw [hsi, hdxv, hbp, h13] at hm
        try simp only [sub8_8, sub8_8', sub16_8, sub16_8', sub24_8, sub24_8', sub16_16r, region16r] at hm
        simp only [sub8_8, sub16_8, sub24_8, sub24_add24, sub24_add16, sub24_add8]
        xsep hm

/-- `imrun` in the cut file's form. -/
theorem r_imrun : r_imrun_stmt := fun hcl hk x R ra t τ => MB.r_imrun hcl hk x R ra t τ

end ConLecheX86.F2.Prove.Kept.RangeMF3
