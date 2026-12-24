import ConLecheX86.Hand.Memo.RangeBound

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.RangeMF3
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Range
open ConLecheX86.Prove.Walk (memo_bump memo_wrap clearStamps length_clearStamps StampsLe aWords)
open ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells goNC clearC rangeWC numW wnWords oWn)

variable [XHost]

/-- The walk call's arguments at the view `V`: the call's ghost values with the other tables' image `x.vi.1`, the
generation `gen`, the area `ws`, whether the live slots hold (`mi`), the cell 3840 `c`. -/
def gArgsI {V : Tables2} {G : TblImg} (x : Args (imT0 V G)) (t : MachineData) (gen : BitVec 32)
    (ws : List (BitVec 64)) (mi : Bool) (c : BitVec 64) : GoMArgs V :=
  ⟨⟨x.st, x.img, x.vi.1, x.As, x.vs, t.regs.rsi.toBitVec, x.vs.length, x.E, ws, x.wbase, gen, x.lim, mi⟩, c, ConLecheX86.F2.Prove.Walk.Rest.none⟩

namespace MB

/-- The cells of the call's image at the view `imT0 V G`. -/
theorem cells_vi {V : Tables2} {G : TblImg} (S : BitVec 64) (x : Args (imT0 V G)) :
    (imT0 V G).cells S x.vi = (V.cells S x.vi.1 ∗ tblCells0 S x.vi.2) := rfl

/-- A word of a slot inside a writable table. -/
theorem slot_wr {b Y : BitVec 64} {n : Nat} (h : WrOK b n) (c : Nat) (hc : Y.toNat + c + 8 ≤ n) :
    WrOK (b + Y + BitVec.ofNat 64 c) 8 := by
  have e : b + Y + BitVec.ofNat 64 c = b + BitVec.ofNat 64 (Y.toNat + c) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [e]; exact h.sub _ _ (by lia)

omit [XHost] in
theorem toNat_add_c {Y : BitVec 64} {c : Nat} (h : Y.toNat + c < 2 ^ 64) :
    (Y + BitVec.ofNat 64 c).toNat = Y.toNat + c := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia

omit [XHost] in
/-- The first table does not wrap. -/
theorem geom_end1 {m : TblImg} (hg : TblGeom m) : m.base.toNat + 8 * m.ws.length ≤ 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, -, -, h, -, -⟩ := hg
  lia

omit [XHost] in
/-- The second table does not wrap. -/
theorem geom_end2 {m : TblImg} (hg : TblGeom m) : m.base2.toNat + 8 * m.ws2.length ≤ 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, hb2, hl2, h, -, -⟩ := hg
  lia

omit [XHost] in
theorem slot2_assoc (b Y : BitVec 64) : b + Y + 8#64 = b + (Y + 8#64) := by
  rw [BitVec.add_assoc]

end MB

set_option maxHeartbeats 4000000 in
theorem MB.r_base {V : Tables2} {G : TblImg} {dm dd : Nat} {lows : Gh} (hcl : clearC.Meets 16 (Kraken.Labels.label! "inst_rev_n_clear")) {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Kept.RangeCodeF3.code_inst_rev_range_c k) (x : Args (imT0 V G))
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsN V G dm dd lows x R ra t).Region ((rangeWC (imT0 V G) dm dd lows.lows).Outcome dd (lows.args x) R ra t) .base := by
  xenter hk
  obtain ⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hcut, hcx'⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd32, hrsp32, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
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
  obtain ⟨-, hnin, hng, hwT, hsh⟩ := id hsl
  have hrdy : ConLecheX86.F2.Prove.Walk.Wn.NumReady (arrOf (lows.lows ++ x.vs)) (lows.lows ++ x.vs).length lows.B x.st lows.nst := hnin.2.1
  have hng' : ConLecheX86.F2.Prove.Walk.Wn.NumGeom s.regs.r14.toBitVec := by rw [h14]; exact hng
  have hwT' : WrOK (s.regs.r14.toBitVec + oWn) (8 * wnWords) := by rw [h14]; exact hwT
  simp only [MemF]
  rw [grant3 _ (by lia) hdd]
  simp only [Cells, StoreCells2, HotCellsApp2, HotCells, frameN, NumCells]
  rw [← h14]
  generalize hN0 : numW lows.nst.num = n0
  generalize hO0 : numW lows.nst.old = o0
  have hdxS : s.regs.rdx.toBitVec.toNat = x.vs.length := by rw [hdx]; exact hrdx
  have hdi32 : s.regs.rdi.toBitVec.toNat < 2 ^ 32 := by rw [hdi]; exact hrdi
  have hLof : (s.regs.rdx.toBitVec == 0#64) = false → Live x t := by
    intro h0
    have h' : s.regs.rdx.toBitVec ≠ 0#64 := by simpa using h0
    have h'' : s.regs.rdx.toBitVec.toNat ≠ 0 := fun h => h' (BitVec.eq_of_toNat_eq (by simpa using h))
    exact ⟨by lia, hcut⟩
  have hrR : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hrS
  have hrg : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)))).toNat = x.st.lbr t.regs.rdi.toBitVec.toNat := by
    rw [range_lbr hok hdec', hdi]
  have hrootOf : (BitVec.setWidth 32 (BitVec.setWidth 16 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)) == 65535#32) = false →
      s.regs.rdx.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16))) - s.regs.rcx.toBitVec) = false →
      RootIn x t := fun h1 h2 => rootIn_test hcx' hcut (by rw [← hdi]; exact range_known hok hdec' h1) hdxS (by rw [hcx]) hrg h2
  have hlookOf : (s.regs.rsp.toBitVec + 4096#64).ult x.lim = false → x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat + 4096 := fun h => by
    simp only [BitVec.ult, decide_eq_false_iff_not, hsp, BitVec.toNat_add, BitVec.toNat_ofNat] at h; lia
  xrun hk
  ·
    xend
    exact rng_exhW (g := lows) h14 h15 hdf hkept (SepProp.Satisfies.mono (by repeat (first | exact ConLecheX86.F2.Prove.Kept.RangeMF3.af_base | refine ConLecheX86.F2.Prove.Kept.RangeMF3.af_cons ?_)) hm)
  ·
    xcut .gen
    · exact ⟨⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hcx, hbx, h12, h13, h14, h15, hdf, hkept⟩, hdx⟩, hF, ⟨hLof (by assumption), hlookOf (by with_reducible assumption)⟩, hcx'⟩
    · show Satisfies (CallMem dd x (frameN lows x t R) ra t _ x.gen x.ws x.c0) _
      simp only [CallMem, MB.cells_vi, Cells, StoreCells2, HotCellsApp2, HotCells, frameN, NumCells]
      rw [hsi, hdxv, hbp] at hm
      rw [BitVec.sub_add_cancel, sub8_8, ← h14, hN0, hO0]
      xsep hm
  ·
    xcut .gen
    · exact ⟨⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hcx, hbx, h12, h13, h14, h15, hdf, hkept⟩, hdx⟩, hF, ⟨hLof (by assumption), hlookOf (by with_reducible assumption)⟩, hcx'⟩
    · show Satisfies (CallMem dd x (frameN lows x t R) ra t _ x.gen x.ws x.c0) _
      simp only [CallMem, MB.cells_vi, Cells, StoreCells2, HotCellsApp2, HotCells, frameN, NumCells]
      rw [hsi, hdxv, hbp] at hm
      rw [BitVec.sub_add_cancel, sub8_8, ← h14, hN0, hO0]
      xsep hm
  ·
    have hL := hLof (by assumption)
    have hroot := hrootOf (by assumption) (by assumption)
    xcut .plain
    · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hcx, hbx, h12, h13, h14, h15, hdf, hkept⟩,
        hF, ⟨hL, hlookOf (by with_reducible assumption)⟩, hcx', by have h := markOf_lt (us := x.img.us) (h := s.regs.rdi.toBitVec.toNat) (by assumption); rwa [hdi] at h, hroot⟩
    · show Satisfies (CallMem dd x (frameN lows x t R) ra t _ x.gen x.ws x.c0) _
      simp only [CallMem, MB.cells_vi, Cells, StoreCells2, HotCellsApp2, HotCells, frameN, NumCells]
      rw [hsi, hdxv, hbp] at hm
      rw [BitVec.sub_add_cancel, sub8_8, ← h14, hN0, hO0]
      xsep hm
  ·
    have hL := hLof (by assumption)
    have hroot := hrootOf (by assumption) (by assumption)
    have hnc : lows.nst.num + 1 < 2 ^ 16 := by
      have h4 : decide (4294967296 ≤ 65536 + n0.toNat) = false := by assumption
      rw [← hN0, ConLecheX86.F2.Prove.Walk.Wn.numW_toNat hrdy.num] at h4
      simp only [decide_eq_false_iff_not] at h4; lia
    have hmk : 240 ≤ (markOf x.img.us t.regs.rdi.toBitVec.toNat).toNat := by have h := markOf_ge (us := x.img.us) (h := s.regs.rdi.toBitVec.toNat) (by assumption); rwa [hdi] at h
    xcut (.run { lows.nst with num := lows.nst.num + 1 })
    · exact ⟨⟨(by first
          | (show s.regs.rsp.toBitVec - 24#64 = _; rw [hsp])
          | (show s.regs.rsp.toBitVec - 8#64 - 8#64 - 8#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
          | (show s.regs.rsp.toBitVec - 16#64 - 8#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))),
        hdi, hcx, hbx, h12, h13, h14, h15, hdf, hkept⟩, hF, ⟨hL, hlookOf (by with_reducible assumption)⟩, hcx', hmk, numRun_step hrdy hnc, hroot⟩
    · show Satisfies (CallMemR dd x (NumCells t.regs.r14.toBitVec { lows.nst with num := lows.nst.num + 1 } ∗ (lowCells t.regs.rsi.toBitVec lows.lows x.vs ∗ R)) ra t _
        x.gen x.ws x.c0 x.vi.2) _
      simp only [CallMemR, Cells, StoreCells2, HotCellsApp2, HotCells, NumCells]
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
    have h0 : s.regs.rdx.toBitVec = 0#64 := by assumption
    have hk0 : x.vs.length = 0 := by rw [← hdxS, h0]; rfl
    have hrax : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = t.regs.rdi.toBitVec.toNat := by
      rw [zext_rdi hdi32, hdi]
    xend
    refine rangeWC_same hsl.1 (rng_retN x.st x.img x.vi x.top0 x.k0 x.gen x.ws x.c0 hdd ?_ hdf ?_ Kept.intro
      ⟨?_, hok, hvok, hvacc, Grow2.refl _, hlen, TabOutN.same _ _ _ _⟩ ?_)
    · rw [hsp]
    · exact ⟨hbx, hbp, h12, h13, h14, h15⟩
    · rw [range_zero hk0]; exact congrArg (fun v => some (v, x.st)) hrax.symm
    · rw [← hsp, ← h14, ← h15, MB.cells_vi, grant3 _ (by lia) hdd, sub8_8]
      simp only [Cells, StoreCells2, HotCellsApp2, HotCells, frameN, NumCells]
      rw [← h14, hN0, hO0]
      xsep hm
  ·
    have hL := hLof (by assumption)
    have hroot := hrootOf (by assumption) (by assumption)
    have hc : ¬ lows.nst.num + 1 < 2 ^ 16 := by
      have h4 : decide (4294967296 ≤ 65536 + n0.toNat) = true := by assumption
      rw [← hN0, ConLecheX86.F2.Prove.Walk.Wn.numW_toNat hrdy.num] at h4
      simp only [decide_eq_true_eq] at h4; lia
    have hmk : 240 ≤ (markOf x.img.us t.regs.rdi.toBitVec.toNat).toNat := by have h := markOf_ge (us := x.img.us) (h := s.regs.rdi.toBitVec.toNat) (by assumption); rwa [hdi] at h
    have h0 : n0 + 65536#32 = numW 0 := by rw [← hN0]; exact numW_last hrdy.num hc
    rw [h0]
    xcallHe hcl with (⟨0, lows.nst.old, lows.nst.wn⟩ : NumSt) (frame := Fw)
    case Fw =>
      exact ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
        ((s.regs.r14.toBitVec + 456#64) ↦₆₄ s.regs.rdx.toBitVec) ∗
        ((s.regs.r14.toBitVec + 448#64) ↦₆₄ s.regs.rsi.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 32#64 - BitVec.ofNat 64 (dd - 32)) (dd - 32) ∗
        StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi.1 ∗
        tblCells0 s.regs.r14.toBitVec x.vi.2 ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
        ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* x.ws) ∗ ((s.regs.r14.toBitVec + 3840#64) ↦₆₄ x.c0) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (t.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * x.vs.length)) x.vs ∗ (lowCells t.regs.rsi.toBitVec lows.lows x.vs ∗ R)
    case hd => decide
    case hmem =>
      simp only [clearC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, StoreCells2, HotCellsApp2, HotCells, NumCells]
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
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s' _
      simp only [clearC]
      refine wpS_pure fun hφ => ?_
      obtain ⟨hdi', -, -, -, -⟩ := hφ
      xrun hk
      xcut (.run ⟨1, 0, List.replicate wnWords 0#64⟩)
      · exact ⟨⟨(by first
          | (show s.regs.rsp.toBitVec - 24#64 = _; rw [hsp])
          | (show s.regs.rsp.toBitVec - 8#64 - 8#64 - 8#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
          | (show s.regs.rsp.toBitVec - 16#64 - 8#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))),
          hdi'.trans hdi, hcx, hbx, h12, h13, h14, h15, rfl, hkept⟩, hF, ⟨hL, hlookOf (by with_reducible assumption)⟩, hcx', hmk, numRun_clear hc, hroot⟩
      · show Satisfies (CallMemR dd x (NumCells t.regs.r14.toBitVec ⟨1, 0, List.replicate wnWords 0#64⟩ ∗ (lowCells t.regs.rsi.toBitVec lows.lows x.vs ∗ R)) ra t _
          x.gen x.ws x.c0 x.vi.2) _
        simp only [CallMemR, Cells, StoreCells2, HotCellsApp2, HotCells, NumCells]
        simp only [StoreCells2, HotCellsApp2, HotCells, NumCells] at hm
        rw [← h14]
        rw [hsi, hdxv, hbp, h13] at hm
        try simp only [sub8_8, sub8_8', sub16_8, sub16_8', sub24_8, sub24_8', sub16_16r, region16r] at hm
        simp only [sub8_8, sub16_8, sub24_8, sub24_add24, sub24_add16, sub24_add8]
        xsep hm

set_option maxHeartbeats 4000000 in
/-- The region `plain`: the walk `inst_rev_go_p` at the view `V` (the memo tables in the frame), the return. -/
theorem MB.r_plain {V : Tables2} {G : TblImg} {dm dd : Nat} {lows : Gh}
    (hgo : (ConLecheX86.F2.Prove.Walk.GoP.goPC V dm (dd - 16)).Meets (dd - 16) (Kraken.Labels.label! "inst_rev_go_p")) {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Kept.RangeCodeF3.code_inst_rev_range_c k) (x : Args (imT0 V G))
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsF V G dm dd lows x R ra t).Region ((rangeN (imT0 V G) dm dd lows).Outcome dd x R ra t) .plain := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hbp, hbx, h12, h13, h14, h15, hdf, hkept⟩, hF, ⟨⟨hk0, hcut⟩, hlook⟩, hcx, hmk, hroot⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd32, hrsp32, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hvok1, htok, hsame⟩ := id hvok
  obtain ⟨hvacc1, htacc⟩ := id hvacc
  have hr' : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 16 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hroom := hlimr hlook
  simp only [CallMem, MB.cells_vi]
  xrun hk
  xcallHe hgo with (gArgsI x t x.gen x.ws false x.c0) (frame := Fp)
  case Fp =>
    exact ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec ↦₆₄ t.regs.rbp.toBitVec) ∗
      (tblCells0 s.regs.r14.toBitVec x.vi.2 ∗ R))
  case hd => lia
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Walk.GoP.goPC, goMC, gArgsI, WalkCellsM, WalkCells, StateCells, Cells, StoreCells2, HotCellsApp2, HotCells,
      callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.F2.Prove.Walk.GoP.goPC, goMC, gArgsI, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨hok, hvok1, hargs, Nat.le_refl _, nofun, nofun, htop, by rw [hdi]; exact hrdi, by rw [hdi]; exact hdec,
      by rw [hbp]; exact hcx, by rw [hdi, hbp]; exact hcut, hlen, hwb, nofun, nofun, hsl.1, by show 48 + dm ≤ x.lim.toNat; lia, ?_, nofun,
      ConLecheX86.F2.Prove.Walk.RestOK.none _ _ _ _⟩, ⟨_, hroot.2, by rw [hbp]; exact (hroot.bound hF).1, (hroot.bound hF).2.2⟩,
      ConLecheX86.F2.Prove.Walk.ClassRoom.of_entry (cls_of_mark (by rw [hdi]; exact hmk)) (by unfold ConLecheX86.F2.Prove.Walk.classRoom; lia)
        (by unfold ConLecheX86.F2.Prove.Walk.classRoom; rw [hr']; lia)⟩
    intro hl
    rw [hr'] at hl ⊢
    have := hlimr (by lia)
    lia
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Walk.GoP.goPC, goMC, gArgsI, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14, h15]
    exact ⟨hacc, hvacc1, hwacc, hracc⟩
  case hstk =>
    show StackAt (dd - 16) (s.regs.rsp.toBitVec - 8)
    rw [hsp]; exact stk_call hstk (by lia) hdd (Nat.le_refl _)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
    exact Runs.done (Or.inl (rng_exhN (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
      (any_absorb (any_absorb (any_absorb hm')))))
  case hret =>
    intro s' _
    simp only [ConLecheX86.F2.Prove.Walk.GoP.goPC, goMC]
    refine wpS_openE fun st' => wpS_openE fun img' => wpS_openE fun vi' => wpS_openE fun gen' =>
      wpS_openE fun ws' => wpS_openE fun c' => wpS_pure fun hφ => ?_
    obtain ⟨hrun, hok', hvok', hvacc', hgr, hlen', -, hsl', -, -, hstill⟩ := hφ
    have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by rw [hsp, BitVec.sub_add_cancel]
    have hrR : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := by rw [← ht]; exact hrS
    have hrP : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hstk.rd hdd (j := 8) (by lia) (by lia)
    xrun hk
    xend
    simp only [gArgsI, callEntry, Reg64s.get64, Reg64s.set64, afterCall] at hrun hvacc' hgr
    rw [hdi, hbp] at hrun
    have hq := range_go x.size_args hk0 hcut hcx hrun
    have hx : Ext x.st st' := range_ext hok.wf hdec hargs hq
    refine rng_retN st' img' ((vi', x.vi.2) : V.Img × TblImg) t.regs.rsi.toBitVec (BitVec.ofNat 64 x.vs.length)
      gen' ws' c' hdd ?_ rfl ⟨hbx, rfl, h12, h13, h14, h15⟩ hkept
      ⟨hq, hok', ⟨hvok', htok.ext hok.wf hx, hsame⟩, ⟨by rw [← h14]; exact hvacc', htacc⟩, hgr, hlen', fun _ => hsl'⟩ ?_
    · show s.regs.rsp.toBitVec + 16#64 = _
      rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · rw [ht, grant3' _ (by lia) hdd, ← h14, ← h15, imT0_cells]
      simp only [Cells, StoreCells2, HotCellsApp2, HotCells]
      simp only [gArgsI, WalkCellsM, WalkCells, StateCells, StoreCells2, HotCellsApp2, HotCells] at hm
      xsep hm

set_option maxHeartbeats 4000000 in
theorem MB.r_mmplain_of (hpp : pend_post_stmt) {V : Tables2} {G : TblImg} {dm dd : Nat} {lows : Gh}
    (hgo : (ConLecheX86.F2.Prove.Walk.GoP.goPC V dm (dd - 16)).Meets (dd - 16) (Kraken.Labels.label! "inst_rev_go_p")) {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Kept.RangeCodeF3.code_inst_rev_range_c k) (x : Args (imT0 V G))
    (R : SepProp) (ra : Int64) (t : MachineData) (τ : Pend) :
    (cutsF V G dm dd lows x R ra t).Region ((rangeN (imT0 V G) dm dd lows).Outcome dd x R ra t) (.mmplain τ) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hbp, hbx, h12, h13, h14, h15, hdf, hkept⟩, hF, ⟨⟨hk0, hcut⟩, hlook⟩, hcx, hk12, hmk, hpend, hroot⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd32, hrsp32, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hvok1, htok, hsame⟩ := id hvok
  obtain ⟨hvacc1, htacc⟩ := id hvacc
  have hr' : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 16 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hroom := hlimr hlook
  simp only [CallMemT]
  xrun hk
  xcallHe hgo with (gArgsI x t x.gen x.ws false x.c0) (frame := Fp)
  case Fp =>
    exact ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec ↦₆₄ t.regs.rbp.toBitVec) ∗
      (tblCells0 s.regs.r14.toBitVec (τ.run x.vi.2) ∗ R))
  case hd => lia
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Walk.GoP.goPC, goMC, gArgsI, WalkCellsM, WalkCells, StateCells, Cells, StoreCells2, HotCellsApp2, HotCells,
      callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.F2.Prove.Walk.GoP.goPC, goMC, gArgsI, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨hok, hvok1, hargs, Nat.le_refl _, nofun, nofun, htop, by rw [hdi]; exact hrdi, by rw [hdi]; exact hdec,
      by rw [hbp]; exact hcx, by rw [hdi, hbp]; exact hcut, hlen, hwb, nofun, nofun, hsl.1, by show 48 + dm ≤ x.lim.toNat; lia, ?_, nofun,
      ConLecheX86.F2.Prove.Walk.RestOK.none _ _ _ _⟩, ⟨_, hroot.2, by rw [hbp]; exact (hroot.bound hF).1, (hroot.bound hF).2.2⟩,
      ConLecheX86.F2.Prove.Walk.ClassRoom.of_entry (cls_of_mark (by rw [hdi]; exact hmk)) (by unfold ConLecheX86.F2.Prove.Walk.classRoom; lia)
        (by unfold ConLecheX86.F2.Prove.Walk.classRoom; rw [hr']; lia)⟩
    intro hl
    rw [hr'] at hl ⊢
    have := hlimr (by lia)
    lia
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Walk.GoP.goPC, goMC, gArgsI, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14, h15]
    exact ⟨hacc, hvacc1, hwacc, hracc⟩
  case hstk =>
    show StackAt (dd - 16) (s.regs.rsp.toBitVec - 8)
    rw [hsp]; exact stk_call hstk (by lia) hdd (Nat.le_refl _)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
    exact Runs.done (Or.inl (rng_exhN (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
      (any_absorb (any_absorb (any_absorb hm')))))
  case hret =>
    intro s' _
    simp only [ConLecheX86.F2.Prove.Walk.GoP.goPC, goMC]
    refine wpS_openE fun st' => wpS_openE fun img' => wpS_openE fun vi' => wpS_openE fun gen' =>
      wpS_openE fun ws' => wpS_openE fun c' => wpS_pure fun hφ => ?_
    obtain ⟨hrun, hok', hvok', hvacc', hgr, hlen', -, hsl', -, -, hstill⟩ := hφ
    have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by rw [hsp, BitVec.sub_add_cancel]
    have hrR : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := by rw [← ht]; exact hrS
    have hrP : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hstk.rd hdd (j := 8) (by lia) (by lia)
    have hS : WrOK s.regs.r14.toBitVec 4096 := by
      have hacc' := hacc
      rw [← h14, ← h15] at hacc'
      exact hacc'.1
    have hrd3584 : RdOK (s.regs.r14.toBitVec + 3584#64) 8 := RdOK.of_wr (hS.sub 3584 8 (by lia))
    simp only [gArgsI, callEntry, Reg64s.get64, Reg64s.set64, afterCall] at hrun hvacc' hgr
    rw [hdi, hbp] at hrun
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
      simp only [tblCells0, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.run, Pend.img, Pend.P]
      xrun hk
      xend
      refine rng_retN st' img' ((vi', Pend.fin x.vi.2 s'.regs.rax.toBitVec (.t1 Y ws1)) : V.Img × TblImg)
        t.regs.rsi.toBitVec (BitVec.ofNat 64 x.vs.length) gen' ws' c' hdd ?_ rfl ⟨hbx, rfl, h12, h13, h14, h15⟩
        hkept ⟨hq, hok', ⟨hvok', htok', hsame'⟩, ⟨by rw [← h14]; exact hvacc', htacc'⟩, hgr, hlen', fun _ => hsl'⟩ ?_
      · show s.regs.rsp.toBitVec + 16#64 = _
        rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · rw [ht, grant3' _ (by lia) hdd, ← h14, ← h15, imT0_cells]
        simp only [Cells, StoreCells2, HotCellsApp2, HotCells, tblCells0, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.fin]
        simp only [gArgsI, WalkCellsM, WalkCells, StateCells, StoreCells2, HotCellsApp2, HotCells, hY24, hi3, e24,
          putW_W64] at hm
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
      simp only [tblCells0, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.run, Pend.img, Pend.P, MB.slot2_assoc]
      xrun hk
      xend
      refine rng_retN st' img' ((vi', Pend.fin x.vi.2 s'.regs.rax.toBitVec (.t2 Y ws2)) : V.Img × TblImg)
        t.regs.rsi.toBitVec (BitVec.ofNat 64 x.vs.length) gen' ws' c' hdd ?_ rfl ⟨hbx, rfl, h12, h13, h14, h15⟩
        hkept ⟨hq, hok', ⟨hvok', htok', hsame'⟩, ⟨by rw [← h14]; exact hvacc', htacc'⟩, hgr, hlen', fun _ => hsl'⟩ ?_
      · show s.regs.rsp.toBitVec + 16#64 = _
        rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · rw [ht, grant3' _ (by lia) hdd, ← h14, ← h15, imT0_cells]
        simp only [Cells, StoreCells2, HotCellsApp2, HotCells, tblCells0, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.fin,
          MB.slot2_assoc]
        simp only [gArgsI, WalkCellsM, WalkCells, StateCells, StoreCells2, HotCellsApp2, HotCells, hY32, hi4, e32,
          putW_W64] at hm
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
      simp only [tblCells0, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.run, Pend.img, Pend.P]
      rw [hB']
      xrun hk
      xend
      refine rng_retN st' img' ((vi', Pend.fin x.vi.2 s'.regs.rax.toBitVec (.t3 B Y ws3)) : V.Img × TblImg)
        t.regs.rsi.toBitVec (BitVec.ofNat 64 x.vs.length) gen' ws' c' hdd ?_ rfl ⟨hbx, rfl, h12, h13, h14, h15⟩
        hkept ⟨hq, hok', ⟨hvok', htok', hsame'⟩, ⟨by rw [← h14]; exact hvacc', htacc'⟩, hgr, hlen', fun _ => hsl'⟩ ?_
      · show s.regs.rsp.toBitVec + 16#64 = _
        rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · rw [ht, grant3' _ (by lia) hdd, ← h14, ← h15, imT0_cells]
        simp only [Cells, StoreCells2, HotCellsApp2, HotCells, tblCells0, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.fin]
        rw [hB']
        simp only [gArgsI, WalkCellsM, WalkCells, StateCells, StoreCells2, HotCellsApp2, HotCells, hY8, hi1, e8',
          putW_W64] at hm
        xsep hm

/-- `base` in the cut file's form. -/
theorem r_base : r_base_stmt := fun hcl hk x R ra t => MB.r_base hcl hk x R ra t

/-- `plain` in the cut file's form. -/
theorem r_plain : r_plain_stmt := fun hgo hk x R ra t => MB.r_plain hgo hk x R ra t

end ConLecheX86.F2.Prove.Kept.RangeMF3
