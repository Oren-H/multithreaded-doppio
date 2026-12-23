import ConLecheX86.Hand.Memo.RangeCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.RangeMF3
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Range
open ConLecheX86.Prove.Walk (memo_bump memo_wrap clearStamps length_clearStamps StampsLe aWords)
open ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo

variable [XHost]

/-- The walk call's arguments at the view `V`: the call's ghost values with the other tables' image `x.vi.1`, the
generation `gen`, the area `ws`, whether the live slots hold (`mi`), the cell 3840 `c`. -/
def gArgsI {V : Tables2} {G : TblImg} (x : Args (imT V G)) (t : MachineData) (gen : BitVec 32)
    (ws : List (BitVec 64)) (mi : Bool) (c : BitVec 64) : GoMArgs V :=
  ⟨⟨x.st, x.img, x.vi.1, x.As, x.vs, t.regs.rsi.toBitVec, x.vs.length, x.E, ws, x.wbase, gen, x.lim, mi⟩, c, ConLecheX86.F2.Prove.Walk.Rest.none⟩

/-- The memo walk's arguments: the whole array (`lows` in front of the call's values, `Al` their terms), the call's values live. -/
def gArgsL {V : Tables2} {G : TblImg} (lows : List (BitVec 32)) (Al : Array Expr) (x : Args (imT V G)) (t : MachineData) (gen : BitVec 32)
    (ws : List (BitVec 64)) (c : BitVec 64) : GoMArgs V :=
  ⟨⟨x.st, x.img, x.vi.1, Al, lows ++ x.vs, t.regs.rsi.toBitVec, x.vs.length, x.E, ws, x.wbase, gen, x.lim, true⟩, c, ConLecheX86.F2.Prove.Walk.Rest.none⟩

namespace MB

/-- The cells of the call's image at the view `imT V G`. -/
theorem cells_vi {V : Tables2} {G : TblImg} (S : BitVec 64) (x : Args (imT V G)) :
    (imT V G).cells S x.vi = (V.cells S x.vi.1 ∗ tblCells S x.vi.2) := rfl

/-- A word of a slot inside a writable table. -/
theorem slot_wr {b Y : BitVec 64} {n : Nat} (h : WrOK b n) (c : Nat) (hc : Y.toNat + c + 8 ≤ n) :
    WrOK (b + Y + BitVec.ofNat 64 c) 8 := by
  have e : b + Y + BitVec.ofNat 64 c = b + BitVec.ofNat 64 (Y.toNat + c) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [e]; exact h.sub _ _ (by omega)

omit [XHost] in
theorem toNat_add_c {Y : BitVec 64} {c : Nat} (h : Y.toNat + c < 2 ^ 64) :
    (Y + BitVec.ofNat 64 c).toNat = Y.toNat + c := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

omit [XHost] in
/-- The first table does not wrap. -/
theorem geom_end1 {m : TblImg} (hg : TblGeom m) : m.base.toNat + 8 * m.ws.length ≤ 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, -, -, h, -, -⟩ := hg
  omega

omit [XHost] in
/-- The second table does not wrap. -/
theorem geom_end2 {m : TblImg} (hg : TblGeom m) : m.base2.toNat + 8 * m.ws2.length ≤ 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, hb2, hl2, h, -, -⟩ := hg
  omega

omit [XHost] in
theorem slot2_assoc (b Y : BitVec 64) : b + Y + 8#64 = b + (Y + 8#64) := by
  rw [BitVec.add_assoc]

end MB

set_option maxHeartbeats 4000000 in
theorem MB.r_base {V : Tables2} {G : TblImg} {dm dd : Nat} {lows : List (BitVec 32)} {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Kept.RangeCodeF3.code_inst_rev_range_m k) (x : Args (imT V G))
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsF V G dm dd lows x R ra t).Region ((rangeT (imT V G) dm dd lows).Outcome dd x R ra t) .base := by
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
  have hrdi' : s.regs.rdi.toBitVec.toNat < x.img.us.length := by omega
  have hdxv : s.regs.rdx.toBitVec = BitVec.ofNat 64 x.vs.length := by rw [hdx]; exact rdx_eq hrdx
  have hpw : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    rw [hsp]; exact hstk.wr hdd (j := 8) (by omega) (by omega)
  have hpw2 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := by
    rw [hsp]; exact hstk.wr hdd (j := 16) (by omega) (by omega)
  have hpw2' : WrOK (s.regs.rsp.toBitVec - 8#64 - 8#64) 8 := by rw [sub8_8]; exact hpw2
  simp only [MemF]
  rw [grant3 _ (by omega) hdd]
  simp only [Cells, StoreCells2, HotCellsApp2, HotCells]
  have hdxS : s.regs.rdx.toBitVec.toNat = x.vs.length := by rw [hdx]; exact hrdx
  have hdi32 : s.regs.rdi.toBitVec.toNat < 2 ^ 32 := by rw [hdi]; exact hrdi
  have hLof : (s.regs.rdx.toBitVec == 0#64) = false → Live x t := by
    intro h0
    have h' : s.regs.rdx.toBitVec ≠ 0#64 := by simpa using h0
    have h'' : s.regs.rdx.toBitVec.toNat ≠ 0 := fun h => h' (BitVec.eq_of_toNat_eq (by simpa using h))
    exact ⟨by omega, hcut⟩
  have hrR : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hrS
  xrun hk
  ·
    have hL := hLof (by assumption)
    xcut .plain
    · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hcx, hbx, h12, h13, h14, h15, hdf, hkept⟩,
        hF, hL, hcx', by have h := markOf_lt (us := x.img.us) (h := s.regs.rdi.toBitVec.toNat) (by assumption); rwa [hdi] at h⟩
    · simp only [CallMem, MB.cells_vi, Cells, StoreCells2, HotCellsApp2, HotCells]
      rw [hsi, hdxv, hbp] at hm
      rw [BitVec.sub_add_cancel, sub8_8]
      xsep hm
  ·
    have hL := hLof (by assumption)
    have h3 := ult_eq (by assumption : s.regs.rdx.toBitVec.ult 65536#64 = true)
    have hk16 : x.vs.length < 2 ^ 16 := by
      rw [hdx] at h3; simp only [decide_eq_true_eq, BitVec.toNat_ofNat] at h3; omega
    xcut .key
    · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hcx, hbx, h12, h13, h14, h15, hdf, hkept⟩,
        hF, hL, hcx', by rw [kF_of_lt hk16]; exact hdxv, by have h := markOf_ge (us := x.img.us) (h := s.regs.rdi.toBitVec.toNat) (by assumption); rwa [hdi] at h⟩
    · simp only [CallMem, MB.cells_vi, Cells, StoreCells2, HotCellsApp2, HotCells]
      rw [hsi, hdxv, hbp] at hm
      rw [BitVec.sub_add_cancel, sub8_8]
      xsep hm
  ·
    have hL := hLof (by assumption)
    have h3 := ult_eq (by assumption : s.regs.rdx.toBitVec.ult 65536#64 = false)
    have hk16 : ¬ x.vs.length < 2 ^ 16 := by
      rw [hdx] at h3; simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat] at h3; omega
    xcut .key
    · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hcx, hbx, h12, h13, h14, h15, hdf, hkept⟩,
        hF, hL, hcx', by rw [show kF x.vs.length = 0 from ite_eq_right hk16], by have h := markOf_ge (us := x.img.us) (h := s.regs.rdi.toBitVec.toNat) (by assumption); rwa [hdi] at h⟩
    · simp only [CallMem, MB.cells_vi, Cells, StoreCells2, HotCellsApp2, HotCells]
      rw [hsi, hdxv, hbp] at hm
      rw [BitVec.sub_add_cancel, sub8_8]
      xsep hm
  ·
    have h0 : s.regs.rdx.toBitVec = 0#64 := by assumption
    have hk0 : x.vs.length = 0 := by rw [← hdxS, h0]; rfl
    have hrax : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = t.regs.rdi.toBitVec.toNat := by
      rw [zext_rdi hdi32, hdi]
    xend
    refine rng_retT x.st x.img x.vi x.top0 x.k0 x.gen x.ws x.c0 hdd ?_ hdf ?_ Kept.intro
      ⟨?_, hok, hvok, hvacc, Grow2.refl _, hlen, TabOut.same _ _ _ _⟩ ?_
    · rw [hsp]
    · exact ⟨hbx, hbp, h12, h13, h14, h15⟩
    · rw [range_zero hk0]; exact congrArg (fun v => some (v, x.st)) hrax.symm
    · rw [← hsp, ← h14, ← h15, MB.cells_vi, grant3 _ (by omega) hdd, sub8_8]
      simp only [Cells, StoreCells2, HotCellsApp2, HotCells]
      xsep hm

set_option maxHeartbeats 4000000 in
/-- The region `plain`: the walk `inst_rev_go_p` at the view `V` (the memo tables in the frame), the return. -/
theorem MB.r_plain {V : Tables2} {G : TblImg} {dm dd : Nat} {lows : List (BitVec 32)}
    (hgo : (goMC V dm false (dd - 16)).Meets (dd - 16) (Kraken.Labels.label! "inst_rev_go_p")) {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Kept.RangeCodeF3.code_inst_rev_range_m k) (x : Args (imT V G))
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsF V G dm dd lows x R ra t).Region ((rangeT (imT V G) dm dd lows).Outcome dd x R ra t) .plain := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hbp, hbx, h12, h13, h14, h15, hdf, hkept⟩, hF, ⟨hk0, hcut⟩, hcx, hmk⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd32, hrsp32, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hvok1, htok, hsame⟩ := id hvok
  obtain ⟨hvacc1, htacc⟩ := id hvacc
  have hr' : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 16 := by rw [hsp]; bv_omega
  simp only [CallMem, MB.cells_vi]
  xrun hk
  xcallHe hgo with (gArgsI x t x.gen x.ws false x.c0) (frame := Fp)
  case Fp =>
    exact ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec ↦₆₄ t.regs.rbp.toBitVec) ∗
      (tblCells s.regs.r14.toBitVec x.vi.2 ∗ R))
  case hd => omega
  case hmem =>
    simp only [goMC, gArgsI, WalkCellsM, WalkCells, StateCells, Cells, StoreCells2, HotCellsApp2, HotCells,
      callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => rw [hsp]; bv_omega
  case hdf => exact hdf
  case hargs =>
    simp only [goMC, gArgsI, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hok, hvok1, hargs, Nat.le_refl _, nofun, nofun, htop, by rw [hdi]; exact hrdi, by rw [hdi]; exact hdec,
      by rw [hbp]; exact hcx, by rw [hdi, hbp]; exact hcut, hlen, hwb, nofun, nofun, hsl.small hmk, hlim48, ?_, nofun,
      ConLecheX86.F2.Prove.Walk.RestOK.none _ _ _ _⟩
    intro hl
    rw [hr'] at hl ⊢
    have := hlimr (by omega)
    omega
  case hacc =>
    simp only [goMC, gArgsI, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14, h15]
    exact ⟨hacc, hvacc1, hwacc, hracc⟩
  case hstk =>
    show StackAt (dd - 16) (s.regs.rsp.toBitVec - 8)
    rw [hsp]; exact stk_call hstk (by omega) hdd (Nat.le_refl _)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
    exact Runs.done (Or.inl (rng_exhT (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
      (any_absorb (any_absorb (any_absorb hm')))))
  case hret =>
    intro s' _
    simp only [goMC]
    refine wpS_openE fun st' => wpS_openE fun img' => wpS_openE fun vi' => wpS_openE fun gen' =>
      wpS_openE fun ws' => wpS_openE fun c' => wpS_pure fun hφ => ?_
    obtain ⟨hrun, hok', hvok', hvacc', hgr, hlen', -, hsl', -, -, hstill⟩ := hφ
    have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by rw [hsp, BitVec.sub_add_cancel]
    have hrR : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := by rw [← ht]; exact hrS
    have hrP : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hstk.rd hdd (j := 8) (by omega) (by omega)
    xrun hk
    xend
    simp only [gArgsI, callEntry, Reg64s.get64, Reg64s.set64, afterCall] at hrun hvacc' hgr
    rw [hdi, hbp] at hrun
    have hq := range_go x.size_args hk0 hcut hcx hrun
    have hx : Ext x.st st' := range_ext hok.wf hdec hargs hq
    refine rng_retT st' img' ((vi', x.vi.2) : V.Img × TblImg) t.regs.rsi.toBitVec (BitVec.ofNat 64 x.vs.length)
      gen' ws' c' hdd ?_ rfl ⟨hbx, rfl, h12, h13, h14, h15⟩ hkept
      ⟨hq, hok', ⟨hvok', htok.ext hok.wf hx, hsame⟩, ⟨by rw [← h14]; exact hvacc', htacc⟩, hgr, hlen', ⟨fun _ => hsl', fun hsh => .inl (hstill trivial hsh)⟩⟩ ?_
    · show s.regs.rsp.toBitVec + 16#64 = _
      rw [ht]; bv_omega
    · rw [ht, grant3' _ (by omega) hdd, ← h14, ← h15, imT_cells]
      simp only [Cells, StoreCells2, HotCellsApp2, HotCells]
      simp only [gArgsI, WalkCellsM, WalkCells, StateCells, StoreCells2, HotCellsApp2, HotCells] at hm
      xsep hm

set_option maxHeartbeats 4000000 in
/-- The region `run`: the walk `inst_rev_go_m` at the view `V` (the memo tables in the frame), the return. -/
theorem MB.r_run {V : Tables2} {G : TblImg} {dm dd : Nat} {lows : List (BitVec 32)}
    (hgo : (goMC V dm true (dd - 32)).Meets (dd - 32) (Kraken.Labels.label! "inst_rev_go_m")) {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Kept.RangeCodeF3.code_inst_rev_range_m k) (x : Args (imT V G))
    (R : SepProp) (ra : Int64) (t : MachineData) (g : BitVec 32) (ws : List (BitVec 64)) :
    (cutsF V G dm dd lows x (lowCells t.regs.rsi.toBitVec lows x.vs ∗ R) ra t).Region
      ((rangeTC (imT V G) dm dd lows).Outcome dd x R ra t) (.run g ws) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hbp, hbx, h12, h13, h14, h15, hdf, hkept⟩, hF, ⟨hk0, hcut⟩, hcx, hwl, hmi, hsg⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd32, hrsp32, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  have hW := hsl.whole hargs htop hracc
  obtain ⟨Al, hAl⟩ := hW.dec
  obtain ⟨hgn, hmk⟩ := hsg
  obtain ⟨hmi, hsg⟩ := hmi
  obtain ⟨hvok1, htok, hsame⟩ := id hvok
  obtain ⟨hvacc1, htacc⟩ := id hvacc
  have hS : WrOK s.regs.r14.toBitVec 4096 := by
    have hacc' := hacc
    rw [← h14, ← h15] at hacc'
    exact hacc'.1
  have hrd532 : RdOK (s.regs.r14.toBitVec + 532#64) 4 := RdOK.of_wr (hS.sub 532 4 (by omega))
  have hr' : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 32 := by rw [hsp]; bv_omega
  simp only [CallMemR, Cells]
  xrun hk
  xcallHe hgo with (gArgsL lows Al x t g ws (kd48 x.vs.length t.regs.rcx.toBitVec.toNat)) (frame := Fp)
  case Fp =>
    exact ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
      (((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        (memRegion s.regs.rsp.toBitVec 8 ∗ (tblCells s.regs.r14.toBitVec x.vi.2 ∗ R))))
  case hd => omega
  case hmem =>
    simp only [goMC, gArgsL, WalkCellsM, WalkCells, StateCells, Cells, StoreCells2, HotCellsApp2, HotCells,
      callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [lowCells_join]
    xent
  case hal => rw [hsp]; bv_omega
  case hdf => exact hdf
  case hargs =>
    simp only [goMC, gArgsL, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hok, hvok1, hAl, by simp only [List.length_append]; omega, fun _ => hW.key hk0, fun _ => by rw [hbp], hW.le,
      by rw [hdi]; exact hrdi, by rw [hdi]; exact hdec, by rw [hbp]; exact hcx, by rw [hdi, hbp]; exact hcut, hwl,
      hwb, by first | trivial | exact fun _ => rfl, fun _ => hmi, hsg, hlim48, ?_, ?_,
      ConLecheX86.F2.Prove.Walk.RestOK.none _ _ _ _⟩
    · intro hl
      rw [hr'] at hl ⊢
      have := hlimr (by omega)
      omega
    · first
        | exact fun _ => rfl
        | trivial
        | (intro _; simp)
  case hacc =>
    simp only [goMC, gArgsL, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14, h15]
    exact ⟨hacc, hvacc1, hwacc, hW.rd⟩
  case hstk =>
    show StackAt (dd - 32) (s.regs.rsp.toBitVec - 8)
    rw [hsp]; exact stk_call32 hstk (by omega) hdd (Nat.le_refl _)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
    exact Runs.done (Or.inl (rng_exhC (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
      (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm')))))))
  case hret =>
    intro s' _
    simp only [goMC]
    refine wpS_openE fun st' => wpS_openE fun img' => wpS_openE fun vi' => wpS_openE fun gen' =>
      wpS_openE fun ws' => wpS_openE fun c' => wpS_pure fun hφ => ?_
    obtain ⟨hrun, hok', hvok', hvacc', hgr, hlen', hmi', hsl', -, hgk, -⟩ := hφ
    have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; bv_omega
    have hrR : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := by rw [← ht]; exact hrS
    have e8 : s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec - 16#64 := by rw [hsp]; bv_omega
    have e16 : s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec - 8#64 := by rw [hsp]; bv_omega
    have hrQ : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := by
      rw [e8]; exact hstk.rd hdd (j := 16) (by omega) (by omega)
    have hrP : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := by
      rw [e16]; exact hstk.rd hdd (j := 8) (by omega) (by omega)
    have hrP' : RdOK (s.regs.rsp.toBitVec + 8#64 + 8#64) 8 := by
      rw [show s.regs.rsp.toBitVec + 8#64 + 8#64 = s.regs.rsp.toBitVec + 16#64 by bv_omega]; exact hrP
    have hrR' : RdOK (s.regs.rsp.toBitVec + 8#64 + 8#64 + 8#64) 8 := by
      rw [show s.regs.rsp.toBitVec + 8#64 + 8#64 + 8#64 = s.regs.rsp.toBitVec + 24#64 by bv_omega]; exact hrR
    xrun hk
    xend
    simp only [gArgsL, callEntry, Reg64s.get64, Reg64s.set64, afterCall] at hrun hvacc' hgr
    rw [hdi, hbp] at hrun
    have hrun := (revGo_whole lows x _ _ _).symm.trans hrun
    have hout : TabOut lows x t.regs.rdi.toBitVec.toNat st' gen' ws' :=
      ⟨fun _ => hsl', fun _ => .inr ⟨hmk, (hgk trivial).trans hgn, by first | exact hmi' rfl | exact hmi' trivial | exact hmi', hsl'⟩⟩
    have hq := range_go x.size_args hk0 hcut hcx hrun
    have hx : Ext x.st st' := range_ext hok.wf hdec hargs hq
    refine rangeTC_outcome (rng_retT st' img' ((vi', x.vi.2) : V.Img × TblImg) t.regs.rsi.toBitVec (BitVec.ofNat 64 x.vs.length)
      gen' ws' c' hdd ?_ rfl ⟨hbx, rfl, h12, rfl, h14, h15⟩ hkept
      ⟨hq, hok', ⟨hvok', htok.ext hok.wf hx, hsame⟩, ⟨by rw [← h14]; exact hvacc', htacc⟩, hgr, hlen', hout⟩ ?_)
    · show s.regs.rsp.toBitVec + 32#64 = _
      rw [ht]; bv_omega
    · rw [ht, grant5' _ (by omega) hdd, ← h14, ← h15, imT_cells]
      simp only [Cells, StoreCells2, HotCellsApp2, HotCells]
      simp only [gArgsL, WalkCellsM, WalkCells, StateCells, StoreCells2, HotCellsApp2, HotCells] at hm
      rw [lowCells_join] at hm
      xsep hm

set_option maxHeartbeats 4000000 in
theorem MB.r_mmrun_of (hpp : pend_post_stmt) {V : Tables2} {G : TblImg} {dm dd : Nat} {lows : List (BitVec 32)}
    (hgo : (goMC V dm true (dd - 32)).Meets (dd - 32) (Kraken.Labels.label! "inst_rev_go_m")) {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Kept.RangeCodeF3.code_inst_rev_range_m k) (x : Args (imT V G))
    (R : SepProp) (ra : Int64) (t : MachineData) (τ : Pend) (g : BitVec 32) (ws : List (BitVec 64)) :
    (cutsF V G dm dd lows x (lowCells t.regs.rsi.toBitVec lows x.vs ∗ R) ra t).Region
      ((rangeTC (imT V G) dm dd lows).Outcome dd x R ra t) (.mmrun τ g ws) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hbp, hbx, h12, h13, h14, h15, hdf, hkept⟩, hF, ⟨hk0, hcut⟩, hcx, hk12, hwl, hmi, hsg, hpend⟩ :=
    hpre
  obtain ⟨hdft, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd32, hrsp32, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  have hW := hsl.whole hargs htop hracc
  obtain ⟨Al, hAl⟩ := hW.dec
  obtain ⟨hgn, hmk⟩ := hsg
  obtain ⟨hmi, hsg⟩ := hmi
  obtain ⟨hvok1, htok, hsame⟩ := id hvok
  obtain ⟨hvacc1, htacc⟩ := id hvacc
  have hS : WrOK s.regs.r14.toBitVec 4096 := by
    have hacc' := hacc
    rw [← h14, ← h15] at hacc'
    exact hacc'.1
  have hrd532 : RdOK (s.regs.r14.toBitVec + 532#64) 4 := RdOK.of_wr (hS.sub 532 4 (by omega))
  have hr' : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 32 := by rw [hsp]; bv_omega
  simp only [CallMemR, Cells]
  xrun hk
  xcallHe hgo with (gArgsL lows Al x t g ws (kd48 x.vs.length t.regs.rcx.toBitVec.toNat)) (frame := Fp)
  case Fp =>
    exact ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
      (((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        (memRegion s.regs.rsp.toBitVec 8 ∗ (tblCells s.regs.r14.toBitVec (τ.run x.vi.2) ∗ R))))
  case hd => omega
  case hmem =>
    simp only [goMC, gArgsL, WalkCellsM, WalkCells, StateCells, Cells, StoreCells2, HotCellsApp2, HotCells,
      callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [lowCells_join]
    xent
  case hal => rw [hsp]; bv_omega
  case hdf => exact hdf
  case hargs =>
    simp only [goMC, gArgsL, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hok, hvok1, hAl, by simp only [List.length_append]; omega, fun _ => hW.key hk0, fun _ => by rw [hbp], hW.le,
      by rw [hdi]; exact hrdi, by rw [hdi]; exact hdec, by rw [hbp]; exact hcx, by rw [hdi, hbp]; exact hcut, hwl,
      hwb, by first | trivial | exact fun _ => rfl, fun _ => hmi, hsg, hlim48, ?_, ?_,
      ConLecheX86.F2.Prove.Walk.RestOK.none _ _ _ _⟩
    · intro hl
      rw [hr'] at hl ⊢
      have := hlimr (by omega)
      omega
    · first
        | exact fun _ => rfl
        | trivial
        | (intro _; simp)
  case hacc =>
    simp only [goMC, gArgsL, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14, h15]
    exact ⟨hacc, hvacc1, hwacc, hW.rd⟩
  case hstk =>
    show StackAt (dd - 32) (s.regs.rsp.toBitVec - 8)
    rw [hsp]; exact stk_call32 hstk (by omega) hdd (Nat.le_refl _)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
    exact Runs.done (Or.inl (rng_exhC (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
      (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm')))))))
  case hret =>
    intro s' _
    simp only [goMC]
    refine wpS_openE fun st' => wpS_openE fun img' => wpS_openE fun vi' => wpS_openE fun gen' =>
      wpS_openE fun ws' => wpS_openE fun c' => wpS_pure fun hφ => ?_
    obtain ⟨hrun, hok', hvok', hvacc', hgr, hlen', hmi', hsl', -, hgk, -⟩ := hφ
    have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; bv_omega
    have hrR : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := by rw [← ht]; exact hrS
    have e8 : s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec - 16#64 := by rw [hsp]; bv_omega
    have e16 : s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec - 8#64 := by rw [hsp]; bv_omega
    have hrQ : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := by
      rw [e8]; exact hstk.rd hdd (j := 16) (by omega) (by omega)
    have hrP : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := by
      rw [e16]; exact hstk.rd hdd (j := 8) (by omega) (by omega)
    have hrP' : RdOK (s.regs.rsp.toBitVec + 8#64 + 8#64) 8 := by
      rw [show s.regs.rsp.toBitVec + 8#64 + 8#64 = s.regs.rsp.toBitVec + 16#64 by bv_omega]; exact hrP
    have hrR' : RdOK (s.regs.rsp.toBitVec + 8#64 + 8#64 + 8#64) 8 := by
      rw [show s.regs.rsp.toBitVec + 8#64 + 8#64 + 8#64 = s.regs.rsp.toBitVec + 24#64 by bv_omega]; exact hrR
    have hrd3584 : RdOK (s.regs.r14.toBitVec + 3584#64) 8 := RdOK.of_wr (hS.sub 3584 8 (by omega))
    simp only [gArgsL, callEntry, Reg64s.get64, Reg64s.set64, afterCall] at hrun hvacc' hgr
    rw [hdi, hbp] at hrun
    have hrun := (revGo_whole lows x _ _ _).symm.trans hrun
    have hout : TabOut lows x t.regs.rdi.toBitVec.toNat st' gen' ws' :=
      ⟨fun _ => hsl', fun _ => .inr ⟨hmk, (hgk trivial).trans hgn, by first | exact hmi' rfl | exact hmi' trivial | exact hmi', hsl'⟩⟩
    have hq := range_go x.size_args hk0 hcut hcx hrun
    have hpp' := hpp x t τ hvok hok.wf hargs hdec hrdi hcx htacc hpend _ st' hq
    cases τ with
    | t1 Y ws1 =>
      obtain ⟨⟨hY32, hYlen⟩, hl1, -, -⟩ := id hpend
      have hgend := MB.geom_end1 htok.geom
      have hY24 : (Y + 24#64).toNat = Y.toNat + 24 := MB.toNat_add_c (by omega)
      have hi3 : (Y.toNat + 24) / 8 = Y.toNat / 8 + 3 := by omega
      have e24 : (Y.toNat + 24) % 8 = 0 := by omega
      have hw24 : WrOK (x.vi.2.base + Y + 24#64) 8 := MB.slot_wr htacc.1 24 (by omega)
      obtain ⟨htok', hsame', htacc'⟩ := hpp'
      simp only [tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.run, Pend.img, Pend.P]
      xrun hk
      xend
      refine rangeTC_outcome (rng_retT st' img' ((vi', Pend.fin x.vi.2 s'.regs.rax.toBitVec (.t1 Y ws1)) : V.Img × TblImg)
        t.regs.rsi.toBitVec (BitVec.ofNat 64 x.vs.length) gen' ws' c' hdd ?_ rfl ⟨hbx, rfl, h12, rfl, h14, h15⟩
        hkept ⟨hq, hok', ⟨hvok', htok', hsame'⟩, ⟨by rw [← h14]; exact hvacc', htacc'⟩, hgr, hlen', hout⟩ ?_)
      · show s.regs.rsp.toBitVec + 32#64 = _
        rw [ht]; bv_omega
      · rw [ht, grant5' _ (by omega) hdd, ← h14, ← h15, imT_cells]
        simp only [Cells, StoreCells2, HotCellsApp2, HotCells, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.fin]
        simp only [gArgsL, WalkCellsM, WalkCells, StateCells, StoreCells2, HotCellsApp2, HotCells, hY24, hi3, e24,
          putW_W64] at hm
        rw [lowCells_join] at hm
        xsep hm
    | t2 Y ws2 =>
      obtain ⟨⟨hY64, hYlen⟩, ⟨hl2, -⟩, -⟩ := id hpend
      have hgend := MB.geom_end2 htok.geom
      have hY32 : (Y + 8#64 + 24#64).toNat = Y.toNat + 32 := by
        rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      have hY8 : (Y + 8#64).toNat = Y.toNat + 8 := MB.toNat_add_c (c := 8) (by omega)
      have hi4 : ((Y + 8#64).toNat + 24) / 8 = Y.toNat / 8 + 4 := by omega
      have e32 : ((Y + 8#64).toNat + 24) % 8 = 0 := by omega
      have hw32 : WrOK (x.vi.2.base2 + (Y + 8#64) + 24#64) 8 := by
        have := MB.slot_wr (Y := Y) htacc.2.1 32 (by omega)
        have e : x.vi.2.base2 + (Y + 8#64) + 24#64 = x.vi.2.base2 + Y + BitVec.ofNat 64 32 := by bv_omega
        rw [e]; exact this
      obtain ⟨htok', hsame', htacc'⟩ := hpp'
      simp only [tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.run, Pend.img, Pend.P, MB.slot2_assoc]
      xrun hk
      xend
      refine rangeTC_outcome (rng_retT st' img' ((vi', Pend.fin x.vi.2 s'.regs.rax.toBitVec (.t2 Y ws2)) : V.Img × TblImg)
        t.regs.rsi.toBitVec (BitVec.ofNat 64 x.vs.length) gen' ws' c' hdd ?_ rfl ⟨hbx, rfl, h12, rfl, h14, h15⟩
        hkept ⟨hq, hok', ⟨hvok', htok', hsame'⟩, ⟨by rw [← h14]; exact hvacc', htacc'⟩, hgr, hlen', hout⟩ ?_)
      · show s.regs.rsp.toBitVec + 32#64 = _
        rw [ht]; bv_omega
      · rw [ht, grant5' _ (by omega) hdd, ← h14, ← h15, imT_cells]
        simp only [Cells, StoreCells2, HotCellsApp2, HotCells, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.fin,
          MB.slot2_assoc]
        simp only [gArgsL, WalkCellsM, WalkCells, StateCells, StoreCells2, HotCellsApp2, HotCells, hY32, hi4, e32,
          putW_W64] at hm
        rw [lowCells_join] at hm
        xsep hm
    | t3 B Y ws3 =>
      obtain ⟨hB, ⟨hY144, hYl⟩, ⟨hl2, -⟩, -⟩ := id hpend
      have hlen3 := htok.long.len
      have hB' : s.regs.r14.toBitVec + 2490368#64 = B := by rw [h14]; exact hB.symm
      have hY8 : (Y + 8#64).toNat = Y.toNat + 8 := MB.toNat_add_c (c := 8) (by omega)
      have hi1 : (Y.toNat + 8) / 8 = Y.toNat / 8 + 1 := by omega
      have e8' : (Y.toNat + 8) % 8 = 0 := by omega
      have hw8 : WrOK (B + Y + 8#64) 8 := by
        have := MB.slot_wr (Y := Y) htacc.2.2.1.1 8 (by omega)
        rw [hB]; exact this
      obtain ⟨htok', hsame', htacc'⟩ := hpp'
      simp only [tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.run, Pend.img, Pend.P]
      rw [hB']
      xrun hk
      xend
      refine rangeTC_outcome (rng_retT st' img' ((vi', Pend.fin x.vi.2 s'.regs.rax.toBitVec (.t3 B Y ws3)) : V.Img × TblImg)
        t.regs.rsi.toBitVec (BitVec.ofNat 64 x.vs.length) gen' ws' c' hdd ?_ rfl ⟨hbx, rfl, h12, rfl, h14, h15⟩
        hkept ⟨hq, hok', ⟨hvok', htok', hsame'⟩, ⟨by rw [← h14]; exact hvacc', htacc'⟩, hgr, hlen', hout⟩ ?_)
      · show s.regs.rsp.toBitVec + 32#64 = _
        rw [ht]; bv_omega
      · rw [ht, grant5' _ (by omega) hdd, ← h14, ← h15, imT_cells]
        simp only [Cells, StoreCells2, HotCellsApp2, HotCells, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.fin]
        rw [hB']
        simp only [gArgsL, WalkCellsM, WalkCells, StateCells, StoreCells2, HotCellsApp2, HotCells, hY8, hi1, e8',
          putW_W64] at hm
        rw [lowCells_join] at hm
        xsep hm

set_option maxHeartbeats 4000000 in
theorem MB.r_mmplain_of (hpp : pend_post_stmt) {V : Tables2} {G : TblImg} {dm dd : Nat} {lows : List (BitVec 32)}
    (hgo : (goMC V dm false (dd - 16)).Meets (dd - 16) (Kraken.Labels.label! "inst_rev_go_p")) {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Kept.RangeCodeF3.code_inst_rev_range_m k) (x : Args (imT V G))
    (R : SepProp) (ra : Int64) (t : MachineData) (τ : Pend) :
    (cutsF V G dm dd lows x R ra t).Region ((rangeT (imT V G) dm dd lows).Outcome dd x R ra t) (.mmplain τ) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hbp, hbx, h12, h13, h14, h15, hdf, hkept⟩, hF, ⟨hk0, hcut⟩, hcx, hk12, hmk, hpend⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd32, hrsp32, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hvok1, htok, hsame⟩ := id hvok
  obtain ⟨hvacc1, htacc⟩ := id hvacc
  have hr' : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 16 := by rw [hsp]; bv_omega
  simp only [CallMemT]
  xrun hk
  xcallHe hgo with (gArgsI x t x.gen x.ws false x.c0) (frame := Fp)
  case Fp =>
    exact ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec ↦₆₄ t.regs.rbp.toBitVec) ∗
      (tblCells s.regs.r14.toBitVec (τ.run x.vi.2) ∗ R))
  case hd => omega
  case hmem =>
    simp only [goMC, gArgsI, WalkCellsM, WalkCells, StateCells, Cells, StoreCells2, HotCellsApp2, HotCells,
      callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => rw [hsp]; bv_omega
  case hdf => exact hdf
  case hargs =>
    simp only [goMC, gArgsI, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hok, hvok1, hargs, Nat.le_refl _, nofun, nofun, htop, by rw [hdi]; exact hrdi, by rw [hdi]; exact hdec,
      by rw [hbp]; exact hcx, by rw [hdi, hbp]; exact hcut, hlen, hwb, nofun, nofun, hsl.small hmk, hlim48, ?_, nofun,
      ConLecheX86.F2.Prove.Walk.RestOK.none _ _ _ _⟩
    intro hl
    rw [hr'] at hl ⊢
    have := hlimr (by omega)
    omega
  case hacc =>
    simp only [goMC, gArgsI, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14, h15]
    exact ⟨hacc, hvacc1, hwacc, hracc⟩
  case hstk =>
    show StackAt (dd - 16) (s.regs.rsp.toBitVec - 8)
    rw [hsp]; exact stk_call hstk (by omega) hdd (Nat.le_refl _)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
    exact Runs.done (Or.inl (rng_exhT (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
      (any_absorb (any_absorb (any_absorb hm')))))
  case hret =>
    intro s' _
    simp only [goMC]
    refine wpS_openE fun st' => wpS_openE fun img' => wpS_openE fun vi' => wpS_openE fun gen' =>
      wpS_openE fun ws' => wpS_openE fun c' => wpS_pure fun hφ => ?_
    obtain ⟨hrun, hok', hvok', hvacc', hgr, hlen', -, hsl', -, -, hstill⟩ := hφ
    have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by rw [hsp, BitVec.sub_add_cancel]
    have hrR : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := by rw [← ht]; exact hrS
    have hrP : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hstk.rd hdd (j := 8) (by omega) (by omega)
    have hS : WrOK s.regs.r14.toBitVec 4096 := by
      have hacc' := hacc
      rw [← h14, ← h15] at hacc'
      exact hacc'.1
    have hrd3584 : RdOK (s.regs.r14.toBitVec + 3584#64) 8 := RdOK.of_wr (hS.sub 3584 8 (by omega))
    simp only [gArgsI, callEntry, Reg64s.get64, Reg64s.set64, afterCall] at hrun hvacc' hgr
    rw [hdi, hbp] at hrun
    have hq := range_go x.size_args hk0 hcut hcx hrun
    have hpp' := hpp x t τ hvok hok.wf hargs hdec hrdi hcx htacc hpend _ st' hq
    cases τ with
    | t1 Y ws1 =>
      obtain ⟨⟨hY32, hYlen⟩, hl1, -, -⟩ := id hpend
      have hgend := MB.geom_end1 htok.geom
      have hY24 : (Y + 24#64).toNat = Y.toNat + 24 := MB.toNat_add_c (by omega)
      have hi3 : (Y.toNat + 24) / 8 = Y.toNat / 8 + 3 := by omega
      have e24 : (Y.toNat + 24) % 8 = 0 := by omega
      have hw24 : WrOK (x.vi.2.base + Y + 24#64) 8 := MB.slot_wr htacc.1 24 (by omega)
      obtain ⟨htok', hsame', htacc'⟩ := hpp'
      simp only [tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.run, Pend.img, Pend.P]
      xrun hk
      xend
      refine rng_retT st' img' ((vi', Pend.fin x.vi.2 s'.regs.rax.toBitVec (.t1 Y ws1)) : V.Img × TblImg)
        t.regs.rsi.toBitVec (BitVec.ofNat 64 x.vs.length) gen' ws' c' hdd ?_ rfl ⟨hbx, rfl, h12, h13, h14, h15⟩
        hkept ⟨hq, hok', ⟨hvok', htok', hsame'⟩, ⟨by rw [← h14]; exact hvacc', htacc'⟩, hgr, hlen', ⟨fun _ => hsl', fun hsh => .inl (hstill trivial hsh)⟩⟩ ?_
      · show s.regs.rsp.toBitVec + 16#64 = _
        rw [ht]; bv_omega
      · rw [ht, grant3' _ (by omega) hdd, ← h14, ← h15, imT_cells]
        simp only [Cells, StoreCells2, HotCellsApp2, HotCells, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.fin]
        simp only [gArgsI, WalkCellsM, WalkCells, StateCells, StoreCells2, HotCellsApp2, HotCells, hY24, hi3, e24,
          putW_W64] at hm
        xsep hm
    | t2 Y ws2 =>
      obtain ⟨⟨hY64, hYlen⟩, ⟨hl2, -⟩, -⟩ := id hpend
      have hgend := MB.geom_end2 htok.geom
      have hY32 : (Y + 8#64 + 24#64).toNat = Y.toNat + 32 := by
        rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      have hY8 : (Y + 8#64).toNat = Y.toNat + 8 := MB.toNat_add_c (c := 8) (by omega)
      have hi4 : ((Y + 8#64).toNat + 24) / 8 = Y.toNat / 8 + 4 := by omega
      have e32 : ((Y + 8#64).toNat + 24) % 8 = 0 := by omega
      have hw32 : WrOK (x.vi.2.base2 + (Y + 8#64) + 24#64) 8 := by
        have := MB.slot_wr (Y := Y) htacc.2.1 32 (by omega)
        have e : x.vi.2.base2 + (Y + 8#64) + 24#64 = x.vi.2.base2 + Y + BitVec.ofNat 64 32 := by bv_omega
        rw [e]; exact this
      obtain ⟨htok', hsame', htacc'⟩ := hpp'
      simp only [tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.run, Pend.img, Pend.P, MB.slot2_assoc]
      xrun hk
      xend
      refine rng_retT st' img' ((vi', Pend.fin x.vi.2 s'.regs.rax.toBitVec (.t2 Y ws2)) : V.Img × TblImg)
        t.regs.rsi.toBitVec (BitVec.ofNat 64 x.vs.length) gen' ws' c' hdd ?_ rfl ⟨hbx, rfl, h12, h13, h14, h15⟩
        hkept ⟨hq, hok', ⟨hvok', htok', hsame'⟩, ⟨by rw [← h14]; exact hvacc', htacc'⟩, hgr, hlen', ⟨fun _ => hsl', fun hsh => .inl (hstill trivial hsh)⟩⟩ ?_
      · show s.regs.rsp.toBitVec + 16#64 = _
        rw [ht]; bv_omega
      · rw [ht, grant3' _ (by omega) hdd, ← h14, ← h15, imT_cells]
        simp only [Cells, StoreCells2, HotCellsApp2, HotCells, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.fin,
          MB.slot2_assoc]
        simp only [gArgsI, WalkCellsM, WalkCells, StateCells, StoreCells2, HotCellsApp2, HotCells, hY32, hi4, e32,
          putW_W64] at hm
        xsep hm
    | t3 B Y ws3 =>
      obtain ⟨hB, ⟨hY144, hYl⟩, ⟨hl2, -⟩, -⟩ := id hpend
      have hlen3 := htok.long.len
      have hB' : s.regs.r14.toBitVec + 2490368#64 = B := by rw [h14]; exact hB.symm
      have hY8 : (Y + 8#64).toNat = Y.toNat + 8 := MB.toNat_add_c (c := 8) (by omega)
      have hi1 : (Y.toNat + 8) / 8 = Y.toNat / 8 + 1 := by omega
      have e8' : (Y.toNat + 8) % 8 = 0 := by omega
      have hw8 : WrOK (B + Y + 8#64) 8 := by
        have := MB.slot_wr (Y := Y) htacc.2.2.1.1 8 (by omega)
        rw [hB]; exact this
      obtain ⟨htok', hsame', htacc'⟩ := hpp'
      simp only [tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.run, Pend.img, Pend.P]
      rw [hB']
      xrun hk
      xend
      refine rng_retT st' img' ((vi', Pend.fin x.vi.2 s'.regs.rax.toBitVec (.t3 B Y ws3)) : V.Img × TblImg)
        t.regs.rsi.toBitVec (BitVec.ofNat 64 x.vs.length) gen' ws' c' hdd ?_ rfl ⟨hbx, rfl, h12, h13, h14, h15⟩
        hkept ⟨hq, hok', ⟨hvok', htok', hsame'⟩, ⟨by rw [← h14]; exact hvacc', htacc'⟩, hgr, hlen', ⟨fun _ => hsl', fun hsh => .inl (hstill trivial hsh)⟩⟩ ?_
      · show s.regs.rsp.toBitVec + 16#64 = _
        rw [ht]; bv_omega
      · rw [ht, grant3' _ (by omega) hdd, ← h14, ← h15, imT_cells]
        simp only [Cells, StoreCells2, HotCellsApp2, HotCells, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.fin]
        rw [hB']
        simp only [gArgsI, WalkCellsM, WalkCells, StateCells, StoreCells2, HotCellsApp2, HotCells, hY8, hi1, e8',
          putW_W64] at hm
        xsep hm

/-- `base` in the cut file's form. -/
theorem r_base : r_base_stmt := fun hk x R ra t => MB.r_base hk x R ra t

/-- `run` in the cut file's form. -/
theorem r_run : r_run_stmt := fun hgo hk x R ra t g ws => MB.r_run hgo hk x R ra t g ws

/-- `plain` in the cut file's form. -/
theorem r_plain : r_plain_stmt := fun hgo hk x R ra t => MB.r_plain hgo hk x R ra t

end ConLecheX86.F2.Prove.Kept.RangeMF3
