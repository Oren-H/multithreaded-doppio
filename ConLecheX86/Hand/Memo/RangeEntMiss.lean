import ConLecheX86.Hand.Memo.RangeLem1
import ConLecheX86.F2.Prove.Walk.GoPAppA

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.RangeMF3
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Range
open ConLecheX86.Prove.Walk (memo_bump memo_wrap clearStamps length_clearStamps StampsLe aWords)
open ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo

/-- A word of a slot inside a writable table. -/
theorem slot_wr [XHost] {b Y : BitVec 64} {n : Nat} (h : WrOK b n) (c : Nat) (hc : Y.toNat + c + 8 ≤ n) :
    WrOK (b + Y + BitVec.ofNat 64 c) 8 := by
  have e : b + Y + BitVec.ofNat 64 c = b + BitVec.ofNat 64 (Y.toNat + c) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [e]; exact h.sub _ _ (by lia)

/-- The first word of a slot inside a writable table. -/
theorem slot_wr0 [XHost] {b Y : BitVec 64} {n : Nat} (h : WrOK b n) (hc : Y.toNat + 8 ≤ n) :
    WrOK (b + Y) 8 := by
  have e : b + Y = b + BitVec.ofNat 64 Y.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e]; exact h.sub _ _ (by lia)

theorem toNat_add_c {Y : BitVec 64} {c : Nat} (h : Y.toNat + c < 2 ^ 64) :
    (Y + BitVec.ofNat 64 c).toNat = Y.toNat + c := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia

/-- The first table does not wrap. -/
theorem geom_end1 {m : TblImg} (hg : TblGeom m) : m.base.toNat + 8 * m.ws.length ≤ 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, -, -, h, -, -⟩ := hg
  lia

theorem getD_set_ne' (l : List (BitVec 64)) {j k : Nat} (a : BitVec 64) (h : j ≠ k) :
    (l.set j a).getD k 0 = l.getD k 0 := by
  rw [InstMemo.getD_set_eq, if_neg (fun h' => h h'.1)]

theorem getD_set_self' (l : List (BitVec 64)) {j : Nat} (a : BitVec 64) (h : j < l.length) :
    (l.set j a).getD j 0 = a := by
  rw [InstMemo.getD_set_eq, if_pos ⟨rfl, h⟩]

variable [XHost]

/-- The state with `r9` written as the value it is known to hold. -/
theorem wpS_r9 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {a : BitVec 64} (h9 : s.regs.r9.toBitVec = a)
    (hw : wpS p Q E { s with regs := { s.regs with r9 := ⟨a⟩ } } M) : wpS p Q E s M := by
  subst h9
  exact hw

set_option maxHeartbeats 4000000 in
theorem r_entry {V : Tables2} {G : TblImg} {en : BitVec 32} {dm dd : Nat} {lows : Gh} {k kl : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Kept.RangeCodeF3.code_inst_rev_range_c k) (hl : XInfixAt ConLecheX86.F2.Prove.Kept.LowCode.code_inst_low kl) (x : Args (imT0E V G en)) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cutsF V G dm dd lows x R ra t).Region ((rangeN (imT0E V G en) dm dd lows).Outcome dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hF⟩ := hpre
  subst hst
  obtain ⟨hdf, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd16, hrsp16, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := id hacc
  rw [rangeN_pre, cells_vi]
  simp only [Cells, StoreCells2, HotCellsApp2, HotCells]
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf.cap_le
  obtain ⟨-, hdiw, -⟩ := MkApp.kid_facts2 hok (by rw [hdec]; rfl)
  have hrdi' : s.regs.rdi.toBitVec.toNat < x.img.us.length := by lia
  have hfld := lbrCut_fld hok hdec s.regs.rcx.toBitVec.toNat
  rw [← fld_r8] at hfld
  have hrax := zext_rdi hrdi
  have hfb : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
      (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)))).toNat < 65536 := by
    simp only [BitVec.toNat_setWidth, Nat.reducePow]; lia
  xrun hk
  ·
    refine exit_runs (fun m0 hm0 => ?_)
    xgoto hl hm0
    xrun hl
    ·
      xend
      exact rng_exhN rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ (any_absorb (any_absorb (any_frame hm)))
    ·
      have h0 : s.regs.rdx.toBitVec = 0#64 := by assumption
      have hk0 : x.vs.length = 0 := by rw [← hrdx, h0]; rfl
      xend
      refine rng_retN x.st x.img x.vi x.top0 x.k0 x.gen x.ws x.c0 hdd rfl hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        ⟨rfl, rfl, rfl, rfl⟩ ⟨?_, hok, hvok, hvacc, Grow2.refl _, hlen, TabOutN.same _ _ _ _⟩ ?_
      · rw [range_zero hk0]; exact congrArg (fun v => some (v, x.st)) hrax.symm
      · rw [cells_vi]
        simp only [Cells, StoreCells2, HotCellsApp2, HotCells]
        xsep hm
    ·
      have h1 := ult_eq (by assumption :
        (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
          (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)))).ult 65535#64 = true)
      have h2 := ult_eq (by assumption : s.regs.rcx.toBitVec.ult
        (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
          (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)))) = false)
      have hcut : lbrCut x.st s.regs.rdi.toBitVec.toNat s.regs.rcx.toBitVec.toNat = true := by
        rw [hfld]
        simp only [decide_eq_true_eq, decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.reduceMod] at h1 h2
        exact cut_true h1 (Nat.le_of_not_lt h2)
      xend
      refine rng_retN x.st x.img x.vi x.top0 x.k0 x.gen x.ws x.c0 hdd rfl hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        ⟨rfl, rfl, rfl, rfl⟩ ⟨?_, hok, hvok, hvacc, Grow2.refl _, hlen, TabOutN.same _ _ _ _⟩ ?_
      · rw [range_cut hcut]; exact congrArg (fun v => some (v, x.st)) hrax.symm
      · rw [cells_vi]
        simp only [Cells, StoreCells2, HotCellsApp2, HotCells]
        xsep hm
  ·
    have h2 := ult_eq (by assumption : s.regs.rcx.toBitVec.ult
      (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
        (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)))) = true)
    have hcut : lbrCut x.st s.regs.rdi.toBitVec.toNat s.regs.rcx.toBitVec.toNat = false := by
      rw [hfld]; apply cut_false; right; simp only [decide_eq_true_eq, BitVec.toNat_ofNat, Nat.reduceMod] at h2; lia
    have hcx' : s.regs.rcx.toBitVec.toNat < satLbr := by
      simp only [decide_eq_true_eq] at h2; unfold satLbr; lia
    xcut .go
    · exact ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hF, hcut, hcx'⟩
    · simp only [MemF, Cells, StoreCells2, HotCellsApp2, HotCells]
      xsep hm

set_option maxHeartbeats 4000000 in
theorem r_miss1 {V : Tables2} {G : TblImg} {en : BitVec 32} {dm dd : Nat} {lows : Gh} {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Kept.RangeCodeF3.code_inst_rev_range_c k) (x : Args (imT0E V G en)) (R : SepProp)
    (ra : Int64) (t : MachineData) (Y : BitVec 64) :
    (cutsF V G dm dd lows x R ra t).Region ((rangeN (imT0E V G en) dm dd lows).Outcome dd x R ra t) (.miss1 Y) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hcx'⟩, hk4, hkey, ⟨hY32, hYlen⟩, hr9⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd16, hrsp16, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hvok1, htok, hsame⟩ := id hvok
  obtain ⟨hvacc1, htacc⟩ := id hvacc
  have htacc' : WrOK x.vi.snd.base (8 * x.vi.snd.ws.length) := htacc.1
  have hgend := geom_end1 htok.geom
  have hY8 : (Y + 8#64).toNat = Y.toNat + 8 := toNat_add_c (by lia)
  have hY16 : (Y + 16#64).toNat = Y.toNat + 16 := toNat_add_c (by lia)
  have hi1 : (Y.toNat + 8) / 8 = Y.toNat / 8 + 1 := by lia
  have hi2 : (Y.toNat + 16) / 8 = Y.toNat / 8 + 2 := by lia
  have hm8 : (Y.toNat + 8) % 8 = 0 := by lia
  have hm16 : (Y.toNat + 16) % 8 = 0 := by lia
  have hw0 : WrOK (x.vi.snd.base + Y) 8 := slot_wr0 htacc' (by lia)
  have hw8 : WrOK (x.vi.snd.base + Y + 8#64) 8 := slot_wr htacc' 8 (by lia)
  have hw16 : WrOK (x.vi.snd.base + Y + 16#64) 8 := slot_wr htacc' 16 (by lia)
  refine wpS_r9 hr9 ?_
  simp only [MemF, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Cells, StoreCells2, HotCellsApp2, HotCells]
  xrun hk
  generalize hR9 : UInt64.ofBitVec (x.vi.snd.base + Y) = R9
  xcut (.imrun (.t1 Y (((x.vi.snd.ws.set (Y.toNat / 8) s.regs.r10.toBitVec).set (Y.toNat / 8 + 1)
    s.regs.r11.toBitVec).set (Y.toNat / 8 + 2) s.regs.rax.toBitVec)))
  · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hcx'⟩, by lia, by rw [← hR9]; rfl,
      ⟨hY32, hYlen⟩, ?_, ?_, ?_⟩
    · simp only [List.length_set]
    · intro n hn
      rw [getD_set_ne' _ _ (show Y.toNat / 8 + 2 ≠ n by lia), getD_set_ne' _ _ (show Y.toNat / 8 + 1 ≠ n by lia),
        getD_set_ne' _ _ (show Y.toNat / 8 ≠ n by lia)]
    · have hl0 : Y.toNat / 8 < x.vi.snd.ws.length := by lia
      rw [getD_set_ne' _ _ (show Y.toNat / 8 + 2 ≠ Y.toNat / 8 by lia),
        getD_set_ne' _ _ (show Y.toNat / 8 + 1 ≠ Y.toNat / 8 by lia), getD_set_self' _ _ hl0,
        getD_set_ne' _ _ (show Y.toNat / 8 + 2 ≠ Y.toNat / 8 + 1 by lia),
        getD_set_self' _ _ (by simp only [List.length_set]; lia), getD_set_self' _ _ (by simp only [List.length_set]; lia)]
      exact hkey
  · simp only [hY8, hY16, hi1, hi2, hm8, hm16, putW_W64] at hm
    simp only [MemF, Pend.img, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Cells, StoreCells2, HotCellsApp2, HotCells]
    xsep hm

end ConLecheX86.F2.Prove.Kept.RangeMF3
