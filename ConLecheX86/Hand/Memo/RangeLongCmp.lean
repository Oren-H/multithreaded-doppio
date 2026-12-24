import ConLecheX86.Hand.Memo.RangeLongLem

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.RangeMF3.T3
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Range
open ConLecheX86.Prove.Walk (memo_bump memo_wrap clearStamps length_clearStamps StampsLe aWords)
open ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo
open ConLecheX86.F2.Prove.Kept.RangeMF3.T2

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- The region `klcmp`: the pair `i` compared. -/
theorem r_klcmp : r_klcmp_stmt := by
  intro V G en dm dd k lows hk x R ra t Y i
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hcxs⟩, ⟨h13, h32, hrc0⟩, hY, hr9, hr11, hi1, hin, hkey⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd16, hrsp16, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hvok1, htok, hsame⟩ := id hvok
  obtain ⟨hvacc1, htacc⟩ := id hvacc
  have hsiv : s.regs.rsi.toBitVec = t.regs.rsi.toBitVec := by rw [hsi]
  have hracc' : RdOK (s.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) := by
    rw [hsiv]; exact hracc
  have h14 : s.regs.r14.toBitVec = t.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1]
  have hlen3 := htok.long.len
  have hla : LongAcc s.regs.r14.toBitVec := by rw [h14]; exact htacc.2.2.1
  obtain ⟨hY144, hYl⟩ := id hY
  have hin' : 2 * i + 1 ≤ x.vs.length := by unfold longN at hin; lia
  have hiv := negN_toNat hi1 (by lia : i ≤ 32)
  have hlb : LongAcc s.regs.r14.toBitVec := hla
  rw [← h14] at hr9
  have hwB : WrOK (s.regs.r14.toBitVec + 2490368#64) 147456 := hla.1
  simp only [MemF, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Cells, ← words32_eq]
  rw [← hsiv]
  refine wpS_r9r11 hr9 hr11 ?_
  generalize hB : s.regs.r14.toBitVec + 2490368#64 = B at hwB ⊢
  generalize hr : negN i = r at hiv ⊢
  have ho1 : (r * 8#64 + BitVec.ofNat 64 (4 * x.vs.length)).toNat = 4 * x.vs.length - 8 * i := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hiv]; lia
  have hrE : RdOK (s.regs.rsi.toBitVec + r * 8#64) 8 := by
    refine RdOK.within hracc' ?_
    rw [idx_off, ho1]
    lia
  have hea := long_ea (B := B) hY144 (by lia : i ≤ 18) hr.symm
  have hj : Y.toNat / 8 + 18 - i < x.vi.snd.ws3.length := by lia
  have hrT : RdOK (B + Y + r * 8#64 + 144#64) 8 := by
    rw [hea]
    exact RdOK.of_wr (hwB.sub _ 8 (by lia))
  obtain ⟨H, hH, -⟩ := long_cell hj hea
  have hr8 : RdOK (B + Y + 8#64) 8 := RdOK.of_wr (slot_wr hwB 8 (by lia))
  have hY8 : (Y + 8#64).toNat = Y.toNat + 8 := toNat_add_c (by lia)
  clear hiv
  rw [hH]
  have hval : u64At x.vs ((r * 8#64 + BitVec.ofNat 64 (4 * x.vs.length)).toNat / 4) = u64At x.vs (x.vs.length - 2 * i) := by
    rw [ho1, show (4 * x.vs.length - 8 * i) / 4 = x.vs.length - 2 * i by lia]
  xstep 4
  ·
    xcut (.klput Y i x.vi.2.ws3)
    · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hcxs⟩, ⟨h13, h32, hrc0⟩, hY, by rw [← hB, h14], hr.symm, hi1, hin,
        rfl, fun _ _ => rfl, hkey⟩
    · simp only [MemF, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Cells, ← words32_eq]
      rw [← hsiv, hB, hH]
      xsep hm
    · lia
  rename_i heq
  rw [hval] at heq
  have hkey' : Key3 x t x.vi.2.ws3 (Y.toNat / 8) (i - 1) := by
    refine ⟨hkey.1, hkey.2.1, fun j h1 h2 => ?_⟩
    by_cases hji : j = i
    · subst hji; exact heq
    · exact hkey.2.2 j (by lia) h2
  refine wpS_swap (F := ?fr) hH.symm ?he ?_
  case he => xent
  have hrR : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hrS
  xrun hk
  ·
    rename_i hne
    have hi2 : i ≠ 1 := by
      intro h
      rw [← hr, (negN_zero hi1 (by lia)).2 h] at hne
      exact absurd hne (by decide)
    xcut (.klcmp Y (i - 1))
    · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hcxs⟩, ⟨h13, h32, hrc0⟩, hY, by rw [← hB, h14], ?_, by lia,
        by lia, hkey'⟩
      rw [← hr]; exact negN_succ hi1 (by lia)
    · simp only [MemF, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Cells, ← words32_eq]
      rw [← hsiv, hB]
      xsep hm
    · lia
  ·
    rename_i heq0
    have hi0 : i = 1 := by rw [← hr] at heq0; exact (negN_zero hi1 (by lia)).1 heq0
    subst hi0
    xend
    have hres := hit3 x t htok hok.wf hrdi ⟨h13, h32, hrc0⟩ hY hkey'
    obtain ⟨hbx, hbp, h12', h13', h14', h15⟩ := id hsaved
    refine rng_retN x.st x.img x.vi x.top0 x.k0 x.gen x.ws x.c0 hdd ?_ (by first | rfl | exact hdf) hsaved hkept
      ⟨?_, hok, ⟨hvok1, htok, hsame⟩, ⟨hvacc1, htacc⟩, Grow2.refl _, hlen, TabOutN.same _ _ _ _⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _
      rw [hsp]
    · rw [hres, rd_word _ (by lia) (show 8 = 8 * 1 from rfl)]
    · rw [← hsp, ← h14', ← h15, cells_vi]
      simp only [tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Cells, ← words32_eq]
      rw [← hsiv, hB]
      xsep hm

end ConLecheX86.F2.Prove.Kept.RangeMF3.T3
