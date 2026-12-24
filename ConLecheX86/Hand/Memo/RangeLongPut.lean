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

omit [XHost] in
/-- **The pair `i` written**: the words are the key's but for the pairs before it. -/
theorem miss3_set {V : Tables2} {x : Args V} {t : MachineData} {m : TblImg} {Y : BitVec 64} {i : Nat} {ws : List (BitVec 64)}
    (h : Miss3 x t m Y i ws) (h1 : 1 ≤ i) (hn : i ≤ longN x.vs.length) (h32 : x.vs.length ≤ 32)
    (hl : Y.toNat / 8 + 18 ≤ ws.length) :
    Miss3 x t m Y (i - 1) (ws.set (Y.toNat / 8 + 18 - i) (u64At x.vs (x.vs.length - 2 * i))) := by
  obtain ⟨hlen, hout, k0, k2, kp⟩ := h
  have hn15 : longN x.vs.length ≤ 15 := by unfold longN; omega
  refine ⟨by rw [List.length_set]; exact hlen, ?_, ?_, ?_, ?_⟩
  · intro n hn'
    rw [InstMemo.getD_set_eq, if_neg (by omega)]
    exact hout n hn'
  · rw [InstMemo.getD_set_eq, if_neg (by omega)]; exact k0
  · rw [InstMemo.getD_set_eq, if_neg (by omega)]; exact k2
  · intro j hj1 hj2
    by_cases hji : j = i
    · subst hji
      rw [InstMemo.getD_set_eq, if_pos ⟨rfl, by omega⟩]
    · rw [InstMemo.getD_set_eq, if_neg (by omega)]
      exact kp j (by omega) hj2

omit [XHost] in
/-- **Words 0 and 2 written**: every pair is still to come. -/
theorem miss3_start {V : Tables2} {x : Args V} {t : MachineData} {m : TblImg} {Y : BitVec 64}
    (hl : Y.toNat / 8 + 18 ≤ m.ws3.length) :
    Miss3 x t m Y (longN x.vs.length) ((m.ws3.set (Y.toNat / 8) (key30 x t)).set (Y.toNat / 8 + 2) (u64At x.vs 0)) := by
  refine ⟨by rw [List.length_set, List.length_set], ?_, ?_, ?_, fun j h1 h2 => absurd h1 (Nat.not_lt.mpr h2)⟩
  · intro n hn'
    rw [InstMemo.getD_set_eq, if_neg (by omega), InstMemo.getD_set_eq, if_neg (by omega)]
  · rw [InstMemo.getD_set_eq, if_neg (by omega), InstMemo.getD_set_eq, if_pos ⟨rfl, by omega⟩]
  · rw [InstMemo.getD_set_eq, if_pos ⟨rfl, by rw [List.length_set]; omega⟩]

set_option maxHeartbeats 4000000 in
/-- The region `klobs`: words 0 and 2 of the slot written. -/
theorem r_klobs : r_klobs_stmt := by
  intro V G dm dd k lows hk x R ra t Y
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hcxs⟩, ⟨h13, h32, hrc0⟩, hY, hr9, hr11, hr10, hrax⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd16, hrsp16, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hvok1, htok, hsame⟩ := id hvok
  obtain ⟨hvacc1, htacc⟩ := id hvacc
  have h14 : s.regs.r14.toBitVec = t.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1]
  have hlen3 := htok.long.len
  have hla : LongAcc s.regs.r14.toBitVec := by rw [h14]; exact htacc.2.2.1
  obtain ⟨hY144, hYl⟩ := id hY
  rw [← h14] at hr9
  have hwB : WrOK (s.regs.r14.toBitVec + 2490368#64) 147456 := hla.1
  simp only [MemF, tblCells0, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
  obtain ⟨B, hB⟩ : ∃ B, s.regs.r14.toBitVec + 2490368#64 = B := ⟨_, rfl⟩
  rw [hB] at hr9 hwB ⊢
  refine wpS_r9 hr9 ?_
  have hBt : B + Y = t.regs.r14.toBitVec + 2490368#64 + Y := by rw [← h14, hB]
  have hw0 : WrOK (B + Y) 8 := slot_wr0 hwB (by omega)
  have hw16 : WrOK (B + Y + 16#64) 8 := slot_wr hwB 16 (by omega)
  have hY16 : (Y + 16#64).toNat = Y.toNat + 16 := toNat_add_c (by omega)
  have e16 : (Y.toNat + 16) % 8 = 0 := by omega
  have i16 : (Y.toNat + 16) / 8 = Y.toNat / 8 + 2 := by omega
  obtain ⟨n, hn⟩ : ∃ n, n = longN x.vs.length := ⟨_, rfl⟩
  have hn1 : 1 ≤ n ∧ n < 30 := by rw [hn]; unfold longN; omega
  rw [← hn] at hr11
  have hst := miss3_start (x := x) (t := t) (m := x.vi.2) (Y := Y) (by omega)
  rw [← hn] at hst
  obtain ⟨k0, hk0⟩ : ∃ k0, k0 = key30 x t := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ k2, k2 = u64At x.vs 0 := ⟨_, rfl⟩
  rw [← hk0] at hr10 hst
  rw [← hk2] at hrax hst
  obtain ⟨W, hW⟩ : ∃ W, W = (x.vi.2.ws3.set (Y.toNat / 8) k0).set (Y.toNat / 8 + 2) k2 := ⟨_, rfl⟩
  rw [← hW] at hst
  xrun hk
  refine X86WP.Loop.exit_cut (C := cutsF V G dm dd lows x R ra t) (.klput Y n W) rfl (fun m hm => ⟨?pre, ⟨?mem, ?meas⟩⟩)
  case pre =>
    show Flat dm dd lows x t _ ∧ ThreeK x t ∧ SlotIn3 Y ∧ B + Y = t.regs.r14.toBitVec + 2490368#64 + Y ∧
      s.regs.r11.toBitVec = negN n ∧ 1 ≤ n ∧ n ≤ longN x.vs.length ∧ Miss3 x t x.vi.2 Y n W
    exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hcxs⟩, ⟨h13, h32, hrc0⟩, hY, hBt, hr11, hn1.1,
      Nat.le_of_eq hn, hst⟩
  case mem =>
    rw [e16, i16, hr10, hrax] at hm
    simp only [putW_W64] at hm
    show m ⊨ MemF dd x R ra t _ { x.vi.2 with ws3 := W }
    simp only [MemF, tblCells0, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
    rw [hB, hW]
    xsep hm
  case meas => show 40 + n < 70; omega

set_option maxHeartbeats 4000000 in
/-- The region `klput`: the pair `i` written; behind the last one, on to the walk. -/
theorem r_klput : r_klput_stmt := by
  intro V G dm dd k lows hk x R ra t Y i ws
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hcxs⟩, ⟨h13, h32, hrc0⟩, hY, hr9, hr11, hi1, hin, hmiss⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd16, hrsp16, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hvok1, htok, hsame⟩ := id hvok
  obtain ⟨hvacc1, htacc⟩ := id hvacc
  have hsiv : s.regs.rsi.toBitVec = t.regs.rsi.toBitVec := by rw [hsi]
  have hracc' : RdOK (s.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) := by
    rw [hsiv]; exact hracc
  have h14 : s.regs.r14.toBitVec = t.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1]
  have hlen3 : ws.length = 18432 := hmiss.1.trans htok.long.len
  have hla : LongAcc s.regs.r14.toBitVec := by rw [h14]; exact htacc.2.2.1
  obtain ⟨hY144, hYl⟩ := id hY
  have hin' : 2 * i + 1 ≤ x.vs.length := by unfold longN at hin; omega
  have hiv := negN_toNat hi1 (by omega : i ≤ 32)
  rw [← h14] at hr9
  have hwB : WrOK (s.regs.r14.toBitVec + 2490368#64) 147456 := hla.1
  have hm' := miss3_set hmiss hi1 hin h32 (by omega)
  simp only [MemF, tblCells0, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Cells, ← words32_eq]
  rw [← hsiv]
  refine wpS_r9r11 hr9 hr11 ?_
  generalize hB : s.regs.r14.toBitVec + 2490368#64 = B at hwB ⊢
  generalize hr : negN i = r at hiv ⊢
  have ho1 : (r * 8#64 + BitVec.ofNat 64 (4 * x.vs.length)).toNat = 4 * x.vs.length - 8 * i := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hiv]; omega
  have hrE : RdOK (s.regs.rsi.toBitVec + r * 8#64) 8 := by
    refine RdOK.within hracc' ?_
    rw [idx_off, ho1]
    omega
  have hea := long_ea (B := B) hY144 (by omega : i ≤ 18) hr.symm
  have hj : Y.toNat / 8 + 18 - i < ws.length := by omega
  have hwT : WrOK (B + Y + r * 8#64 + 144#64) 8 := by
    rw [hea]
    exact hwB.sub _ 8 (by omega)
  obtain ⟨H, hH, hHs⟩ := long_cell hj hea
  clear hiv
  rw [hH]
  have hval : u64At x.vs ((r * 8#64 + BitVec.ofNat 64 (4 * x.vs.length)).toNat / 4) = u64At x.vs (x.vs.length - 2 * i) := by
    rw [ho1, show (4 * x.vs.length - 8 * i) / 4 = x.vs.length - 2 * i by omega]
  xstep 3
  rw [hval]
  refine wpS_swap (F := ?fr) (hHs (u64At x.vs (x.vs.length - 2 * i))) ?he ?_
  case he => xent
  xrun hk
  ·
    rename_i hne
    have hi2 : i ≠ 1 := by
      intro h
      rw [← hr, (negN_zero hi1 (by omega)).2 h] at hne
      exact absurd hne (by decide)
    xcut (.klput Y (i - 1) (ws.set (Y.toNat / 8 + 18 - i) (u64At x.vs (x.vs.length - 2 * i))))
    · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hcxs⟩, ⟨h13, h32, hrc0⟩, hY, by rw [← hB, h14], ?_, by omega,
        by omega, hm'⟩
      rw [← hr]; exact negN_succ hi1 (by omega)
    · simp only [MemF, tblCells0, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Cells, ← words32_eq]
      rw [← hsiv, hB]
      xsep hm
    · omega
  ·
    rename_i heq0
    have hi0 : i = 1 := by rw [← hr] at heq0; exact (negN_zero hi1 (by omega)).1 heq0
    subst hi0
    xcut (.imrun (.t3 (t.regs.r14.toBitVec + 2490368#64) Y (ws.set (Y.toNat / 8 + 17) (u64At x.vs (x.vs.length - 2)))))
    · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hcxs⟩, h32, by rw [← h14, hB]; rfl, rfl, hY, by simpa using hm', h13, h32, hrc0⟩
    · simp only [MemF, Pend.img, tblCells0, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Cells, ← words32_eq]
      rw [← hsiv, hB]
      simp only [Nat.mul_one, show Y.toNat / 8 + 18 - 1 = Y.toNat / 8 + 17 by omega] at hm
      xsep hm

end ConLecheX86.F2.Prove.Kept.RangeMF3.T3
