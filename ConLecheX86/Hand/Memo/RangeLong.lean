import ConLecheX86.Hand.Memo.RangeT2Helpers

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

/-- **The place of a hash**: nine times the upper ten bits of a word, times 16, is a slot's byte offset. -/
theorem wpS_place {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {a : BitVec 64} (h9 : s.regs.r9.toBitVec = (a >>> 54 + (a >>> 54) * 8#64) <<< 4)
    (hw : ∀ Y : BitVec 64, SlotIn3 Y → wpS p Q E { s with regs := { s.regs with r9 := ⟨Y⟩ } } M) : wpS p Q E s M := by
  refine wpS_r9 h9 (hw _ ?_)
  have ha := a.isLt
  have e : ((a >>> 54 + (a >>> 54) * 8#64) <<< 4).toNat = 144 * (a.toNat / 2 ^ 54) := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    lia
  unfold SlotIn3
  rw [e]
  lia

/-- The access of the third table's place `Y`, at the byte `c` of the slot. -/
theorem long_wr {S Y : BitVec 64} (h : LongAcc S) (hY : SlotIn3 Y) (c : Nat) (hc : c + 8 ≤ 144) :
    WrOK (S + 2490368#64 + Y + BitVec.ofNat 64 c) 8 := by
  have h2 := hY.2
  exact slot_wr h.1 c (by lia)

omit [XHost] in
/-- The key register `(k << 32) | e` is word 0 of the third table's key. -/
theorem key30_eq {V : Tables2} (x : Args V) (t : MachineData) {rk re : BitVec 64} (hk : rk.toNat = x.vs.length)
    (hk32 : x.vs.length ≤ 32) (he : re.toNat = t.regs.rdi.toBitVec.toNat) (he32 : re.toNat < 2 ^ 32) :
    rk <<< 32 ||| re = key30 x t := by
  have h := w0_eq (rk := rk) (rd := 0#64) (re := re) (by simp only [BitVec.toNat_ofNat]; lia) he32
  rw [show rk + 0#64 * 8#64 = rk by simp] at h
  rw [h]
  unfold key30
  rw [hk, he]
  simp

/-- A state whose `r9`, `r11` are `v`, `w` is the state with these values. -/
theorem wpS_r9r11 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v w : BitVec 64} (h9 : s.regs.r9.toBitVec = v) (h11 : s.regs.r11.toBitVec = w)
    (hw : wpS p Q E { s with regs := { s.regs with r9 := ⟨v⟩, r11 := ⟨w⟩ } } M) : wpS p Q E s M := by
  subst h9 h11
  exact hw

omit [XHost] in
/-- An indexed address from the start of the entries. -/
theorem idx_off (a b c : BitVec 64) : a + b - (a - c) = b + c := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add]
  lia

/-- A frame step of the `wpS` memory: the atoms `A` (found by `xent`, rest `F`) become `C`. -/
theorem wpS_swap {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P A C F : SepProp} (hAC : A = C) (he : P ⊢ A ∗ F)
    (h : wpS p Q E s (SepProp.Satisfies (C ∗ F))) : wpS p Q E s (SepProp.Satisfies P) := by
  subst hAC
  exact wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

omit [XHost] in
/-- **One word of the third table taken out**: the word at the address `ea` (word `j`), and what is left; any word put back there gives
the table with that word. -/
theorem long_cell {B ea : BitVec 64} {ws : List (BitVec 64)} {j : Nat} (hj : j < ws.length)
    (he : ea = B + BitVec.ofNat 64 (8 * j)) :
    ∃ H : SepProp, (B ↦₆₄* ws) = (ea ↦₆₄ ws.getD j 0) ∗ H ∧ ∀ v, (ea ↦₆₄ v) ∗ H = (B ↦₆₄* ws.set j v) :=
  ⟨_, by rw [WordList.words_cell B ws j hj, he]; rfl, fun v => by rw [he]; exact WordList.words_cell_set B ws j hj v⟩

omit [XHost] in
/-- The slot's word `18 - i` as the text names it: `144(%r9,%r11,8)` with `r11 = - i`. -/
theorem long_ea {B Y r : BitVec 64} {i : Nat} (hY : Y.toNat % 144 = 0) (hi : i ≤ 18) (hr : r = negN i) :
    B + Y + r * 8#64 + 144#64 = B + BitVec.ofNat 64 (8 * (Y.toNat / 8 + 18 - i)) := by
  have e1 : r * 8#64 + 144#64 = BitVec.ofNat 64 (144 - 8 * i) := by
    rw [hr, negN_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  have e2 : Y = BitVec.ofNat 64 Y.toNat := by simp
  rw [BitVec.add_assoc (B + Y), e1, BitVec.add_assoc]
  congr 1
  rw [show 8 * (Y.toNat / 8 + 18 - i) = Y.toNat + (144 - 8 * i) by lia, BitVec.ofNat_add, ← e2]

omit [XHost] in
/-- One step up. -/
theorem negN_succ {i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ 32) : negN i + 1#64 = negN (i - 1) := by
  rw [negN_eq, negN_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- The count ends at `i = 1`. -/
theorem negN_zero {i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ 32) : negN i + 1#64 = 0#64 ↔ i = 1 := by
  rw [negN_eq]
  constructor
  · intro h
    have h := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at h
    lia
  · rintro rfl; rfl

omit [XHost] in
theorem negN_toNat {i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ 32) : (negN i).toNat = 2 ^ 64 - i := by
  rw [negN_eq]
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia

set_option maxHeartbeats 4000000 in
/-- The region `kl`. -/
theorem r_kl : r_kl_stmt := by
  intro V G en dm dd k lows hk x R ra t
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hcut, hcxs⟩, hk4, hr8⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd16, hrsp16, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hvok1, htok, hsame⟩ := id hvok
  obtain ⟨hvacc1, htacc⟩ := id hvacc
  have hsiv : s.regs.rsi.toBitVec = t.regs.rsi.toBitVec := by rw [hsi]
  have hdxS : s.regs.rdx.toBitVec.toNat = x.vs.length := by rw [hdx]; exact hrdx
  have hracc' : RdOK (s.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) := by
    rw [hsiv]; exact hracc
  have htopS : 4 * x.vs.length ≤ s.regs.rsi.toBitVec.toNat := by rw [hsiv]; exact htop
  have hrdiS : s.regs.rdi.toBitVec.toNat < 2 ^ 32 := by rw [hdi]; exact hrdi
  simp only [MemF, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Cells, ← words32_eq]
  rw [← hsiv]
  xstep 10
  · xcut .base
    · exact ⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hcut, hcxs⟩
    · simp only [MemF, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Cells, ← words32_eq]
      rw [← hsiv]
      xsep hm
  · xcut .base
    · exact ⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hcut, hcxs⟩
    · simp only [MemF, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Cells, ← words32_eq]
      rw [← hsiv]
      xsep hm
  · have hk32 := km1_le (c := 31) (d := s.regs.rdx.toBitVec) (by decide) (by rw [← hr8]; assumption)
    have h32 : x.vs.length ≤ 32 := by lia
    have h13 : 13 ≤ x.vs.length := by lia
    have hrc0 : t.regs.rcx.toBitVec.toNat = 0 := by
      rw [← hcx, (by assumption : s.regs.rcx.toBitVec = 0#64)]; rfl
    have hL : Live x t := ⟨by lia, hcut⟩
    have hdxv : s.regs.rdx.toBitVec = BitVec.ofNat 64 x.vs.length := by rw [hdx]; exact rdx_eq hrdx
    have hrE : RdOK (s.regs.rsi.toBitVec + -s.regs.rdx.toBitVec * 4#64) 8 := by
      have hea : s.regs.rsi.toBitVec + -s.regs.rdx.toBitVec * 4#64 = s.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * x.vs.length) := by
        rw [hdxv]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_neg, BitVec.toNat_ofNat]
        lia
      rw [hea]
      have := RdOK.sub hracc' 0 8 (by lia)
      simpa using this
    generalize hrg : -s.regs.rdx.toBitVec = r at hrE ⊢
    have hrv : r.toNat = 2 ^ 64 - x.vs.length := by
      rw [← hrg, BitVec.toNat_neg]; lia
    have ho1 : (r * 4#64 + BitVec.ofNat 64 (4 * x.vs.length)).toNat = 0 := by
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hrv]; lia
    have ho2 : (BitVec.ofNat 64 (4 * x.vs.length) + r * 4#64).toNat = 0 := by rw [BitVec.add_comm]; exact ho1
    have hkey : s.regs.rdx.toBitVec <<< 32 ||| s.regs.rdi.toBitVec = key30 x t :=
      key30_eq x t hdxS h32 (by rw [hdi]) hrdiS
    have hrax : u64At x.vs ((r * 4#64 + BitVec.ofNat 64 (4 * x.vs.length)).toNat / 4) = u64At x.vs 0 := by rw [ho1]
    have hr11 : -(s.regs.r8.toBitVec >>> 1) = negN (longN x.vs.length) := by
      rw [hr8, negN_eq]
      apply BitVec.eq_of_toNat_eq
      have e1 : (s.regs.rdx.toBitVec - 1#64).toNat = x.vs.length - 1 := by
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hdxS]; lia
      simp only [BitVec.toNat_neg, BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
        longN] at e1 ⊢
      lia
    xstep 13
    refine wpS_place rfl ?_
    intro Y hY
    have hY2 := hY
    obtain ⟨hY144, hYl⟩ := hY2
    have h14 : s.regs.r14.toBitVec = t.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1]
    have hlen3 := htok.long.len
    have hla : LongAcc s.regs.r14.toBitVec := by rw [h14]; exact htacc.2.2.1
    have hr0 : RdOK (s.regs.r14.toBitVec + 2490368#64 + Y) 8 := by
      have := RdOK.of_wr (long_wr hla hY 0 (by lia))
      rwa [show s.regs.r14.toBitVec + 2490368#64 + Y + BitVec.ofNat 64 0 = s.regs.r14.toBitVec + 2490368#64 + Y by simp]
        at this
    have hr16 : RdOK (s.regs.r14.toBitVec + 2490368#64 + Y + 16#64) 8 := RdOK.of_wr (long_wr hla hY 16 (by lia))
    have hY16 : (Y + 16#64).toNat = Y.toNat + 16 := toNat_add_c (by lia)
    xstep 4
    refine wpS_r9 (v := s.regs.r14.toBitVec + 2490368#64 + Y)
      (show s.regs.r14.toBitVec + Y + 2490368#64 = s.regs.r14.toBitVec + 2490368#64 + Y by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) ?_
    generalize hB : s.regs.r14.toBitVec + 2490368#64 = B at hr0 hr16 ⊢
    xrun hk
    · xcut (.klobs Y)
      · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hcxs⟩, ⟨h13, h32, hrc0⟩, hY, by rw [← hB, h14], hr11, hkey, hrax⟩
      · simp only [MemF, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Cells, ← words32_eq]
        rw [← hsiv, hB]
        xsep hm
    · xcut (.klobs Y)
      · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hcxs⟩, ⟨h13, h32, hrc0⟩, hY, by rw [← hB, h14], hr11, hkey, hrax⟩
      · simp only [MemF, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Cells, ← words32_eq]
        rw [← hsiv, hB]
        xsep hm
    · rename_i e0 e2
      rw [rd_word _ (by lia) (show 16 = 8 * 2 from rfl), hrax] at e2
      rw [getD0, hkey] at e0
      obtain ⟨n, hn⟩ : ∃ n, n = longN x.vs.length := ⟨_, rfl⟩
      have hn1 : 1 ≤ n ∧ n < 30 := by rw [hn]; unfold longN; lia
      rw [← hn] at hr11
      xcut (.klcmp Y n)
      · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hcxs⟩, ⟨h13, h32, hrc0⟩, hY, by rw [← hB, h14], hr11,
          hn1.1, Nat.le_of_eq hn, e0, e2, fun j h1 h2 => absurd h1 (Nat.not_lt.mpr (by rw [hn]; exact h2))⟩
      · simp only [MemF, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Cells, ← words32_eq]
        rw [← hsiv, hB]
        xsep hm
      · lia

end ConLecheX86.F2.Prove.Kept.RangeMF3.T3
