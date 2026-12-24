import ConLecheX86.Hand.Memo.RangeT2Helpers
import ConLecheX86.Hand.Memo.RangeCalls
import ConLecheX86.Hand.Memo.RangeRuns
import ConLecheX86.Hand.Memo.RangeLongLem

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.RangeMF3
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Range
open ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo

variable [XHost]

namespace MB

omit [XHost] in
/-- The words of the first table after the answer `w` is written into word 3 of the slot at the byte offset `Y`. -/
theorem getD_ans1 {ws1 : List (BitVec 64)} {Y : BitVec 64} (w : BitVec 64) (hl : Y.toNat / 8 + 3 < ws1.length)
    (n : Nat) : (ws1.set (Y.toNat / 8 + 3) w).getD n 0 = if Y.toNat / 8 + 3 = n then w else ws1.getD n 0 := by
  rw [InstMemo.getD_set_eq]
  by_cases h : Y.toNat / 8 + 3 = n
  · rw [if_pos ⟨h, hl⟩, if_pos h]
  · rw [if_neg (fun h' => h h'.1), if_neg h]

end MB

/-- **The first table's clause after a miss's answer is written.** -/
theorem pend_post_t1 {V : Tables2} {G : TblImg} {en : BitVec 32} (x : Args (imT0E V G en)) (t : MachineData) (Y : BitVec 64)
    (ws1 : List (BitVec 64)) (hvok : (imT0E V G en).ok x.st x.img x.vi) (hwf : x.st.WF)
    (hargs : ArgsDec x.st x.args x.As) (hdec : x.st.decodeE t.regs.rdi.toBitVec.toNat = some x.E)
    (hrdi : t.regs.rdi.toBitVec.toNat < 2 ^ 32) (hcx : t.regs.rcx.toBitVec.toNat < satLbr)
    (htacc : TblAcc t.regs.r14.toBitVec x.vi.2) (hpend : PendOK x t x.vi.2 (.t1 Y ws1)) (w : BitVec 64) (st' : Store)
    (hq : instRevRangeWF2 memoNever x.st t.regs.rdi.toBitVec.toNat x.args 0 x.vs.length t.regs.rcx.toBitVec.toNat =
      some (w.toNat, st')) :
    TblOK st' ((Pend.t1 Y ws1).fin x.vi.2 w) ∧ TblKeep G ((Pend.t1 Y ws1).fin x.vi.2 w) ∧
      TblAcc t.regs.r14.toBitVec ((Pend.t1 Y ws1).fin x.vi.2 w) := by
  obtain ⟨-, htok, hsame⟩ := hvok
  obtain ⟨⟨hY32, hYlen⟩, hl1, hout, hkey⟩ := hpend
  have hl3 : Y.toNat / 8 + 3 < ws1.length := by lia
  have hget := MB.getD_ans1 (ws1 := ws1) (Y := Y) w hl3
  have hl' : (ws1.set (Y.toNat / 8 + 3) w).length = x.vi.2.ws.length := by rw [List.length_set, hl1]
  have hx : Ext x.st st' := range_ext hwf hdec hargs hq
  have hv : ∀ v ∈ vsN x, v < 2 ^ 32 := T2.vsN_lt x
  have hs0 : ∀ c, c < 3 → slotW (ws1.set (Y.toNat / 8 + 3) w) (Y.toNat / 32) c =
      (ws1.getD (Y.toNat / 8 + c) 0).toNat := by
    intro c hc
    unfold slotW
    rw [hget, if_neg (by lia), show 4 * (Y.toNat / 32) + c = Y.toNat / 8 + c by lia]
  have hk : imKeyN t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat (vsN x) =
      some (slotW (ws1.set (Y.toNat / 8 + 3) w) (Y.toNat / 32) 0,
        slotW (ws1.set (Y.toNat / 8 + 3) w) (Y.toNat / 32) 1,
        slotW (ws1.set (Y.toNat / 8 + 3) w) (Y.toNat / 32) 2) := by
    rw [hs0 0 (by lia), hs0 1 (by lia), hs0 2 (by lia), Nat.add_zero]
    exact hkey
  have hr : slotW (ws1.set (Y.toNat / 8 + 3) w) (Y.toNat / 32) 3 = w.toNat := by
    unfold slotW
    rw [hget, if_pos (by lia)]
  have hother : ∀ j, j ≠ Y.toNat / 32 → ∀ c, c < 4 →
      slotW (ws1.set (Y.toNat / 8 + 3) w) j c = slotW x.vi.2.ws j c := by
    intro j hj c hc
    unfold slotW
    rw [hget, if_neg (by lia), hout _ (by lia)]
  have hrun : instRevRangeWF2 memoNever x.st t.regs.rdi.toBitVec.toNat (vsN x).toArray 0 (vsN x).length
      t.regs.rcx.toBitVec.toNat = some (w.toNat, st') := by
    rw [T2.vsN_length]; exact hq
  have hm0 : IMInv x.st x.vi.2.ws := (iminv_iff x.st x.vi.2.ws).mpr (htok.inv1 hwf)
  have hs : TblSame x.vi.2 ((Pend.t1 Y ws1).fin x.vi.2 w) := TblSame.put x.vi.2 (x.vi.2.base + Y) hl' rfl
  refine ⟨⟨fun hwf' => (iminv_iff st' _).mp
      (IMInv.write hm0 hwf hwf' hrdi hcx hv hdec hargs hrun hk hr hother), htok.inv2.ext hwf hx,
      htok.geom.of_same hs, htok.long.ext hwf hx⟩, hsame.trans (TblKeep.of_ws2 hs rfl), T2.acc_same hs htacc⟩

/-- **The second table's clause after a miss's answer is written**, for a call of five to twelve entries. -/
theorem pend_post_t2 {V : Tables2} {G : TblImg} {en : BitVec 32} (x : Args (imT0E V G en)) (t : MachineData) (Y : BitVec 64)
    (ws2 : List (BitVec 64)) (hvok : (imT0E V G en).ok x.st x.img x.vi) (hwf : x.st.WF)
    (hargs : ArgsDec x.st x.args x.As) (hdec : x.st.decodeE t.regs.rdi.toBitVec.toNat = some x.E)
    (hrdi : t.regs.rdi.toBitVec.toNat < 2 ^ 32) (hcx : t.regs.rcx.toBitVec.toNat < satLbr)
    (htacc : TblAcc t.regs.r14.toBitVec x.vi.2) (hpend : PendOK x t x.vi.2 (.t2 Y ws2)) (w : BitVec 64) (st' : Store)
    (hq : instRevRangeWF2 memoNever x.st t.regs.rdi.toBitVec.toNat x.args 0 x.vs.length t.regs.rcx.toBitVec.toNat =
      some (w.toNat, st')) :
    TblOK st' ((Pend.t2 Y ws2).fin x.vi.2 w) ∧ TblKeep G ((Pend.t2 Y ws2).fin x.vi.2 w) ∧
      TblAcc t.regs.r14.toBitVec ((Pend.t2 Y ws2).fin x.vi.2 w) := by
  obtain ⟨-, htok, hsame⟩ := hvok
  obtain ⟨hY, hmiss, h5, h12⟩ := hpend
  have hrun : instRevRangeWF2 memoNever x.st t.regs.rdi.toBitVec.toNat (vsN x).toArray 0 (vsN x).length
      t.regs.rcx.toBitVec.toNat = some (w.toNat, st') := by
    rw [T2.vsN_length]; exact hq
  have hl5 : 5 ≤ (vsN x).length := by rw [T2.vsN_length]; exact h5
  have hl12 : (vsN x).length ≤ 12 := by rw [T2.vsN_length]; exact h12
  have hlen' : (ws2.set (Y.toNat / 8 + 4) w).length = x.vi.2.ws2.length := by rw [List.length_set, hmiss.1]
  have hs : TblSame x.vi.2 ((Pend.t2 Y ws2).fin x.vi.2 w) := TblSame.put x.vi.2 _ rfl hlen'
  have hx : Ext x.st st' := range_ext hwf hdec hargs hq
  refine ⟨⟨htok.inv1.ext hwf hx, fun hwf' => (T2.write2 htok hwf hwf' hrdi hcx (T2.vsN_lt x) hl5 hl12 hdec hargs
      hrun hY hmiss (x.vi.2.base2 + Y + 8#64)).1.2.1 hwf', htok.geom.of_same hs,
      htok.long.ext hwf hx⟩, hsame.trans ⟨hs, T2.keep2 hrdi hcx (T2.vsN_lt x) hl5 hl12 hY hmiss⟩,
    T2.acc_same hs htacc⟩

/-- **The third table's clause after a miss's answer is written**, for a call of 13 to 32 entries at the depth 0. -/
theorem pend_post_t3 {V : Tables2} {G : TblImg} {en : BitVec 32} (x : Args (imT0E V G en)) (t : MachineData) (B Y : BitVec 64)
    (ws3 : List (BitVec 64)) (hvok : (imT0E V G en).ok x.st x.img x.vi) (hwf : x.st.WF)
    (hargs : ArgsDec x.st x.args x.As) (hdec : x.st.decodeE t.regs.rdi.toBitVec.toNat = some x.E)
    (hrdi : t.regs.rdi.toBitVec.toNat < 2 ^ 32)
    (htacc : TblAcc t.regs.r14.toBitVec x.vi.2) (hpend : PendOK x t x.vi.2 (.t3 B Y ws3)) (w : BitVec 64) (st' : Store)
    (hq : instRevRangeWF2 memoNever x.st t.regs.rdi.toBitVec.toNat x.args 0 x.vs.length t.regs.rcx.toBitVec.toNat =
      some (w.toNat, st')) :
    TblOK st' ((Pend.t3 B Y ws3).fin x.vi.2 w) ∧ TblKeep G ((Pend.t3 B Y ws3).fin x.vi.2 w) ∧
      TblAcc t.regs.r14.toBitVec ((Pend.t3 B Y ws3).fin x.vi.2 w) := by
  obtain ⟨-, htok, hsame⟩ := hvok
  obtain ⟨-, hY, hmiss, hT⟩ := hpend
  have hx : Ext x.st st' := range_ext hwf hdec hargs hq
  have hs : TblSame x.vi.2 ((Pend.t3 B Y ws3).fin x.vi.2 w) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨⟨htok.inv1.ext hwf hx, htok.inv2.ext hwf hx, htok.geom.of_same hs,
    T3.write3 x t htok.long hwf hargs hdec hrdi hT hY hmiss hq⟩, hsame.trans (TblKeep.of_ws2 hs rfl), T2.acc_same hs htacc⟩

/-- **The tables' clause after a miss's answer is written**, in the cut file's form. -/
theorem pend_post : pend_post_stmt := by
  intro V G en x t τ hvok hwf hargs hdec hrdi hcx htacc hpend w st' hq
  cases τ with
  | t1 Y ws1 => exact pend_post_t1 x t Y ws1 hvok hwf hargs hdec hrdi hcx htacc hpend w st' hq
  | t2 Y ws2 => exact pend_post_t2 x t Y ws2 hvok hwf hargs hdec hrdi hcx htacc hpend w st' hq
  | t3 B Y ws3 => exact pend_post_t3 x t B Y ws3 hvok hwf hargs hdec hrdi htacc hpend w st' hq

/-- `mmrun` in the cut file's form. -/
theorem r_mmrun : r_mmrun_stmt := fun hgo hk x R ra t τ c => MB.r_mmrun_of pend_post hgo hk x R ra t τ c

/-- `mmplain` in the cut file's form. -/
theorem r_mmplain : r_mmplain_stmt := fun hgo hk x R ra t τ => MB.r_mmplain_of pend_post hgo hk x R ra t τ

end ConLecheX86.F2.Prove.Kept.RangeMF3
