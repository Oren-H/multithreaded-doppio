import ConLecheX86.Hand.Memo.RangeLong

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.RangeMF3.T3
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Range
open ConLecheX86.Prove.Walk (memo_bump memo_wrap clearStamps length_clearStamps StampsLe aWords)
open ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo
open ConLecheX86.F2.Prove.Kept.RangeMF3.T2

/-- A pair of entries as the loads read it is the key's pair. -/
theorem pair_u64 {V : Tables2} (x : Args V) (j : Nat) : (u64At x.vs j).toNat = pairAt (vsN x) j := by
  unfold u64At pairAt
  rw [vsN_getD, vsN_getD]
  exact pair_toNat _ _

/-- **A slot with the call's key words** has the key of the call's kind. -/
theorem key3_slot {V : Tables2} (x : Args V) (t : MachineData) {ws : List (BitVec 64)} {q : Nat}
    (h32 : x.vs.length ≤ 32) (he : t.regs.rdi.toBitVec.toNat < 2 ^ 32) (hk : Key3 x t ws (18 * q) 0) :
    slotKey ws longW (longPos x.vs.length) q = longKey t.regs.rdi.toBitVec.toNat (vsN x) := by
  obtain ⟨h0, h2, hp⟩ := hk
  unfold slotKey longPos longKey
  rw [vsN_length]
  simp only [List.map_cons, List.map_map, longW, Nat.add_zero]
  rw [h0, h2, pair_u64]
  congr 1
  · unfold key30
    rw [BitVec.toNat_ofNat]
    lia
  · congr 1
    apply List.map_congr_left
    intro a ha
    rw [List.mem_range] at ha
    simp only [Function.comp]
    have hn : longN x.vs.length ≤ 15 := by unfold longN; lia
    have := hp (longN x.vs.length - a) (by lia) (by lia)
    rw [show 18 * q + (18 - longN x.vs.length + a) = 18 * q + 18 - (longN x.vs.length - a) by lia, this, pair_u64]

/-- The call's key in its kind. -/
theorem key3_of {V : Tables2} (x : Args V) (t : MachineData) {ws : List (BitVec 64)} {q : Nat}
    (hT : ThreeK x t) (he : t.regs.rdi.toBitVec.toNat < 2 ^ 32) (hk : Key3 x t ws (18 * q) 0) :
    longKeyOf (vsN x).length ⟨t.regs.rdi.toBitVec.toNat, 0, vsN x⟩ = some (slotKey ws longW (longPos (vsN x).length) q) := by
  obtain ⟨h13, h32, -⟩ := hT
  rw [vsN_length, key3_slot x t h32 he hk]
  unfold longKeyOf
  exact if_pos ⟨he, rfl, vsN_lt x, vsN_length x, h13, h32⟩

variable [XHost]

/-- **A hit in the third table**: a slot with the call's key words holds the memo-free answer in its word 1, the store unchanged. -/
theorem hit3 {V : Tables2} {G : TblImg} {en : BitVec 32} (x : Args (imT0E V G en)) (t : MachineData) {Y : BitVec 64}
    (htok : TblOK x.st x.vi.2) (hwf : x.st.WF) (hrdi : t.regs.rdi.toBitVec.toNat < 2 ^ 32) (hT : ThreeK x t) (hY : SlotIn3 Y)
    (hk : Key3 x t x.vi.2.ws3 (Y.toNat / 8) 0) :
    instRevRangeWF2 memoNever x.st t.regs.rdi.toBitVec.toNat x.args 0 x.vs.length t.regs.rcx.toBitVec.toNat =
      some ((x.vi.2.ws3.getD (Y.toNat / 8 + 1) 0).toNat, x.st) := by
  have hY1 := hY.1
  have hq : Y.toNat / 8 = 18 * (Y.toNat / 144) := by lia
  rw [hq] at hk ⊢
  have hh := htok.long.2.hit hwf (c := ⟨t.regs.rdi.toBitVec.toNat, 0, vsN x⟩) (i := Y.toNat / 144) (key3_of x t hT hrdi hk)
  have := hh.2
  simp only [vsN_length] at this
  rw [hT.2.2]
  exact this

/-- **A miss's table keeps the clause** once the answer stands in word 1 of the slot. -/
theorem write3 {V : Tables2} {G : TblImg} {en : BitVec 32} (x : Args (imT0E V G en)) (t : MachineData) {Y w : BitVec 64} {st' : Store}
    {ws : List (BitVec 64)} (hm : LongOK x.st x.vi.2.ws3) (hwf : x.st.WF)
    (hargs : ArgsDec x.st x.args x.As) (hdec : x.st.decodeE t.regs.rdi.toBitVec.toNat = some x.E)
    (hrdi : t.regs.rdi.toBitVec.toNat < 2 ^ 32) (hT : ThreeK x t) (hY : SlotIn3 Y) (hmiss : Miss3 x t x.vi.2 Y 0 ws)
    (hq : instRevRangeWF2 memoNever x.st t.regs.rdi.toBitVec.toNat x.args 0 x.vs.length t.regs.rcx.toBitVec.toNat =
      some (w.toNat, st')) : LongOK st' (ws.set (Y.toNat / 8 + 1) w) := by
  obtain ⟨hl, hout, hkey⟩ := hmiss
  obtain ⟨hY1, hY2⟩ := hY
  have hlen := hm.len
  refine ⟨by rw [List.length_set, hl]; exact hm.1, fun kk hwf' => ?_⟩
  have ho : Y.toNat / 8 = 18 * (Y.toNat / 144) := by lia
  have hx : Ext x.st st' := range_ext hwf hdec hargs hq
  have hget : ∀ n, (ws.set (Y.toNat / 8 + 1) w).getD n 0 = if Y.toNat / 8 + 1 = n then w else ws.getD n 0 := by
    intro n
    rw [InstMemo.getD_set_eq]
    by_cases h : Y.toNat / 8 + 1 = n
    · rw [if_pos ⟨h, by lia⟩, if_pos h]
    · rw [if_neg (fun h' => h h'.1), if_neg h]
  have hkey' : Key3 x t (ws.set (Y.toNat / 8 + 1) w) (18 * (Y.toNat / 144)) 0 := by
    rw [← ho]
    refine ⟨by rw [hget, if_neg (by lia)]; exact hkey.1, by rw [hget, if_neg (by lia)]; exact hkey.2.1, ?_⟩
    intro j h1 h2
    have hn : longN x.vs.length ≤ 15 := by have := hT.2.1; unfold longN; lia
    rw [hget, if_neg (by lia)]
    exact hkey.2.2 j h1 h2
  refine LongInv.write (i := Y.toNat / 144) (r := w.toNat) (c := ⟨t.regs.rdi.toBitVec.toNat, 0, vsN x⟩) hm.2 hwf hx
    (key3_of x t hT hrdi hkey') ?_ ?_ ?_ kk hwf'
  · rw [hT.2.2] at hq
    have hrun : instRevRangeWF2 memoNever x.st t.regs.rdi.toBitVec.toNat (vsN x).toArray 0 (vsN x).length 0 =
        some (w.toNat, st') := by
      rw [vsN_length]; exact hq
    exact ⟨⟨x.E, x.As, decodeE_ext hx hdec, hargs.ext hx⟩, range_rewalk hwf hdec hargs hrun hwf' (Ext.refl _)⟩
  · show ((ws.set (Y.toNat / 8 + 1) w).getD (18 * (Y.toNat / 144) + 1) 0).toNat = w.toNat
    rw [← ho, hget, if_pos rfl]
  · intro n hn
    rw [hget, if_neg (by simp only [longW] at hn; lia)]
    exact hout n (by simp only [longW] at hn; lia)

end ConLecheX86.F2.Prove.Kept.RangeMF3.T3
