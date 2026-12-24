import ConLecheX86.Hand.Memo.RangeT2MissLem

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.RangeMF3
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Range
open ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo
open ConLecheX86.F2.Prove.Kept.RangeMF3.T2M

namespace MCH

/-- **The table's words unchanged are a miss side's words**: a slot whose words at the key positions before `p` are
the key's (`p ≤ 6`) holds them for the miss side too. -/
theorem miss_of_hit {m : TblImg} {Y : BitVec 64} {K : List Nat} {p : Nat} (h : Hit2 m Y K p) (hp : p ≤ 6) :
    Miss2 m Y K p m.ws2 := by
  obtain ⟨h0, h1, h2, h3, h5, h6⟩ := h
  exact ⟨rfl, fun _ _ => rfl, fun _ => ⟨h0, h1, h2, h3⟩, h5, h6, fun h7 => absurd h7 (by lia)⟩

/-- The hit side with the slot's word 5 equal to the key's word 4. -/
theorem hit5 {m : TblImg} {Y : BitVec 64} {K : List Nat} (h : Hit2 m Y K 4)
    (hw : m.ws2.getD (Y.toNat / 8 + 5) 0 = kv K 4) : Hit2 m Y K 5 := by
  obtain ⟨h0, h1, h2, h3, -, -⟩ := h
  exact ⟨h0, h1, h2, h3, fun _ => hw, fun h6 => absurd h6 (by lia)⟩

/-- The hit side with the slot's word 6 equal to the key's word 5. -/
theorem hit6 {m : TblImg} {Y : BitVec 64} {K : List Nat} (h : Hit2 m Y K 5)
    (hw : m.ws2.getD (Y.toNat / 8 + 6) 0 = kv K 5) : Hit2 m Y K 6 := by
  obtain ⟨h0, h1, h2, h3, h5, -⟩ := h
  exact ⟨h0, h1, h2, h3, fun _ => h5 (Nat.le_refl 5), fun _ => hw⟩

end MCH

variable [XHost]

/-- A read of the assertion, stated as a fact for the steps that follow. -/
theorem wpS_rd {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp}
    {a : BitVec 64} {w : Width} {v : w.type} (h : MemRd (Satisfies P) a w v)
    (k : MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k h

omit [XHost] in
/-- Word `p` of the slot at `Y`. -/
theorem slot_rd {P F : SepProp} {b Y : BitVec 64} {ws : List (BitVec 64)} (c p : Nat) (h : P ⊢ (b ↦₆₄* ws) ∗ F)
    (hY : Y.toNat % 8 = 0) (hc : c = 8 * p) (hl : Y.toNat / 8 + p < ws.length) :
    MemRd (Satisfies P) (b + Y + BitVec.ofNat 64 c) .W64 (ws.getD (Y.toNat / 8 + p) 0#64) := by
  have h1 := MemRd.of_words64_word (o := 0) (w := .W64) h (by decide) hl
  have e : b + BitVec.ofNat 64 (8 * (Y.toNat / 8 + p)) + BitVec.ofNat 64 0 = b + Y + BitVec.ofNat 64 c := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [e] at h1
  simpa using h1

omit [XHost] in
/-- The distance of `-c(%rsi)` from the values' first word. -/
theorem arg_off {A : BitVec 64} {n c i : Nat} (hc : c + 4 * i = 4 * n) (hc0 : 0 < c) (hA : 4 * n ≤ A.toNat) :
    (A - BitVec.ofNat 64 c - (A - BitVec.ofNat 64 (4 * n))).toNat = 4 * i := by
  have := A.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- `-c(%rsi)`, 4 bytes: value `i`, `c = 4 (n - i)`. -/
theorem arg_rd32 {P F : SepProp} {A : BitVec 64} {vs : List (BitVec 32)} (c i : Nat)
    (h : P ⊢ X86WP.Heap.pointsToWords32 (A - BitVec.ofNat 64 (4 * vs.length)) vs ∗ F) (hc : c + 4 * i = 4 * vs.length) (hc0 : 0 < c)
    (hA : 4 * vs.length ≤ A.toNat) :
    MemRd (Satisfies P) (A - BitVec.ofNat 64 c) .W32 (vs.getD i 0#32) := by
  have := X86WP.Heap.MemRd.of_words32_in h (arg_off hc hc0 hA) (by lia) (by lia)
  rwa [show 4 * i / 4 = i by lia] at this

omit [XHost] in
/-- `-c(%rsi)`, 8 bytes: the values `i` and `i + 1`. -/
theorem arg_rd64 {P F : SepProp} {A : BitVec 64} {vs : List (BitVec 32)} (c i : Nat)
    (h : P ⊢ X86WP.Heap.pointsToWords32 (A - BitVec.ofNat 64 (4 * vs.length)) vs ∗ F) (hc : c + 4 * i = 4 * vs.length) (hc0 : 4 < c)
    (hA : 4 * vs.length ≤ A.toNat) :
    MemRd (Satisfies P) (A - BitVec.ofNat 64 c) .W64 (u64At vs i) := by
  have := MemRd.of_words32_in_u64U h (arg_off hc (by lia) hA) (by lia) (by lia)
  rwa [show 4 * i / 4 = i by lia] at this

/-- The access check of the two. -/
theorem arg_acc {A : BitVec 64} {n : Nat} (c i l : Nat) (h : RdOK (A - BitVec.ofNat 64 (4 * n)) (4 * n)) (hc : c + 4 * i = 4 * n)
    (hl : l ≤ c) (hl0 : 0 < l) (hA : 4 * n ≤ A.toNat) : RdOK (A - BitVec.ofNat 64 c) l :=
  RdOK.within h (by rw [arg_off hc (by lia) hA]; lia)

set_option maxHeartbeats 4000000 in
/-- **`kc4`**: the slot's word 5 compared with the key's word 4 (in `r8`); differs → `kcm4`; equal → `kz5` for at
most eight entries, else the key's word 5 loaded into `r8`, to `kc5`. -/
theorem r_kc4 : r_kc4_stmt := by
  intro V G en dm dd k lows hk x R ra t Y
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk7, hY, hr9, hh, hr8⟩ := hpre
  obtain ⟨hdft, ⟨hok, ⟨hvok, htok, hsame⟩, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd16, hrsp16,
    hlimr⟩, ⟨hacc, ⟨hvacc, htacc⟩, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  have hsiv : s.regs.rsi.toBitVec = t.regs.rsi.toBitVec := by rw [hsi]
  have hdxS : s.regs.rdx.toBitVec.toNat = x.vs.length := by rw [hdx]; exact hrdx
  have hracc' : RdOK (s.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) := by
    rw [hsiv]; exact hracc
  have htopS : 4 * x.vs.length ≤ s.regs.rsi.toBitVec.toNat := by rw [hsiv]; exact htop
  have hsiL := s.regs.rsi.toBitVec.isLt
  have h12 : x.vs.length ≤ 12 := hT.2
  have hge := T2.geom_end2 htok.geom
  have hY' := hY
  obtain ⟨hY64, hYlen⟩ := hY'
  have hw2 : WrOK x.vi.2.base2 (8 * x.vi.2.ws2.length) := htacc.2.1
  have hYc : (Y + 40#64).toNat = Y.toNat + 40 := T2.toNat_add_c (by lia)
  have hrc : RdOK (x.vi.2.base2 + Y + 40#64) 8 := RdOK.of_wr (T2.slot_wr hw2 40 (by lia))
  refine wpS_r9 hr9 ?_
  simp only [MemF, Cells, ← words32_eq, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
  rw [← hsiv]
  refine wpS_rd (slot_rd (b := x.vi.2.base2) (Y := Y) (ws := x.vi.2.ws2) 40 5 (by xent) (by lia) rfl (by lia)) (fun hw => ?_)
  xstep 3
  ·
    xcut (.kcm4 Y x.vi.2.ws2)
    · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk7, hY, rfl, MCH.miss_of_hit hh (by lia), hr8⟩
    · simp only [MemF, Cells, ← words32_eq, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
      rw [← hsiv]
      xsep hm
  have heq : x.vi.2.ws2.getD (Y.toNat / 8 + 5) 0#64 = s.regs.r8.toBitVec := by assumption
  xstep 2
  ·
    have hlo : x.vs.length ≤ 8 := ult_false_le (by assumption) hdxS (by lia)
    xcut (.kz5 Y)
    · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hlo, hY, rfl, MCH.hit5 hh (by rw [← hr8]; exact heq)⟩
    · simp only [MemF, Cells, ← words32_eq, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
      rw [← hsiv]
      xsep hm
  have hhi : 8 < x.vs.length := ult_true_lt (by assumption) hdxS (by lia)
  refine wpS_rd (arg_rd32 (A := s.regs.rsi.toBitVec) 36 (x.vs.length - 9) (by xent) (by lia) (by lia) htopS) (fun hv1 => ?_)
  have ha1 := arg_acc 36 (x.vs.length - 9) 4 hracc' (by lia) (by lia) (by lia) htopS
  xstep 3
  ·
    have h9 : x.vs.length = 9 := by rw [← hdxS]; exact rdx_of_eq (by assumption) (by lia)
    xcut (.kc5 Y)
    · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, by lia, hY, rfl, MCH.hit5 hh (by rw [← hr8]; exact heq), ?_⟩
      show BitVec.setWidth 64 (x.vs.getD (x.vs.length - 9) 0#32) = _
      rw [T2.kv_one x t (n := 5) (by lia) (by lia) h12 (by lia), h9]
    · simp only [MemF, Cells, ← words32_eq, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
      rw [← hsiv]
      xsep hm
  have h9 : x.vs.length ≠ 9 := fun h => rdx_ne (by assumption) (by rw [hdxS, h])
  refine wpS_rd (arg_rd64 (A := s.regs.rsi.toBitVec) 40 (x.vs.length - 10) (by xent) (by lia) (by lia) htopS) (fun hv2 => ?_)
  have ha2 := arg_acc 40 (x.vs.length - 10) 8 hracc' (by lia) (by lia) (by lia) htopS
  xrun hk
  xcut (.kc5 Y)
  · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, by lia, hY, rfl, MCH.hit5 hh (by rw [← hr8]; exact heq), ?_⟩
    show u64At x.vs (x.vs.length - 10) = _
    rw [T2.kv_pair x t (n := 5) (by lia) (by lia) h12 (by lia)]
    unfold ConLecheX86.Prove.Store.u64At
    rw [show x.vs.length - 10 + 1 = x.vs.length + 1 - 2 * 5 by lia]
    rfl
  · simp only [MemF, Cells, ← words32_eq, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
    rw [← hsiv]
    xsep hm

set_option maxHeartbeats 4000000 in
/-- **`kc5`**: the slot's word 6 compared with the key's word 5 (in `r8`); differs → `kcm5`; equal → `kz6` for at
most ten entries, else the key's word 6 loaded into `r8`, to `kc6`. -/
theorem r_kc5 : r_kc5_stmt := by
  intro V G en dm dd k lows hk x R ra t Y
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk9, hY, hr9, hh, hr8⟩ := hpre
  obtain ⟨hdft, ⟨hok, ⟨hvok, htok, hsame⟩, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd16, hrsp16,
    hlimr⟩, ⟨hacc, ⟨hvacc, htacc⟩, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  have hsiv : s.regs.rsi.toBitVec = t.regs.rsi.toBitVec := by rw [hsi]
  have hdxS : s.regs.rdx.toBitVec.toNat = x.vs.length := by rw [hdx]; exact hrdx
  have hracc' : RdOK (s.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) := by
    rw [hsiv]; exact hracc
  have htopS : 4 * x.vs.length ≤ s.regs.rsi.toBitVec.toNat := by rw [hsiv]; exact htop
  have hsiL := s.regs.rsi.toBitVec.isLt
  have h12 : x.vs.length ≤ 12 := hT.2
  have hge := T2.geom_end2 htok.geom
  have hY' := hY
  obtain ⟨hY64, hYlen⟩ := hY'
  have hw2 : WrOK x.vi.2.base2 (8 * x.vi.2.ws2.length) := htacc.2.1
  have hYc : (Y + 48#64).toNat = Y.toNat + 48 := T2.toNat_add_c (by lia)
  have hrc : RdOK (x.vi.2.base2 + Y + 48#64) 8 := RdOK.of_wr (T2.slot_wr hw2 48 (by lia))
  refine wpS_r9 hr9 ?_
  simp only [MemF, Cells, ← words32_eq, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
  rw [← hsiv]
  refine wpS_rd (slot_rd (b := x.vi.2.base2) (Y := Y) (ws := x.vi.2.ws2) 48 6 (by xent) (by lia) rfl (by lia)) (fun hw => ?_)
  xstep 3
  ·
    xcut (.kcm5 Y x.vi.2.ws2)
    · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk9, hY, rfl, MCH.miss_of_hit hh (by lia), hr8⟩
    · simp only [MemF, Cells, ← words32_eq, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
      rw [← hsiv]
      xsep hm
  have heq : x.vi.2.ws2.getD (Y.toNat / 8 + 6) 0#64 = s.regs.r8.toBitVec := by assumption
  xstep 2
  ·
    have hlo : x.vs.length ≤ 10 := ult_false_le (by assumption) hdxS (by lia)
    xcut (.kz6 Y)
    · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hlo, hY, rfl, MCH.hit6 hh (by rw [← hr8]; exact heq)⟩
    · simp only [MemF, Cells, ← words32_eq, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
      rw [← hsiv]
      xsep hm
  have hhi : 10 < x.vs.length := ult_true_lt (by assumption) hdxS (by lia)
  refine wpS_rd (arg_rd32 (A := s.regs.rsi.toBitVec) 44 (x.vs.length - 11) (by xent) (by lia) (by lia) htopS) (fun hv1 => ?_)
  have ha1 := arg_acc 44 (x.vs.length - 11) 4 hracc' (by lia) (by lia) (by lia) htopS
  xstep 3
  ·
    have h9 : x.vs.length = 11 := by rw [← hdxS]; exact rdx_of_eq (by assumption) (by lia)
    xcut (.kc6 Y)
    · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, by lia, hY, rfl, MCH.hit6 hh (by rw [← hr8]; exact heq), ?_⟩
      show BitVec.setWidth 64 (x.vs.getD (x.vs.length - 11) 0#32) = _
      rw [T2.kv_one x t (n := 6) (by lia) (by lia) h12 (by lia), h9]
    · simp only [MemF, Cells, ← words32_eq, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
      rw [← hsiv]
      xsep hm
  have h9 : x.vs.length ≠ 11 := fun h => rdx_ne (by assumption) (by rw [hdxS, h])
  refine wpS_rd (arg_rd64 (A := s.regs.rsi.toBitVec) 48 (x.vs.length - 12) (by xent) (by lia) (by lia) htopS) (fun hv2 => ?_)
  have ha2 := arg_acc 48 (x.vs.length - 12) 8 hracc' (by lia) (by lia) (by lia) htopS
  xrun hk
  xcut (.kc6 Y)
  · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, by lia, hY, rfl, MCH.hit6 hh (by rw [← hr8]; exact heq), ?_⟩
    show u64At x.vs (x.vs.length - 12) = _
    rw [T2.kv_pair x t (n := 6) (by lia) (by lia) h12 (by lia)]
    unfold ConLecheX86.Prove.Store.u64At
    rw [show x.vs.length - 12 + 1 = x.vs.length + 1 - 2 * 6 by lia]
    rfl
  · simp only [MemF, Cells, ← words32_eq, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
    rw [← hsiv]
    xsep hm

set_option maxHeartbeats 4000000 in
/-- **`kc6`**: the slot's word 7 compared with the key's word 6 (in `r8`); differs → `kcm6`; equal → the hit: the
slot's word 4 is returned, the store, the images and the cells unchanged. -/
theorem r_kc6 : r_kc6_stmt := by
  intro V G en dm dd k lows hk x R ra t Y
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk11, hY, hr9, hh, hr8⟩ := hpre
  obtain ⟨hdft, ⟨hok, ⟨hvok, htok, hsame⟩, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd16, hrsp16,
    hlimr⟩, ⟨hacc, ⟨hvacc, htacc⟩, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  have hge := T2.geom_end2 htok.geom
  have hY' := hY
  obtain ⟨hY64, hYlen⟩ := hY'
  have hw2 : WrOK x.vi.2.base2 (8 * x.vi.2.ws2.length) := htacc.2.1
  have hY32 : (Y + 32#64).toNat = Y.toNat + 32 := T2.toNat_add_c (by lia)
  have hY56 : (Y + 56#64).toNat = Y.toNat + 56 := T2.toNat_add_c (by lia)
  have hr32 : RdOK (x.vi.2.base2 + Y + 32#64) 8 := RdOK.of_wr (T2.slot_wr hw2 32 (by lia))
  have hr56 : RdOK (x.vi.2.base2 + Y + 56#64) 8 := RdOK.of_wr (T2.slot_wr hw2 56 (by lia))
  have hrR : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hrS
  have i32 : (Y.toNat + 32) / 8 = Y.toNat / 8 + 4 := by lia
  have i56 : (Y.toNat + 56) / 8 = Y.toNat / 8 + 7 := by lia
  refine wpS_r9 hr9 ?_
  simp only [MemF, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
  xrun hk
  ·
    xcut (.kcm6 Y x.vi.2.ws2)
    · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk11, hY, rfl,
        MCH.miss_of_hit hh (by lia), hr8⟩
    · simp only [MemF, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
      xsep hm
  ·
    rename_i h7
    xend
    have e32 : (Y.toNat + 32) % 8 = 0 := by lia
    have e56 : (Y.toNat + 56) % 8 = 0 := by lia
    rw [e56, i56, Nat.mul_zero, BitVec.ushiftRight_zero, T2.getD0, hr8] at h7
    have hres := T2.hit_res x t htok hok.wf hrdi hsat hT hY hh h7
    obtain ⟨hbx, hbp, h12', h13, h14, h15⟩ := id hsaved
    refine rng_retN x.st x.img x.vi x.top0 x.k0 x.gen x.ws x.c0 hdd ?_ hdf hsaved hkept
      ⟨?_, hok, ⟨hvok, htok, hsame⟩, ⟨hvacc, htacc⟩, Grow2.refl _, hlen, TabOutN.same _ _ _ _⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _
      rw [hsp]
    · rw [hres, e32, i32, Nat.mul_zero, BitVec.ushiftRight_zero]
      rfl
    · rw [← hsp, ← h14, ← h15, T2.cells_vi]
      simp only [tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
      xsep hm

/-! The types are the cut file's statements. -/
example : r_kc4_stmt := r_kc4
example : r_kc5_stmt := r_kc5
example : r_kc6_stmt := r_kc6

end ConLecheX86.F2.Prove.Kept.RangeMF3
