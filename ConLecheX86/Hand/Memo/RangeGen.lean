import ConLecheX86.Hand.Memo.RangeBound
import ConLecheX86.F2.Prove.Walk.DoorCall

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.RangeMF3
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Range
open ConLecheX86.Prove.Walk (memo_bump memo_wrap clearStamps length_clearStamps StampsLe aWords)
open ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumCellsW NumOut rangeWC numW wnWords oWn oldW)

variable [XHost]

omit [XHost] in
/-- The grant below the pushed `rbp`: the word of `r13`, a pad word, the rest. -/
theorem grant_gen (r : BitVec 64) {dd : Nat} (h : 32 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - 8#64 - BitVec.ofNat 64 (dd - 16)) (dd - 16) =
      memRegion (r - 16#64) 8 ∗ memRegion (r - 16#64 - BitVec.ofNat 64 (dd - 24)) (dd - 24) := by
  rw [region_top_split (r := r - 8#64) (d := dd - 16) (n := 8) (by lia) (by lia), show r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show dd - 16 - 8 = dd - 24 by lia]

/-- The older walk's ghost values: the call's own with the count of its values. -/
def gArgsO {V : Tables2} {G : TblImg} {en : BitVec 32} (x : Args (imT0E V G en)) (t : MachineData) : GoMArgs V := gArgsI x t x.gen x.ws true x.c0

/-- **The way to the older walk, from the state behind `movl $1, 3644(%r14)`**: 24 bytes below the entry the two calls stand; `m` is the tables' image. -/
theorem gen_call {V : Tables2} {G : TblImg} {en : BitVec 32} {dm dd : Nat} {lows : Gh} (hold : Pin.MeetsPin oldW 16 (Kraken.Labels.label! "inst_rev_n_old"))
    (hgo : (goMC V dm true (dd - 32)).Meets (dd - 32) (Kraken.Labels.label! "inst_rev_go_m")) {x : Args (imT0E V G en)} {t s : MachineData} {R : SepProp} {ra : Int64}
    {aw : Width} {tgt1 tgt2 : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop} {P F : SepProp}
    (htgt1 : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt1 { s with dmem := m } pr (Kraken.Labels.label! "inst_rev_n_old").toBitVec)
    (htgt2 : ∀ (s2 : MachineData) (m : DataMem), True → ∀ pr, @TargetIs _ (.mk aw) tgt2 { s2 with dmem := m } pr (Kraken.Labels.label! "inst_rev_go_m").toBitVec)
    (hF : FactsN (imT0E V G en) dm dd lows x t) (hL : Live x t) (hlook : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat + 4096) (hcx : t.regs.rcx.toBitVec.toNat < satLbr)
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64) (hdi : s.regs.rdi = t.regs.rdi) (hbp : s.regs.rbp = t.regs.rcx) (hrcx : s.regs.rcx = t.regs.rdx)
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hkept : Kept t s)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗
      ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi.1 ∗ WalkCellsM s.regs.r14.toBitVec (gArgsO x t).toGoArgs x.gen x.ws x.c0) ∗
        NumCellsW s.regs.r14.toBitVec lows.nst 1#32 ∗ (F ∗ R)))
    (hEx : ∀ (a' : Int64) (s' : MachineData), (rangeWC (imT0E V G en) dm dd lows.lows en).Outcome dd (lows.args x) R ra t ⟨s', a'⟩ → Ex a' s')
    (hret : ∀ (s' : MachineData) (r13 : UInt64) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32) (ws' : List (BitVec 64)) (c' : BitVec 64),
      instRevRangeWF2 memoNever x.st t.regs.rdi.toBitVec.toNat x.args 0 x.vs.length t.regs.rcx.toBitVec.toNat = some (s'.regs.rax.toBitVec.toNat, st') →
      Ext x.st st' → StoreImgOK2 st' img' → V.ok st' img' vi' → V.acc t.regs.r14.toBitVec vi' → Grow2 x.img img' → ws'.length = aWords → StampsLe gen' ws' →
      NumOut en lows.lows (lows.args x) t.regs.rdi.toBitVec.toNat st' { lows.nst with old := lows.nst.num } →
      wpS rest Q Ex (Door.afterDoor s s' r13)
        (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗
          ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img' ∗ V.cells s.regs.r14.toBitVec vi' ∗ WalkCellsM s.regs.r14.toBitVec (gArgsO x t).toGoArgs gen' ws' c') ∗
            NumCells s.regs.r14.toBitVec { lows.nst with old := lows.nst.num } ∗ (F ∗ R))))) :
    wpS (.instr (.regular aw .W64 (.call tgt1)) :: .instr (.regular aw .W64 (.call tgt2)) :: rest) Q Ex s (Satisfies P) := by
  obtain ⟨hdft, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, ⟨hsl, hnin, hngeo, hnw, hsh⟩, hlim48, hdd32, hrsp32, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hk0, hcut⟩ := hL
  have hroom := hlimr hlook
  obtain ⟨hvok1, htok, hsame⟩ := id hvok
  obtain ⟨hvacc1, htacc⟩ := id hvacc
  have hr' : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 32 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine Door.door_call (g := gArgsO x t) (nst := lows.nst) (D := dd - 24) (F := F ∗ R) hold hgo htgt1 htgt2 (by lia) (by lia) (by lia) hmem
    (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf hlen hwb hsl hnin.2.1.num (by rw [hrcx]; exact hrdx) (by rw [hbp]; unfold satLbr at hcx; lia) ?_
    (by rw [h14, h15]; exact hacc) (by rw [h14]; exact hvacc1) hwacc hracc ?_ ?_ ?_
  · intro r gen ws e1 e2 e3 h13 hl hsl' hm
    refine ⟨hok, hvok1, hargs, Nat.le_refl _, fun _ => ⟨Nat.pos_of_ne_zero hk0, Or.inr rfl⟩, fun _ => by rw [e2], htop, by rw [e1, hdi]; exact hrdi,
      by rw [e1, hdi]; exact hdec, by rw [e2, hbp]; exact hcx, by rw [e1, e2, hdi, hbp]; exact hcut, hl, hwb, fun _ => rfl, fun _ => hm, hsl', by show 48 + dm ≤ x.lim.toNat; lia, ?_, fun _ => h13,
      RestOK.none _ _ _ _⟩
    intro hle
    rw [e3, hr'] at hle ⊢
    replace hle : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat - 32 := hle
    have := hlimr (by lia)
    show t.regs.rsp.toBitVec.toNat - 32 + 48 + dm ≤ dd - 32 + x.lim.toNat
    lia
  · rw [show dd - 24 - 8 = dd - 32 by lia, hsp]
    exact stk_call32 hstk (by lia) hdd (Nat.le_refl _)
  · intro a' s' ha h14' h15' hdf' hm'
    subst ha
    exact hEx _ _ (rng_exhW (h14'.trans h14) (h15'.trans h15) hdf' Kept.intro (any_absorb hm'))
  · intro s' r13 st' img' vi' gen' ws' c' hrun hok' hvok' hva' hgr hwl' hsl'
    rw [hdi, hbp] at hrun
    have hq := range_go x.size_args hk0 hcut hcx hrun
    exact hret s' r13 st' img' vi' gen' ws' c' hq (range_ext hok.wf hdec hargs hq) hok' hvok' (by rw [← h14]; exact hva') hgr hwl' hsl' (Or.inr (Or.inl rfl))

set_option maxHeartbeats 4000000 in
/-- The region `gen`: the older walk, the return. -/
theorem r_gen : r_gen_stmt := by
  intro V G en dm dd k lows hold hgo hk x R ra t
  xenter hk
  obtain ⟨⟨⟨hsp, hdi, hbp, hbx, h12, h13, h14, h15, hdf, hkept⟩, hrsi, hdx, -⟩, hF, ⟨hL, hlook⟩, hcx⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, ⟨hsl, hnin, hngeo, hnw, hsh⟩, hlim48, hdd32, hrsp32, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hvok1, htok, hsame⟩ := id hvok
  obtain ⟨hvacc1, htacc⟩ := id hvacc
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  have hS : WrOK s.regs.r14.toBitVec 4096 := hacc'.1
  have hroom := hlimr hlook
  have hdxS : s.regs.rdx.toBitVec.toNat = x.vs.length := by rw [hdx]; exact hrdx
  have hdxv : s.regs.rdx.toBitVec = BitVec.ofNat 64 x.vs.length := by rw [hdx]; exact rdx_eq hrdx
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    rw [hsp, sub8_8]; exact hstk.wr hdd (j := 16) (by lia) (by lia)
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by rw [hsp, BitVec.sub_add_cancel]
  simp only [CallMemE, frameN, NumCells, Cells]
  rw [← h14, grant_gen _ (by lia) hdd]
  xrun hk
  refine gen_call (lows := lows) (x := x) (R := R) (ra := ra) (t := t)
    (F := ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.rbp.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗ tblCellsE s.regs.r14.toBitVec x.vi.2 en ∗ lowCells t.regs.rsi.toBitVec lows.lows x.vs)
    hold hgo (by xtgt) (fun _ => by xtgt) hF hL hlook hcx (by show s.regs.rsp.toBitVec - 16#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdi hbp hdx h14 h15 hdf hkept ?_
    (fun _ _ h => Runs.done (Or.inl h)) ?_
  · simp only [gArgsO, gArgsI, WalkCellsM, WalkCells, StateCells, NumCellsW]
    rw [hrsi, hdxv]
    xent
  · intro s' r13 st' img' vi' gen' ws' c' hq hx hok' hvok' hva' hgr hwl' hsl' hout
    simp only [gArgsO, gArgsI, WalkCellsM, WalkCells, StateCells, NumCells]
    have hrR : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := by rw [← ht]; exact hrS
    have hrP : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hstk.rd hdd (j := 8) (by lia) (by lia)
    have hrQ : RdOK (s.regs.rsp.toBitVec - 8#64) 8 := by rw [hsp, sub8_8]; exact hstk.rd hdd (j := 16) (by lia) (by lia)
    xrun hk
    xend
    refine rangeWC_ret st' img' ((vi', x.vi.2) : V.Img × TblImg) t.regs.rsi.toBitVec (BitVec.ofNat 64 x.vs.length) gen' ws' c'
      { lows.nst with old := lows.nst.num } hdd ?_ rfl ⟨hbx, rfl, h12, h13, h14, h15⟩ hkept
      ⟨hq, hok', ⟨hvok', htok.ext hok.wf hx, hsame⟩, ⟨hva', htacc⟩, hgr, hwl', hsl', hout⟩ ?_
    · show s.regs.rsp.toBitVec + 16#64 = _
      rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · rw [ht, grant3' _ (by lia) hdd, grant_gen _ (by lia) hdd, ← h14, ← h15, imT0_cells]
      simp only [Cells, NumCells]
      xsep hm

set_option maxHeartbeats 4000000 in
/-- The region `genm`: behind a miss, the older walk, the answer into the slot named by `S + 3584`, the return. -/
theorem r_genm_of (hpp : pend_post_stmt) : r_genm_stmt := by
  intro V G en dm dd k lows hold hgo hk x R ra t τ
  xenter hk
  obtain ⟨⟨⟨hsp, hdi, hbp, hbx, h12, h13, h14, h15, hdf, hkept⟩, hrsi, hdx, -⟩, hF, ⟨hL, hlook⟩, hcx, hk32, hpend⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, ⟨hsl, hnin, hngeo, hnw, hsh⟩, hlim48, hdd32, hrsp32, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hvok1, htok, hsame⟩ := id hvok
  obtain ⟨hvacc1, htacc⟩ := id hvacc
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  have hS : WrOK s.regs.r14.toBitVec 4096 := hacc'.1
  have hroom := hlimr hlook
  have hdxS : s.regs.rdx.toBitVec.toNat = x.vs.length := by rw [hdx]; exact hrdx
  have hdxv : s.regs.rdx.toBitVec = BitVec.ofNat 64 x.vs.length := by rw [hdx]; exact rdx_eq hrdx
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    rw [hsp, sub8_8]; exact hstk.wr hdd (j := 16) (by lia) (by lia)
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by rw [hsp, BitVec.sub_add_cancel]
  simp only [CallMemE, frameN, NumCells, Cells]
  rw [← h14, grant_gen _ (by lia) hdd]
  xrun hk
  refine gen_call (lows := lows) (x := x) (R := R) (ra := ra) (t := t)
    (F := ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.rbp.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗ tblCellsE s.regs.r14.toBitVec (τ.run x.vi.2) en ∗ lowCells t.regs.rsi.toBitVec lows.lows x.vs)
    hold hgo (by xtgt) (fun _ => by xtgt) hF hL hlook hcx (by show s.regs.rsp.toBitVec - 16#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdi hbp hdx h14 h15 hdf hkept ?_
    (fun _ _ h => Runs.done (Or.inl h)) ?_
  · simp only [gArgsO, gArgsI, WalkCellsM, WalkCells, StateCells, NumCellsW]
    rw [hrsi, hdxv]
    xent
  · intro s' r13 st' img' vi' gen' ws' c' hq hx hok' hvok' hva' hgr hwl' hsl' hout
    simp only [gArgsO, gArgsI, WalkCellsM, WalkCells, StateCells]
    have hrR : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := by rw [← ht]; exact hrS
    have hrP : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hstk.rd hdd (j := 8) (by lia) (by lia)
    have hrQ : RdOK (s.regs.rsp.toBitVec - 8#64) 8 := by rw [hsp, sub8_8]; exact hstk.rd hdd (j := 16) (by lia) (by lia)
    have hrd3584 : RdOK (s.regs.r14.toBitVec + 3584#64) 8 := RdOK.of_wr (hS.sub 3584 8 (by lia))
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
      simp only [NumCells, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.run, Pend.img, Pend.P]
      xrun hk
      xend
      refine rangeWC_ret st' img' ((vi', Pend.fin x.vi.2 s'.regs.rax.toBitVec (.t1 Y ws1)) : V.Img × TblImg)
        t.regs.rsi.toBitVec (BitVec.ofNat 64 x.vs.length) gen' ws' c' { lows.nst with old := lows.nst.num } hdd ?_ rfl
        ⟨hbx, rfl, h12, h13, h14, h15⟩ hkept ⟨hq, hok', ⟨hvok', htok', hsame'⟩, ⟨hva', htacc'⟩, hgr, hwl', hsl', hout⟩ ?_
      · show s.regs.rsp.toBitVec + 16#64 = _
        rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · rw [ht, grant3' _ (by lia) hdd, grant_gen _ (by lia) hdd, ← h14, ← h15, imT0_cells]
        simp only [Cells, NumCells, StoreCells2, HotCellsApp2, HotCells, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.fin]
        simp only [NumCells, StoreCells2, HotCellsApp2, HotCells, hY24, hi3, e24,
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
      simp only [NumCells, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.run, Pend.img, Pend.P, MB.slot2_assoc]
      xrun hk
      xend
      refine rangeWC_ret st' img' ((vi', Pend.fin x.vi.2 s'.regs.rax.toBitVec (.t2 Y ws2)) : V.Img × TblImg)
        t.regs.rsi.toBitVec (BitVec.ofNat 64 x.vs.length) gen' ws' c' { lows.nst with old := lows.nst.num } hdd ?_ rfl
        ⟨hbx, rfl, h12, h13, h14, h15⟩ hkept ⟨hq, hok', ⟨hvok', htok', hsame'⟩, ⟨hva', htacc'⟩, hgr, hwl', hsl', hout⟩ ?_
      · show s.regs.rsp.toBitVec + 16#64 = _
        rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · rw [ht, grant3' _ (by lia) hdd, grant_gen _ (by lia) hdd, ← h14, ← h15, imT0_cells]
        simp only [Cells, NumCells, StoreCells2, HotCellsApp2, HotCells, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.fin,
          MB.slot2_assoc]
        simp only [NumCells, StoreCells2, HotCellsApp2, HotCells, hY32, hi4, e32,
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
      simp only [NumCells, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.run, Pend.img, Pend.P]
      rw [hB']
      xrun hk
      xend
      refine rangeWC_ret st' img' ((vi', Pend.fin x.vi.2 s'.regs.rax.toBitVec (.t3 B Y ws3)) : V.Img × TblImg)
        t.regs.rsi.toBitVec (BitVec.ofNat 64 x.vs.length) gen' ws' c' { lows.nst with old := lows.nst.num } hdd ?_ rfl
        ⟨hbx, rfl, h12, h13, h14, h15⟩ hkept ⟨hq, hok', ⟨hvok', htok', hsame'⟩, ⟨hva', htacc'⟩, hgr, hwl', hsl', hout⟩ ?_
      · show s.regs.rsp.toBitVec + 16#64 = _
        rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · rw [ht, grant3' _ (by lia) hdd, grant_gen _ (by lia) hdd, ← h14, ← h15, imT0_cells]
        simp only [Cells, NumCells, StoreCells2, HotCellsApp2, HotCells, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.fin]
        rw [hB']
        simp only [NumCells, StoreCells2, HotCellsApp2, HotCells, hY8, hi1, e8',
          putW_W64] at hm
        xsep hm

end ConLecheX86.F2.Prove.Kept.RangeMF3
