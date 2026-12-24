import ConLecheX86.Hand.Memo.Inst1Cuts
import ConLecheX86.Hand.Memo.RangeBound
import ConLecheX86.F2.Prove.Walk.DoorCall
import ConLecheX86.F2.Prove.Walk.WnShare

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.Inst1MF3
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open ConLecheX86.F2.Prove.Walk.Wn (NInvQ_none Bnd NumSt NumK NumOK NumCells NInv NFresh numW numW_toNat keyN keyN_again Fits oWn wnWords goWC goDC clearC NArgs)
open ConLecheX86.Hand.Kept.WkTab (doorT doorCells doorCellsE door_open door_shut)
open ConLecheX86.F2.Prove.Walk.Inst1M (Args inst1C inst1C_pre Facts Live Regs)

variable [XHost]

omit [XHost] in
/-- **What `inst1_m` asks before the numbered walk**: the root's range is at most the depth and one, and the value's range is 0. -/
theorem one_fits {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {e v : Handle} {E Ev : Expr} (he : st.decodeE e = some E) (hv : st.decodeE v = some Ev)
    {d w : BitVec 64} (hd : d.toNat < 65534) (hc : lbrCut st e d.toNat = false) (hw : w.toNat = v) 
    (h1 : (1#64).ult (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (img.us.getD e 0#32 >>> 16))) - d) = false)
    (h2 : BitVec.setWidth 16 (img.us.getD w.toNat 0#32 >>> 16) = 0#16) :
    E.looseBVarsBounded (d.toNat + 1) = true ∧ lbrCut st v 0 = true := by
  have hrg := RangeMF3.range_lbr hok he
  have habove := RangeMF3.lbr_above (by unfold satLbr; lia) hc
  have hname : st.lbr e ≤ d.toNat + 1 := by
    rw [← hrg] at habove ⊢
    generalize BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (img.us.getD e 0#32 >>> 16))) = rg at h1 habove ⊢
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_sub, BitVec.toNat_ofNat] at h1
    have := rg.isLt; have := d.isLt
    lia
  refine ⟨(RangeMF3.bounded_lbr hok.wf he (by unfold satLbr; lia)).mpr hname, ?_⟩
  have h3 := RangeMF3.range_lbr hok hv
  rw [hw] at h2
  rw [h2] at h3
  have h4 : st.lbr v = 0 := h3.symm
  simp only [lbrCut, h4]; decide

omit [XHost] in
/-- The grant below the pushed words: a pad word and the rest. -/
theorem grant_pad (r : BitVec 64) {dd : Nat} (h : 32 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - 16#64 - BitVec.ofNat 64 (dd - 16)) (dd - 16) = memRegion (r - 24#64) 8 ∗ memRegion (r - 24#64 - BitVec.ofNat 64 (dd - 24)) (dd - 24) := by
  rw [region_top_split (r := r - 16#64) (d := dd - 16) (n := 8) (by lia) (by lia), show r - 16#64 - BitVec.ofNat 64 8 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show dd - 16 - 8 = dd - 24 by lia]

set_option maxHeartbeats 4000000 in
/-- The region `obs`: the key written into the slot, the slot into `S + 3584`, the number stepped (`inst_rev_n_clear` at
the carry), to `run`. -/
theorem r_obs {V : Tables2} {g : TblImg} {dm dd : Nat} (hclr : clearC.Meets 16 (Kraken.Labels.label! "wk_clear")) {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Kept.Inst1CodeF3.code_inst1_m k) (x : Args (imT V g)) (R : SepProp)
    (ra : Int64) (t : MachineData) (Y : BitVec 64) :
    (cuts V g dm dd x R ra t).Region ((inst1C (imT V g) dm dd).Outcome dd x R ra t) (.obs Y) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hsaved, hdf, hkept⟩, hF, hL, hcx, ⟨hY32, hYlen⟩, hr9, hr10, hr11⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hrdi, hdec, hrsi, hvd, hlen, hwb, hsl, hlim48, hdd32, hrsp32, hS, hlimr⟩,
    ⟨hacc, hvacc, hwacc⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hvok1, htok, hsame⟩ := id hvok
  obtain ⟨hvacc1, htacc⟩ := id hvacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := (hacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  have htacc' : WrOK x.vi.snd.base (8 * x.vi.snd.ws.length) := htacc.1
  have hnacc : ConLecheX86.F2.Prove.Walk.Wn.NumAcc s.regs.r14.toBitVec := by rw [h14]; exact htacc.num
  have hgend := geom_end1 htok.geom
  have hN16 : x.vi.snd.num.1.num < 2 ^ 16 := x.vi.snd.num.2.num
  have hNw := numW_toNat hN16
  have hY8 : (Y + 8#64).toNat = Y.toNat + 8 := toNat_add_c (by lia)
  have hY16 : (Y + 16#64).toNat = Y.toNat + 16 := toNat_add_c (by lia)
  have hi1 : (Y.toNat + 8) / 8 = Y.toNat / 8 + 1 := by lia
  have hi2 : (Y.toNat + 16) / 8 = Y.toNat / 8 + 2 := by lia
  have hw0 : WrOK (x.vi.snd.base + Y) 8 := slot_wr0 htacc' (by lia)
  have hw8 : WrOK (x.vi.snd.base + Y + 8#64) 8 := slot_wr htacc' 8 (by lia)
  have hw16 : WrOK (x.vi.snd.base + Y + 16#64) 8 := slot_wr htacc' 16 (by lia)
  refine wpS_regs3 hr9 hr10 hr11 ?_
  rw [Inst1M.grant3 _ (by lia) hdd, Inst1M.sub8_8, Inst1M.grant3 (s.regs.rsp.toBitVec - 16#64) (dd := dd - 16) (by lia) (by lia),
    Inst1M.sub16_8, Inst1M.sub24_8, show dd - 16 - 16 = dd - 32 by lia]
  simp only [tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, NumCells, Inst1M.Cells, StoreCells2, HotCellsApp2, HotCells]
  obtain ⟨T, hT⟩ : ∃ T : SepProp, T = ((s.regs.r14.toBitVec + oWn) ↦₆₄* x.vi.snd.num.1.wn) := ⟨_, rfl⟩
  rw [← hT]
  have hlookOf : s.regs.rsp.toBitVec.ult x.lim = false → x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := fun h => by
    simp only [BitVec.ult, decide_eq_false_iff_not, hsp] at h; lia
  xrun hk
  ·
    xend
    exact Inst1M.i1_exh h14 h15 hdf hkept (SepProp.Satisfies.mono (by repeat (first | exact ConLecheX86.F2.Prove.Kept.RangeMF3.af_base | refine ConLecheX86.F2.Prove.Kept.RangeMF3.af_cons ?_)) hm)
  ·
    have hnc : x.vi.snd.num.1.num + 1 < 2 ^ 16 := by
      have h4 : decide (4294967296 ≤ 65536 + (numW x.vi.snd.num.1.num).toNat) = false := by assumption
      simp only [decide_eq_false_iff_not] at h4; lia
    xcut (.run (numStep x.vi.snd.num hnc) Y)
    · exact ⟨⟨hsp, hdi, hsi, hdx, hsaved, hdf, hkept⟩, hF, ⟨hL, hlookOf (by assumption)⟩, hcx, ⟨hY32, hYlen⟩, numStep_opens _ hnc⟩
    · simp only [hY8, hY16, hi1, hi2, numW_succ hnc] at hm
      simp only [RunMem, tblRun, tblPut, keyed, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, numStep, NumCells, Inst1M.Cells, StoreCells2,
        HotCellsApp2, HotCells]
      rw [← hT, Inst1M.grant3 (s.regs.rsp.toBitVec - 16#64) (dd := dd - 16) (by lia) (by lia), Inst1M.sub16_8, Inst1M.sub24_8,
        show dd - 16 - 16 = dd - 32 by lia]
      xsep hm
  ·
    have hc0 : numW x.vi.snd.num.1.num + 65536#32 = numW 0 := by
      have h4 : decide (4294967296 ≤ 65536 + (numW x.vi.snd.num.1.num).toNat) = true := by assumption
      simp only [decide_eq_true_eq] at h4
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hNw, numW_toNat (by decide), BitVec.toNat_ofNat]; lia
    rw [hc0]
    xcallHe hclr with (⟨0, x.vi.snd.num.1.old, x.vi.snd.num.1.wn, x.vi.snd.num.1.wk⟩ : NumSt) (frame := Fw)
    case Fw =>
      exact ((s.regs.r14.toBitVec + 448#64) ↦₆₄ x.top0) ∗ ((s.regs.r14.toBitVec + 456#64) ↦₆₄ x.k0) ∗
        ((s.regs.r14.toBitVec + 464#64) ↦₃₂ x.one0) ∗ ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗
        (x.wbase ↦₆₄* x.ws) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 32#64 - BitVec.ofNat 64 (dd - 32)) (dd - 32) ∗
        StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi.1 ∗
        tbl1Cells s.regs.r14.toBitVec (tblPut x.vi.2 (x.vi.2.base + Y)
          (((x.vi.2.ws.set (Y.toNat / 8) (key0 t)).set ((Y + 8#64).toNat / 8) t.regs.rsi.toBitVec).set
            ((Y + 16#64).toNat / 8) 0#64) x.vi.2.num) ∗
        (tbl2Cells s.regs.r14.toBitVec x.vi.2 ∗ tbl3Cells s.regs.r14.toBitVec x.vi.2 ∗ tagCells s.regs.r14.toBitVec x.vi.2 ∗ doorCells s.regs.r14.toBitVec) ∗
        ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((s.regs.r14.toBitVec + 3840#64) ↦₆₄ x.c0) ∗ R
    case hd => decide
    case hmem =>
      simp only [clearC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, StoreCells2, HotCellsApp2, HotCells, tbl1Cells, tbl2Cells,
        tbl3Cells, tagCells, tblPut, NumCells]
      rw [Inst1M.sub8_8', sub16_16, region16, ← hT]
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs => exact ⟨x.vi.snd.num.2.len, hnacc.2.1⟩
    case hacc => exact ⟨hwS, hnacc.1⟩
    case hstk =>
      show StackAt 16 (s.regs.rsp.toBitVec - 8#64 - 8)
      rw [hsp]; exact Inst1M.stk_call hstk (by lia) hdd (by lia)
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
      exact Runs.done (Or.inl (Inst1M.i1_exh (h14'.trans h14) (h15'.trans h15) hdf' (Inst1M.Kept.trans' hkept hk')
        (SepProp.Satisfies.mono (by repeat (first | exact ConLecheX86.F2.Prove.Kept.RangeMF3.af_base | refine ConLecheX86.F2.Prove.Kept.RangeMF3.af_cons ?_)) hm')))
    case hret =>
      intro s' _
      simp only [clearC]
      refine Inst1M.wpS_pure fun hφ => ?_
      obtain ⟨hdi', hsi', hdx', -, -, htn⟩ := hφ
      xrun hk
      xcut (.run (numOne x.vi.snd.num htn) Y)
      · exact ⟨⟨hsp, hdi'.trans hdi, hsi'.trans hsi, hdx'.trans hdx, hsaved, rfl, hkept⟩, hF, ⟨hL, hlookOf (by assumption)⟩, hcx,
          ⟨hY32, hYlen⟩, numOne_opens _ htn⟩
      · simp only [StoreCells2, HotCellsApp2, HotCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, tblPut] at hm
        simp only [hY8, hY16, hi1, hi2] at hm
        rw [region16] at hm
        simp only [RunMem, tblRun, tblPut, keyed, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, numOne, Inst1M.Cells, StoreCells2,
          HotCellsApp2, HotCells]
        rw [Inst1M.grant3 (s.regs.rsp.toBitVec - 16#64) (dd := dd - 16) (by lia) (by lia), Inst1M.sub16_8, Inst1M.sub24_8,
          show dd - 16 - 16 = dd - 32 by lia]
        rw [show NumCells s.regs.r14.toBitVec (NumSt.cleared ⟨0, x.vi.snd.num.1.old, x.vi.snd.num.1.wn, x.vi.snd.num.1.wk⟩) =
          NumCells s.regs.r14.toBitVec x.vi.snd.num.1.cleared from rfl] at hm
        xsep hm

/-- The range half of a header (`2(%r15,%r,4)`), its value and its access stated before the steps that read it. -/
theorem wpS_hdr16 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    {B r : BitVec 64} {us : List (BitVec 32)} (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F) (hi : r.toNat < us.length)
    (hw : RdOK B (4 * us.length))
    (k : MemRd (Satisfies P) (B + r * 4#64 + 2#64) .W16 (BitVec.setWidth 16 (us.getD r.toNat 0#32 >>> 16)) →
      RdOK (B + r * 4#64 + 2#64) 2 → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) :=
  k (MemRd.of_words32_ix_atU (c := 2) (o := 2) (w := .W16) rfl (IxForm.intro B r 4 2) rfl rfl h (by decide) hi)
    (RdOK.within hw (by
      have := B.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia))

theorem wpS_door {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {S : BitVec 64} (h : P ⊢ doorCells S ∗ F)
    (k : ∀ en : BitVec 32, wpS p Q E s (Satisfies (doorCellsE S en ∗ F))) : wpS p Q E s (Satisfies P) := by
  intro m hm
  obtain ⟨h1, ⟨en, h2⟩, h3⟩ := SepProp.Satisfies.mono (entails_trans h (entails_trans (sepConj_mono_left (door_open S)) (Entails.of_eq (sepExists_sepConj _ _)))) hm
  exact k en m ⟨h1, h2, h3⟩

theorem wpS_shut {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {S : BitVec 64} {en : BitVec 32} (h : P ⊢ doorCellsE S en ∗ F)
    (k : wpS p Q E s (Satisfies (doorCells S ∗ F))) : wpS p Q E s (Satisfies P) :=
  fun m hm => k m (SepProp.Satisfies.mono (entails_trans h (sepConj_mono_left (door_shut S en))) hm)

/-- The walk call's ghost (at the cut state `s`): one value `v` (the low half of `rsi`), its value `Ev`,
`S_IR_TOP = S + 468`, `k = 1`, the generation and area of the cut, `mi = true`; the other tables' image of the call. -/
def gArgs {V : Tables2} {g : TblImg} (x : Args (imT V g)) (s : MachineData) (Ev : Expr) (gen : BitVec 32)
    (ws : List (BitVec 64)) : GoArgs V :=
  ⟨x.st, x.img, x.vi.1, #[Ev], [s.regs.rsi.toBitVec.setWidth 32], s.regs.r14.toBitVec + 468#64, 1, x.E, ws,
    x.wbase, gen, x.lim, true⟩

def gArgsW {V : Tables2} {g : TblImg} (x : Args (imT V g)) (s : MachineData) (Ev : Expr) (c : NumSt) (en : BitVec 32) : NArgs (doorT V en) :=
  { toGoArgs := ⟨x.st, x.img, x.vi.1, (gArgs x s Ev x.gen x.ws).As, (gArgs x s Ev x.gen x.ws).vs, (gArgs x s Ev x.gen x.ws).top, 1, x.E, x.ws, x.wbase, x.gen, x.lim, true⟩, c48 := x.c0, nst := c, b := 1, B := 1,
    r := ConLecheX86.F2.Prove.Walk.Rest.none }

theorem gArgs_args {V : Tables2} {g : TblImg} (x : Args (imT V g)) (s : MachineData) (Ev : Expr) (gen : BitVec 32)
    (ws : List (BitVec 64)) (h : s.regs.rsi.toBitVec.toNat < 2 ^ 32) :
    (gArgs x s Ev gen ws).args = #[s.regs.rsi.toBitVec.toNat] := by
  show ([s.regs.rsi.toBitVec.setWidth 32].map (fun v => v.toNat)).toArray = _
  rw [List.map_cons, List.map_nil, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]

set_option maxHeartbeats 4000000 in
/-- The region `run`: the walk `inst_rev_go_n` with the one value, then the answer written into the slot named by
`S + 3584`, the return. `pushq %rbp; pushq %r13; subq $8, %rsp` (the pushed `rbp` and `r13` at `rsp - 8`
and `rsp - 16`, the pad word at `rsp - 24`), `r13` := the number and the depth (`numKey`), the call 24 bytes below the entry, so the walk runs at `dd - 32`; after it `addq $8, %rsp; popq %r13;
popq %rbp`. -/
theorem r_run {V : Tables2} {g : TblImg} {dm dd : Nat}
    (hgo : ∀ en : BitVec 32, (goDC (doorT V en) en (ConLecheX86.F2.Prove.Walk.classRoom dm) (dd - 32)).Meets (dd - 32) (Kraken.Labels.label! "wk_walk_n")) {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Kept.Inst1CodeF3.code_inst1_m k) (x : Args (imT V g)) (R : SepProp)
    (ra : Int64) (t : MachineData) (c : NumK) (Y : BitVec 64) :
    (cuts V g dm dd x R ra t).Region ((inst1C (imT V g) dm dd).Outcome dd x R ra t) (.run c Y) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hsaved, hdf, hkept⟩, hF, ⟨hL, hlook⟩, hcx4, ⟨hY32, hYlen⟩, hN1, hNo, hNi⟩ := hpre
  have hcx : t.regs.rdx.toBitVec.toNat < satLbr := by unfold satLbr; lia
  obtain ⟨hdft, ⟨hok, hvok, hrdi, hdec, hrsi, hvd, hlen, hwb, hsl, hlim48, hdd32, hrsp32, hS, hlimr⟩,
    ⟨hacc, hvacc, hwacc⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hvok1, htok, hsame⟩ := id hvok
  obtain ⟨hvacc1, htacc⟩ := id hvacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hroom := hlimr hlook
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := id (hacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  have hvacc' : V.acc s.regs.r14.toBitVec x.vi.1 := by rw [h14]; exact hvacc1
  have hnacc : ConLecheX86.F2.Prove.Walk.Wn.NumAcc s.regs.r14.toBitVec := by rw [h14]; exact htacc.num
  obtain ⟨Ev, hEv⟩ := Option.isSome_iff_exists.mp hvd
  have hrsi' : s.regs.rsi.toBitVec.toNat < 2 ^ 32 := by rw [hsi]; exact hrsi
  have hEv' : x.st.decodeE s.regs.rsi.toBitVec.toNat = some Ev := by rw [hsi]; exact hEv
  have hS' : s.regs.r14.toBitVec.toNat + 468 < 2 ^ 64 := by rw [h14]; exact hS
  have hr' : (s.regs.rsp.toBitVec - 24#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 32 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  obtain ⟨hr8, hw8⟩ := Inst1M.stack_top hstk (n := 8) (by lia)
  rw [← hsp] at hr8 hw8
  obtain ⟨hr16, hw16⟩ := Inst1M.stack_top hstk (n := 16) (by lia)
  rw [← hsp] at hr16 hw16
  have htacc' : WrOK x.vi.snd.base (8 * x.vi.snd.ws.length) := htacc.1
  have hgend := geom_end1 htok.geom
  have hY24 : (Y + 24#64).toNat = Y.toNat + 24 := toNat_add_c (by lia)
  have hi3 : (Y.toNat + 24) / 8 = Y.toNat / 8 + 3 := by lia
  have hw24 : WrOK (x.vi.snd.base + Y + 24#64) 8 := slot_wr htacc' 24 (by lia)
  have hkl : (keyed x.vi.snd.ws Y.toNat (key0 t) t.regs.rsi.toBitVec).length = x.vi.snd.ws.length := by
    simp only [keyed, List.length_set]
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf.cap_le
  have hdec' : x.st.decodeE s.regs.rdi.toBitVec.toNat = some x.E := by rw [hdi]; exact hdec
  obtain ⟨-, hdiw, -⟩ := MkApp.kid_facts2 hok (by rw [hdec']; rfl)
  obtain ⟨-, hsiw, -⟩ := MkApp.kid_facts2 hok (by rw [hEv']; rfl)
  have hrdiL : s.regs.rdi.toBitVec.toNat < x.img.us.length := by lia
  have hzs : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) = s.regs.rsi.toBitVec := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; lia
  have hrsiL : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat < x.img.us.length := by rw [hzs]; lia
  have hkey := numKey hN1 c.2.num (r := s.regs.rdx.toBitVec) (by rw [hdx]; exact hcx)
  simp only [RunMem, Inst1M.Cells, StoreCells2, HotCellsApp2, HotCells, tblCells, NumCells, tblRun_num]
  obtain ⟨T, hT⟩ : ∃ T : SepProp, T = ((s.regs.r14.toBitVec + oWn) ↦₆₄* c.1.wn) := ⟨_, rfl⟩
  rw [← hT]
  xstep 13
  have K := fun (_ : Unit) => And.intro hkey (And.intro hY24 (And.intro hi3 (And.intro hw24 (And.intro hkl (And.intro hgend (And.intro hr8 (And.intro hw8 (And.intro hr16
    (And.intro hw16 (And.intro hr' (And.intro hzs (And.intro hS' htacc'))))))))))))
  clear hkey hY24 hi3 hw24 hkl hgend hr8 hw8 hr16 hw16 hr' hzs hS' htacc'
  refine wpS_hdr16 (r := s.regs.rdi.toBitVec) (us := x.img.us) (by xent) hrdiL hwB (fun _ _ => ?_)
  refine wpS_hdr16 (r := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)) (us := x.img.us) (by xent) hrsiL hwB (fun _ _ => ?_)
  xrun hk
  ·
    xcut (.gen c Y)
    · exact ⟨⟨by show s.regs.rsp.toBitVec - 24#64 = _; rw [hsp], hdi, hsi, hdx, hbx, h12, h14, h15, hdf, hkept⟩, hF, ⟨hL, hlook⟩, hcx4, ⟨hY32, hYlen⟩⟩
    · show SepProp.Satisfies (GenMem dd x R ra t _ (tblRun x t Y c)) _
      simp only [GenMem, Inst1M.Cells, StoreCells2, HotCellsApp2, HotCells, tblCells, NumCells, tblRun_num]
      rw [← hT, ← hbp, ← h13, show s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      rw [grant_pad _ (by lia) hdd] at hm
      xsep hm
  ·
    xcut (.gen c Y)
    · exact ⟨⟨by show s.regs.rsp.toBitVec - 24#64 = _; rw [hsp], hdi, hsi, hdx, hbx, h12, h14, h15, hdf, hkept⟩, hF, ⟨hL, hlook⟩, hcx4, ⟨hY32, hYlen⟩⟩
    · show SepProp.Satisfies (GenMem dd x R ra t _ (tblRun x t Y c)) _
      simp only [GenMem, Inst1M.Cells, StoreCells2, HotCellsApp2, HotCells, tblCells, NumCells, tblRun_num]
      rw [← hT, ← hbp, ← h13, show s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      rw [grant_pad _ (by lia) hdd] at hm
      xsep hm
  rename_i htest1 htest2
  obtain ⟨hkey, hY24, hi3, hw24, hkl, hgend, hr8, hw8, hr16, hw16, hr', hzs, hS', htacc'⟩ := K ()
  obtain ⟨hfit, hshut0⟩ := one_fits hok hdec' hEv' (by rw [hdx]; exact hcx4) (by rw [hdi, hdx]; exact hL) (congrArg BitVec.toNat hzs) htest1 htest2
  have hshut : ConLecheX86.F2.Prove.Walk.Wn.Shut0 x.st (gArgs x s Ev x.gen x.ws).args 1 1 := by
    intro i hi w hw
    obtain rfl : i = 0 := by lia
    rw [gArgs_args x s Ev x.gen x.ws hrsi'] at hw
    obtain rfl := Option.some.inj hw
    exact hshut0
  refine wpS_door (S := s.regs.r14.toBitVec) (by xent) (fun en => ?_)
  xcallHe (hgo en) with (gArgsW x s Ev c.1 en) (frame := Fp)
  case Fp =>
    exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbp.toBitVec) ∗ (((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.r13.toBitVec) ∗
        (memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ (tblCellsD s.regs.r14.toBitVec (tblRun x t Y c) ∗ R))))
  case hd => lia
  case hmem =>
    simp only [goDC, goWC, gArgsW, gArgs, doorT, NumCells, tblCellsD, ConLecheX86.F2.Prove.Walk.WalkCellsM, ConLecheX86.F2.Prove.Walk.WalkCells, ConLecheX86.F2.Prove.Walk.StateCells, StoreCells2, HotCellsApp2, HotCells, callEntry,
      MachineData.noMem, Reg64s.get64, Reg64s.set64, List.length_singleton, Inst1M.a468,
      ConLecheX86.Prove.Store.pointsToWords32_cons, ConLecheX86.Prove.Store.pointsToWords32_nil, sepConj_emp]
    rw [Inst1M.grant3 (s.regs.rsp.toBitVec - 16#64) (dd := dd - 16) (by lia) (by lia), Inst1M.sub16_8,
      Inst1M.sub24_8, show dd - 16 - 16 = dd - 32 by lia, Inst1M.sub24_8']
    rw [hT]
    xent
  case hal =>
    show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [goDC, goWC, gArgsW, gArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨hok, hvok1, Inst1M.argsDec1 hrsi' hEv', Nat.le_refl _, KOK.of_small (Nat.succ_pos 0) (by decide),
      Inst1M.top468 hS', by rw [hdi]; exact hrdi, by rw [hdi]; exact hdec, by rw [hdx]; exact hcx,
      by rw [hdi, hdx]; exact hL, hkey, hN1, hlen, hwb, hsl, c.2, NInvQ_none.mpr (hNi _ _ _ _).1, (hNi _ _ _ _).2, fun e => absurd e (Nat.ne_of_lt hNo), by show 48 + ConLecheX86.F2.Prove.Walk.classRoom dm ≤ x.lim.toNat; unfold ConLecheX86.F2.Prove.Walk.classRoom; lia, ?_,
      ⟨⟨hfit, nofun⟩, Nat.le_refl _, Nat.le_refl _⟩, hshut, by unfold ConLecheX86.F2.Prove.Walk.classRoom; lia, by unfold ConLecheX86.F2.Prove.Walk.classRoom; rw [hr']; lia⟩,
      by unfold ConLecheX86.F2.Prove.Walk.classRoom; lia, by unfold ConLecheX86.F2.Prove.Walk.classRoom; rw [hr']; lia, hnacc.2.1⟩
    intro hl
    rw [hr'] at hl ⊢
    have := hlimr (by lia)
    unfold ConLecheX86.F2.Prove.Walk.classRoom; lia
  case hacc =>
    simp only [goDC, goWC, gArgsW, gArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, List.length_singleton,
      Inst1M.a468]
    exact ⟨hacc', hvacc', hwacc, RdOK.of_wr (hwS.sub 464 4 (by lia)), hnacc.1, hnacc.2.2⟩
  case hstk =>
    show StackAt (dd - 32) (s.regs.rsp.toBitVec - 24#64 - 8)
    rw [hsp]; exact Inst1M.stk_call32 hstk hdd32 hdd (Nat.le_refl _)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
    exact Runs.done (Or.inl (Inst1M.i1_exh (h14'.trans h14) (h15'.trans h15) hdf' (Inst1M.Kept.trans' hkept hk')
      (Inst1M.any_absorb (Inst1M.any_absorb (Inst1M.any_absorb (Inst1M.any_absorb (Inst1M.any_absorb hm')))))))
  case hret =>
    intro s' _
    simp only [goDC]
    refine Inst1M.wpS_openE fun st' => Inst1M.wpS_openE fun img' => Inst1M.wpS_openE fun (vi' : V.Img) =>
      Inst1M.wpS_openE fun gen' => Inst1M.wpS_openE fun ws' => Inst1M.wpS_openE fun c' =>
        Inst1M.wpS_openE fun nst' => Inst1M.wpS_pure fun hφ => ?_
    obtain ⟨hrun, hok', hvok', hvacc'', hgr, hlen', hsl', -, hN', -, -, -⟩ := hφ
    simp only [gArgsW, doorT, callEntry, Reg64s.get64, Reg64s.set64]
    refine wpS_shut (S := s.regs.r14.toBitVec) (en := en) (by xent) ?_
    have hrR : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hrS
    simp only [tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, tblRun, tblPut, callEntry, Reg64s.get64, Reg64s.set64]
    obtain ⟨NC, hNC⟩ : ∃ NC : SepProp, NC = NumCells s.regs.r14.toBitVec nst' := ⟨_, rfl⟩
    rw [← hNC]
    clear hkey
    xrun hk
    xend
    replace hrun : instRevGoF2 memoNever (gArgs x s Ev x.gen x.ws).args 1 1 s.regs.rdi.toBitVec.toNat s.regs.rdx.toBitVec.toNat { st := x.st } =
      some (s'.regs.rax.toBitVec.toNat, { st := st' }) := hrun
    replace hvacc'' : V.acc s.regs.r14.toBitVec vi' := hvacc''
    replace hgr : Grow2 x.img img' := hgr
    rw [gArgs_args x s Ev x.gen x.ws hrsi'] at hrun
    rw [hdi, hdx, hsi] at hrun
    have hq := ConLecheX86.F2.Prove.Walk.Range.range_go (args := #[t.regs.rsi.toBitVec.toNat]) (n := 1) rfl
      (by decide) hL hcx hrun
    have hd' : t.regs.rdx.toBitVec.toNat < 65535 := by unfold satLbr at hcx; exact hcx
    obtain ⟨htok', hsame', htacc''⟩ := miss_post (s := x.vi.snd.base + Y) (c := ⟨nst', hN'⟩) hY32 hYlen htok hsame htacc hok.wf
      hok'.wf hrdi hrsi hcx hdec hEv hq (key0_toNat hd' hrdi) rfl
    refine Inst1M.i1_ret st' img' ((vi', tblPut x.vi.2 (x.vi.2.base + Y)
        ((keyed x.vi.2.ws Y.toNat (key0 t) t.regs.rsi.toBitVec).set (Y.toNat / 8 + 3) _) ⟨nst', hN'⟩) : V.Img × TblImg)
      (s.regs.r14.toBitVec + 468#64) 1#64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) gen' ws' c' hdd ?_ rfl hsaved
      hkept ⟨Inst1M.inst1_go hok.wf (by rw [hdec]; rfl) hvd hL hcx hrun, hok', ⟨hvok', htok', hsame'⟩,
        ⟨by rw [← h14]; exact hvacc'', htacc''⟩, hgr, hlen', hsl'⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _
      rw [hsp]
    ·
      rw [← hsp, Inst1M.grant3 _ (by lia) hdd, Inst1M.sub8_8,
        Inst1M.grant3 (s.regs.rsp.toBitVec - 16#64) (dd := dd - 16) (by lia) (by lia), Inst1M.sub16_8,
        Inst1M.sub24_8, show dd - 16 - 16 = dd - 32 by lia, ← h14, ← h15, cells_pair]
      simp only [Inst1M.Cells, StoreCells2, HotCellsApp2, HotCells, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, tblPut]
      simp only [gArgs, ConLecheX86.F2.Prove.Walk.WalkCellsM, ConLecheX86.F2.Prove.Walk.WalkCells, ConLecheX86.F2.Prove.Walk.StateCells, StoreCells2, HotCellsApp2, HotCells,
        List.length_singleton, Inst1M.a468, ConLecheX86.Prove.Store.pointsToWords32_cons,
        ConLecheX86.Prove.Store.pointsToWords32_nil, sepConj_emp, hY24, hi3, hNC] at hm
      xsep hm

set_option maxHeartbeats 4000000 in
/-- The region `gen`: the value may have variables of its own, or the root may name more: the older walk behind `inst_rev_n_old`, then the answer into the slot and the
return, as behind the numbered walk. -/
theorem r_gen {V : Tables2} {g : TblImg} {dm dd : Nat} (hold : Pin.MeetsPin ConLecheX86.F2.Prove.Walk.Wn.oldW 16 (Kraken.Labels.label! "inst_rev_n_old"))
    (hgm : (goMC V dm true (dd - 32)).Meets (dd - 32) (Kraken.Labels.label! "inst_rev_go_m")) {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Kept.Inst1CodeF3.code_inst1_m k) (x : Args (imT V g)) (R : SepProp)
    (ra : Int64) (t : MachineData) (c : NumK) (Y : BitVec 64) :
    (cuts V g dm dd x R ra t).Region ((inst1C (imT V g) dm dd).Outcome dd x R ra t) (.gen c Y) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hbp, hbx, h12, h14, h15, hdf, hkept⟩, hF, ⟨hL, hlook⟩, hcx4, ⟨hY32, hYlen⟩⟩ := hpre
  have hcx : t.regs.rdx.toBitVec.toNat < satLbr := by unfold satLbr; lia
  obtain ⟨hdft, ⟨hok, hvok, hrdi, hdec, hrsi, hvd, hlen, hwb, hsl, hlim48, hdd32, hrsp32, hS, hlimr⟩,
    ⟨hacc, hvacc, hwacc⟩, hstk, hrS, hal, hdd⟩ := id hF
  have hroom := hlimr hlook
  obtain ⟨hvok1, htok, hsame⟩ := id hvok
  obtain ⟨hvacc1, htacc⟩ := id hvacc
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  have hwS : WrOK s.regs.r14.toBitVec 4096 := hacc'.1
  obtain ⟨Ev, hEv⟩ := Option.isSome_iff_exists.mp hvd
  have hrsi' : s.regs.rsi.toBitVec.toNat < 2 ^ 32 := by rw [hsi]; exact hrsi
  have hEv' : x.st.decodeE s.regs.rsi.toBitVec.toNat = some Ev := by rw [hsi]; exact hEv
  have hS' : s.regs.r14.toBitVec.toNat + 468 < 2 ^ 64 := by rw [h14]; exact hS
  have hr' : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 32 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have htacc' : WrOK x.vi.snd.base (8 * x.vi.snd.ws.length) := htacc.1
  have hgend := geom_end1 htok.geom
  have hY24 : (Y + 24#64).toNat = Y.toNat + 24 := toNat_add_c (by lia)
  have hi3 : (Y.toNat + 24) / 8 = Y.toNat / 8 + 3 := by lia
  have hw24 : WrOK (x.vi.snd.base + Y + 24#64) 8 := slot_wr htacc' 24 (by lia)
  have hkl : (keyed x.vi.snd.ws Y.toNat (key0 t) t.regs.rsi.toBitVec).length = x.vi.snd.ws.length := by
    simp only [keyed, List.length_set]
  simp only [GenMem, tblCells_split, NumCells, tblRun_num]
  xrun hk
  refine Door.door_call (g := (⟨gArgs x s Ev x.gen x.ws, x.c0, ConLecheX86.F2.Prove.Walk.Rest.none⟩ : GoMArgs V)) (nst := c.1) (D := dd - 24)
    (F := ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
      memRegion s.regs.rsp.toBitVec 8 ∗ tblCells0 s.regs.r14.toBitVec (tblRun x t Y c) ∗ R)
    hold hgm (by xtgt) (fun _ => by xtgt) (by lia) (by lia) (by lia) ?hmem (by show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf hlen hwb hsl c.2.num rfl
    (by show s.regs.rbp.toBitVec.toNat < 2 ^ 16; rw [hbp]; lia) ?hA hacc' (by show V.acc s.regs.r14.toBitVec _; rw [h14]; exact hvacc1) hwacc ?hrA ?hstk ?hend ?hret
  case hmem =>
    simp only [gArgs, ConLecheX86.F2.Prove.Walk.Wn.NumCellsW, ConLecheX86.F2.Prove.Walk.WalkCellsM, ConLecheX86.F2.Prove.Walk.WalkCells, ConLecheX86.F2.Prove.Walk.StateCells, Inst1M.Cells, List.length_singleton, Inst1M.a468,
      ConLecheX86.Prove.Store.pointsToWords32_cons, ConLecheX86.Prove.Store.pointsToWords32_nil, sepConj_emp]
    xent
  case hA =>
    intro r gen ws e1 e2 e3 h13 hl hsl' hm
    refine ⟨hok, hvok1, Inst1M.argsDec1 hrsi' hEv', Nat.le_refl _, fun _ => KOK.of_small (k := 1) (Nat.succ_pos 0) (by decide), fun _ => by rw [e2],
      Inst1M.top468 hS', by rw [e1, hdi]; exact hrdi, by rw [e1, hdi]; exact hdec, by rw [e2, hbp]; exact hcx, by rw [e1, e2, hdi, hbp]; exact hL, hl, hwb, fun _ => rfl, fun _ => hm,
      hsl', by show 48 + dm ≤ x.lim.toNat; lia, ?_, fun _ => h13, ConLecheX86.F2.Prove.Walk.RestOK.none _ _ _ _⟩
    intro _
    rw [e3, hr']
    show t.regs.rsp.toBitVec.toNat - 32 + 48 + dm ≤ dd - 32 + x.lim.toNat
    lia
  case hrA =>
    simp only [gArgs, List.length_singleton, Inst1M.a468]
    exact RdOK.of_wr (hwS.sub 464 4 (by lia))
  case hstk =>
    rw [show dd - 24 - 8 = dd - 32 by lia]
    show StackAt (dd - 32) (s.regs.rsp.toBitVec - 8)
    rw [hsp]; exact Inst1M.stk_call32 hstk hdd32 hdd (Nat.le_refl _)
  case hend =>
    intro a' s' ha h14' h15' hdf' hm'
    subst ha
    exact Runs.done (Or.inl (Inst1M.i1_exh (h14'.trans h14) (h15'.trans h15) hdf' hkept (SepProp.Satisfies.mono (by repeat (first | exact ConLecheX86.F2.Prove.Kept.RangeMF3.af_base | refine ConLecheX86.F2.Prove.Kept.RangeMF3.af_cons ?_)) hm')))
  case hret =>
    intro s' r13 st' img' vi' gen' ws' c' hrun hok' hvok' hva' hgr hwl' hsl'
    have hrR : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := by rw [← ht]; exact hrS
    have hr8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := by
      rw [show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; exact (Inst1M.stack_top hstk (n := 16) (by lia)).1.within (by simp)
    have hr16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := by
      rw [show s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 8 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; exact (Inst1M.stack_top hstk (n := 8) (by lia)).1.within (by simp)
    simp only [tblCells0, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, tblRun, tblPut]
    obtain ⟨NC, hNC⟩ : ∃ NC : SepProp, NC = NumCells s.regs.r14.toBitVec { c.1 with old := c.1.num } := ⟨_, rfl⟩
    rw [← hNC]
    xrun hk
    xend
    have hN' : NumOK { c.1 with old := c.1.num } := ⟨c.2.num, Nat.le_refl _, c.2.len, c.2.fresh, c.2.wk⟩
    replace hrun : instRevGoF2 memoNever (gArgs x s Ev x.gen x.ws).args 1 1 s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat { st := x.st } =
      some (s'.regs.rax.toBitVec.toNat, { st := st' }) := hrun
    rw [gArgs_args x s Ev x.gen x.ws hrsi', hdi, hbp, hsi] at hrun
    have hq := ConLecheX86.F2.Prove.Walk.Range.range_go (args := #[t.regs.rsi.toBitVec.toNat]) (n := 1) rfl (by decide) hL hcx hrun
    obtain ⟨htok', hsame', htacc''⟩ := miss_post (s := x.vi.snd.base + Y) (c := ⟨{ c.1 with old := c.1.num }, hN'⟩) hY32 hYlen htok hsame htacc hok.wf
      hok'.wf hrdi hrsi hcx hdec hEv hq (key0_toNat (by lia) hrdi) rfl
    refine Inst1M.i1_ret st' img' ((vi', tblPut x.vi.2 (x.vi.2.base + Y)
        ((keyed x.vi.2.ws Y.toNat (key0 t) t.regs.rsi.toBitVec).set (Y.toNat / 8 + 3) _) ⟨{ c.1 with old := c.1.num }, hN'⟩) : V.Img × TblImg)
      (s.regs.r14.toBitVec + 468#64) 1#64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) gen' ws' c' hdd ?_ rfl ⟨hbx, rfl, h12, rfl, h14, h15⟩
      hkept ⟨Inst1M.inst1_go hok.wf (by rw [hdec]; rfl) hvd hL hcx hrun, hok', ⟨hvok', htok', hsame'⟩,
        ⟨by rw [← h14]; exact hva', htacc''⟩, hgr, hwl', hsl'⟩ ?_
    · show s.regs.rsp.toBitVec + 32#64 = _
      rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · rw [ht, Inst1M.grant3 _ (by lia) hdd, Inst1M.sub8_8, grant_pad _ (by lia) hdd,
        show s.regs.rsp.toBitVec + 24#64 - 8#64 = s.regs.rsp.toBitVec + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s.regs.rsp.toBitVec + 24#64 - 16#64 = s.regs.rsp.toBitVec + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec + 24#64 - 24#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), ← h14, ← h15, cells_pair]
      simp only [Inst1M.Cells, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, tblPut, hNC, NumCells]
      simp only [gArgs, ConLecheX86.F2.Prove.Walk.WalkCellsM, ConLecheX86.F2.Prove.Walk.WalkCells, ConLecheX86.F2.Prove.Walk.StateCells, List.length_singleton, Inst1M.a468,
        ConLecheX86.Prove.Store.pointsToWords32_cons, ConLecheX86.Prove.Store.pointsToWords32_nil, sepConj_emp, hY24, hi3, hNC, NumCells] at hm
      xsep hm

/-! ## The contract is met -/

/-- **`inst1_m` with the cross-call memo meets the base's contract `inst1C` at the view `imT V g`** (the other tables
`V` with the kept memo tables, the walk's number and its table, at the place `g`), at every reservation `dd`, on every host that holds
its code at `k`, when `inst_rev_n_clear` meets its contract and the numbered walk its own at every reservation (here at `dd - 32`, below the
pushed `rbp` and `r13` and the pad word). -/
theorem inst1MF3_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Kept.Inst1CodeF3.code_inst1_m k)
    {V : Tables2} {g : TblImg} {dm : Nat} (hclr : clearC.Meets 16 (Kraken.Labels.label! "wk_clear"))
    (hgo : ∀ (en : BitVec 32) dd', (goDC (doorT V en) en (ConLecheX86.F2.Prove.Walk.classRoom dm) dd').Meets dd' (Kraken.Labels.label! "wk_walk_n"))
    (hold : Pin.MeetsPin ConLecheX86.F2.Prove.Walk.Wn.oldW 16 (Kraken.Labels.label! "inst_rev_n_old"))
    (hgm : ∀ dd', (goMC V dm true dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_m"))
    (dd : Nat) : (inst1C (imT V g) dm dd).Meets dd (Kraken.Labels.label! "inst1_m") := by
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    have hrS : RdOK t.regs.rsp.toBitVec 8 := StackOK.ret hstk hdd
    exact (cuts V g dm dd x R ra t).runs_label (fun
      | .entry => r_entry hk x R ra t
      | .go => r_go hk x R ra t
      | .obs Y => r_obs hclr hk x R ra t Y
      | .run c Y => r_run (fun en => hgo en (dd - 32)) hk x R ra t c Y
      | .gen c Y => r_gen hold (hgm (dd - 32)) hk x R ra t c Y) .entry rfl
      ⟨rfl, hdf, hargs, hacc, hstk, hrS, hal, hdd⟩ hmem
  · exact Contract.Meets.of_large hdd _

end ConLecheX86.F2.Prove.Kept.Inst1MF3
