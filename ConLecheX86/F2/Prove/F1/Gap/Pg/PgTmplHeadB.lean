import ConLecheX86.Hand.Prove.F1.PgTmplHeadB
import ConLecheX86.F2.Prove.F1.Gap.PgCuts
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgTmplDefsB

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText)
open ConLecheX86.Prove.F1 (line bytesU)
open ConLecheX86.Prove.F1.PgLine hiding W

namespace ConLecheX86.F2.Prove.F1.Gap.PgL
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl ConLecheX86.Hand.Prove.F1.PgTmplCode
open_if_ns ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.Model.Renum (RenMap renLine)
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (Win win_cmp)
variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- A give-up exit of a head region: in `T` by `hend`. -/
theorem give_hd {R : SepProp} {t : MachineData} {T : MachineState → Prop} (hend : EndH R t T) {st : MachineData}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ anyHeap ∗ R) :
    Runs (Kraken.Labels.label! "cl_reject") st T :=
  hend _ _ ⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, hdf, hkept⟩ hm

theorem r_rz {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (wi : GImg) (w16 w24 : BitVec 64) :
    (zcuts V cap pre room dc x R ra t).Region (fun st => Runs st.pc st.data T) (.rz wi w16 w24) := by
  xenter hk
  obtain ⟨hF, hZ, hfst, hbx, h12⟩ := hpre
  xrun hk
  xcut (.zero true wi w16 w24)
  · obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hF
    refine ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hZ, hbx, ?_, rfl, fun _ => hfst⟩
    rw [h12, hfst]
  · exact hm
  · decide

set_option maxHeartbeats 4000000 in
theorem r_gen {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hws : SkipWs.skipWsC.Meets dc (Kraken.Labels.label! "ps_skip_ws"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (hmemb : MemH V cap pre dc x R ra t T) (hend : EndH R t T) (wi : GImg) (w16 w24 : BitVec 64) :
    (zcuts V cap pre room dc x R ra t).Region (fun st => Runs st.pc st.data T) (.gen wi w16 w24) := by
  xenter hk
  obtain ⟨hF, ⟨hpok, hpacc, hkeep⟩, hbx, h12⟩ := hpre
  have hF' := hF
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hF'
  simp only [FMem] at hmem ⊢
  xnormt
  xrun hk
  xcallHe hws with (⟨x.base, x.L⟩ : LineArgs) (frame := F)
  case hd => lia
  case hmem =>
    simp only [SkipWs.skipWsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    refine ⟨hbx, ?_⟩
    have := lineInv_drop_hd (i := 0) hLA (by simp)
    rwa [List.drop_zero] at this
  case hacc => exact hrL
  case hstk =>
    simp only [Reg64s.get64]
    exact stk_call_hd hsp hstk hdc
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s1 hres1
    have hres1' : SkipWs.WsRes ⟨x.base, x.L.drop 0⟩ s1.regs.rax.toBitVec s1.regs.rdx.toBitVec := by
      rw [List.drop_zero]; exact hres1
    obtain ⟨k1, hdx1, hkl1, hnoK1, hsk1, -⟩ := ws_step_pj (by lia) (by simp) hres1'
    simp only [Nat.zero_add, List.drop_zero] at hkl1 hnoK1 hsk1
    simp only [SkipWs.skipWsC, Reg64s.get64]
    xrun hk
    refine wpS_rd_hd (a := x.base) (L := x.L) k1 .W8 (addr := s1.regs.rdx.toBitVec) (by xent)
      (by simp only [Width.bytes]; lia) hdx1 (fun r1 => ?_)
    have hrd1 : RdOK s1.regs.rdx.toBitVec 1 := by rw [hdx1]; exact hrL.sub k1 1 (by lia)
    xrun hk stops ["pg_line__member"]
    ·
      xend
      exact give_hd hend h14 h15 (by first | rfl | exact hdf) hkept (by have h1 := give_mem_hd hm; xdrop_hd h1)
    · rename_i hc
      rw [byte_at_hd hkl1] at hc
      have hb : x.L[k1]? = some 0x7B#8 := by rw [List.getElem?_eq_getElem hkl1, hc]
      have hno1 : 0x0A#8 ∉ x.L.take (k1 + 1) := nolf_succ_pj hnoK1 hb (by decide)
      rw [lend_split_hd x.base x.L (j := k1 + 1) (by lia)]
      xcallHe hws with (⟨x.base + BitVec.ofNat 64 (k1 + 1), x.L.drop (k1 + 1)⟩ : LineArgs) (frame := F2)
      case hd => lia
      case hmem =>
        simp only [SkipWs.skipWsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        xent
      case hal => ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => rfl
      case hargs =>
        refine ⟨?_, lineInv_drop_hd hLA hno1⟩
        show s1.regs.rdx.toBitVec + 1#64 = _
        rw [hdx1, addr_add_hd]
      case hacc => exact rd_drop_hd hrL (by lia)
      case hstk =>
        simp only [Reg64s.get64]
        exact stk_call_hd hsp hstk hdc
      case hend => intro _ _ _ h; exact h.elim
      case hret =>
        intro s2 hres2
        obtain ⟨k2, hdx2, hkl2, hnoK2, hsk2, -⟩ := ws_step_pj (by lia) hno1 hres2
        simp only [SkipWs.skipWsC, Reg64s.get64]
        xrun hk stops ["pg_line__member"]
        refine exit_end fun m hm' => hmemb ⟨k1 + 1 + k2, [], none, .absent, wiZ wi, w16, w24⟩ _ ?_ ?_
        · refine ⟨⟨⟨?_, ?_, h14, h15, rfl, hkept, hLA, hrL, ?_, hdc⟩,
            ⟨hpok, hpacc, ⟨none, .absent, rfl, trivial, trivial⟩, ⟨by intro h; simp at h, fun _ => rfl⟩, hkl2,
              hnoK2, hkeep⟩, plat_hd _ _ _, ?_⟩, lcont_open_pj hsk1 hb hsk2 hkl2 hnoK2, ?_⟩
          · exact hsp
          · exact hal
          · exact hstk
          · show _ = BitVec.ofNat 64 (idxCode none + 256 * x.fl)
            simp only [idxCode, Nat.zero_add]; exact h12
          · have hdx2' : s2.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (k1 + 1) + BitVec.ofNat 64 k2 := hdx2
            show s2.regs.rdx.toBitVec = _
            rw [hdx2', addr_add_hd]
        · simp only [FMem]
          rw [lend_split_hd x.base x.L (j := k1 + 1) (by lia)]
          xsep hm'

theorem pcells_hd (x : RArgs V cap pre) (B S : BitVec 64) (wi : GImg) :
    PCells V (W cap pre) B S (qw V cap pre x wi) = ((StoreCells2 B S x.q.img ∗ (V.cells S x.q.vi ∗ IdCells S wi.ids)) ∗
      (ConLecheX86.Prove.F1.Decl.DeclCells S wi.d ∗ LCellsC cap S wi)) := rfl

/-- Slot 32 given up: `FMem32` with any word there is `FMem`. -/
theorem fmem_of_fmem32_hd {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64} {t : MachineData}
    {q : PImg V (W cap pre)} {s16 s24 w32 r : BitVec 64} :
    FMem32 V cap pre dc x R ra t q s16 s24 w32 r ⊢ FMem V cap pre dc x R ra t q s16 s24 r := by
  unfold FMem32 FMem
  exact SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
    (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left (pointsTo64_memRegion _ _))))))

set_option maxHeartbeats 2000000 in
theorem r_rzf {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (wi : GImg) (w16 w24 f0 : BitVec 64) :
    (zcuts V cap pre room dc x R ra t).Region (fun st => Runs st.pc st.data T) (.rzf wi w16 w24 f0) := by
  xenter hk
  obtain ⟨hF, hZ, hfst, hbx, h12⟩ := hpre
  have hF' := hF
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hF'
  have hlacc : LAccC cap t.regs.r14.toBitVec { wi with c := { wi.c with fuel := f0 } } := hZ.2.1.2.2.2.1.2
  have hw64 : WrOK (s.regs.r14.toBitVec + 64#64) 8 := by rw [h14]; exact hlacc.1.sub 64 8 (by lia)
  have hr32 : RdOK (s.regs.rsp.toBitVec + 32#64) 8 := by
    have h := hstk.1.sub (dc + 40) 8 (by lia)
    have e : t.regs.rsp.toBitVec - BitVec.ofNat 64 (dc + 80) + BitVec.ofNat 64 (dc + 40) =
        s.regs.rsp.toBitVec + 32#64 := by
      rw [hsp, BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rwa [e] at h
  simp only [FMem32, pcells_hd, LCellsC_def, LCells_def, Obj.ObjCells_def, ← h14, ← h15]
  xnormt
  xrun hk
  xcut (.rz { wi with c := { wi.c with fuel := f0 } } w16 w24)
  · exact ⟨hF, hZ, hfst, hbx, h12⟩
  · refine SepProp.Satisfies.mono (fmem_of_fmem32_hd (w32 := f0)) ?_
    simp only [FMem32, pcells_hd, LCellsC_def, LCells_def, Obj.ObjCells_def, xcap_fuel_hd, ← h14, ← h15]
    xnormt
    xsep hm

theorem pok_hd {x : RArgs V cap pre} {wi : GImg} (h : POK V (W cap pre) x.p (qw V cap pre x wi)) :
    POK V (W cap pre) x.p (qw V cap pre x (wiZ wi)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, h3, ⟨h4.lit, rfl, ⟨⟨Nat.zero_le _, h4.areas.1.2⟩, h4.areas.2⟩, h4.sbuf, h4.cap28, h4.xle, h4.ord,
    h4.lw32, h4.nn0, h4.ib0, h4.bb64, h4.db64, h4.dcap32⟩⟩

theorem zimg_hd {x : RArgs V cap pre} {t : MachineData} {wi : GImg} (h : ZImg V cap pre x t wi) :
    ZImg V cap pre x t (wiZ wi) :=
  ⟨pok_hd h.1, h.2.1, h.2.2⟩

set_option maxHeartbeats 8000000 in
theorem r_zero {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (b : Bool) (wi : GImg) (w16 w24 : BitVec 64) :
    (zcuts V cap pre room dc x R ra t).Region (fun st => Runs st.pc st.data T) (.zero b wi w16 w24) := by
  xenter hk
  obtain ⟨hF, hZ, hbx, h12, h13, hbf⟩ := hpre
  have hF' := hF
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hF'
  have hZ' := zimg_hd hZ
  have hlok : LOKc cap x.p wi := hZ.1.2.2.2
  have hlacc : LAccC cap t.regs.r14.toBitVec wi := hZ.2.1.2.2.2.1.2
  have hwS : WrOK (s.regs.r14.toBitVec + 1280#64) 96 := by rw [h14]; exact hlacc.1.sub 1280 96 (by lia)
  have hr752 : RdOK (s.regs.r14.toBitVec + 752#64) 8 := by rw [h14]; exact RdOK.of_wr (hlacc.1.sub 752 8 (by lia))
  have hw760 : WrOK (s.regs.r14.toBitVec + 760#64) 8 := by rw [h14]; exact hlacc.1.sub 760 8 (by lia)
  obtain ⟨⟨eL, heL, hlen⟩, -⟩ := hLA
  have hrd8 : RdOK s.regs.rbx.toBitVec 8 := by
    rw [hbx]; have h := hrL.sub 0 8 (by lia); simpa using h
  have hrd4 : RdOK s.regs.rbx.toBitVec 4 := by have h := hrd8.sub 0 4 (by lia); simpa using h
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, hlr⟩ := len12_hd hlok.lr
  simp only [FMem, pcells_hd, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, hlr, ← h14, ← h15]
  simp only [pointsToWords64_cons, pointsToWords64_nil]
  xnormt
  xrun hk
  rw [lrec_cells_hd s.regs.r14.toBitVec]
  generalize hlq : s.regs.r14.toBitVec + 1280#64 = lq at hwS ⊢
  by_cases hf : x.fl = 0 <;> cases b
  all_goals simp only [Bool.toNat_false, Bool.toNat_true] at h13
  all_goals try simp only [hf, Nat.mul_zero] at h12
  · 
    xstep 19
    · rename_i hc; simp [h13] at hc
    · rename_i hc; simp [h12] at hc
    · refine wpS_rd_hd (a := x.base) (L := x.L) 0 .W32 (addr := s.regs.rbx.toBitVec) (by xent)
        (by simp only [Width.bytes]; lia) (by rw [hbx]; simp) (fun r4 => ?_)
      refine wpS_rd_hd (a := x.base) (L := x.L) 0 .W64 (addr := s.regs.rbx.toBitVec) (by xent)
        (by simp only [Width.bytes]; lia) (by rw [hbx]; simp) (fun r8 => ?_)
      xrun hk
      · rename_i hc
        xcut (.tin wi w16 w24)
        · exact ⟨⟨hF, hZ', hf, hbx, h12, h13, rfl⟩,
            win_cmp (o := 0) (n := 4) (w := .W32) (by lia) rfl rfl (by simpa using hc) (by decide)⟩
        · (simp only [FMem, pcells_hd, LCellsC_def, LCells_def]; simp only [xcapZ_hd]; simp only [Obj.ObjCells_def, Obj.AreaCells_def, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiZ, lr0, pointsToWords64_cons, pointsToWords64_nil, Nat.mul_zero, BitVec.add_zero]; xnormt; rw [← h14, ← h15, lrec_cells_hd, hlq]; xsep hm)
        all_goals decide
      · rename_i hc
        xcut (.tconst wi w16 w24)
        · exact ⟨⟨hF, hZ', hf, hbx, h12, h13, rfl⟩,
            win_cmp (o := 0) (n := 8) (w := .W64) (by lia) rfl rfl (by simpa using hc) (by decide)⟩
        · (simp only [FMem, pcells_hd, LCellsC_def, LCells_def]; simp only [xcapZ_hd]; simp only [Obj.ObjCells_def, Obj.AreaCells_def, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiZ, lr0, pointsToWords64_cons, pointsToWords64_nil, Nat.mul_zero, BitVec.add_zero]; xnormt; rw [← h14, ← h15, lrec_cells_hd, hlq]; xsep hm)
        all_goals decide
      · rename_i hc
        xcut (.tthm wi w16 w24)
        · exact ⟨⟨hF, hZ', hf, hbx, h12, h13, rfl⟩,
            win_cmp (o := 0) (n := 8) (w := .W64) (by lia) rfl rfl (by simpa using hc) (by decide)⟩
        · (simp only [FMem, pcells_hd, LCellsC_def, LCells_def]; simp only [xcapZ_hd]; simp only [Obj.ObjCells_def, Obj.AreaCells_def, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiZ, lr0, pointsToWords64_cons, pointsToWords64_nil, Nat.mul_zero, BitVec.add_zero]; xnormt; rw [← h14, ← h15, lrec_cells_hd, hlq]; xsep hm)
        all_goals decide
      · rename_i hc
        xcut (.tdef wi w16 w24)
        · exact ⟨⟨hF, hZ', hf, hbx, h12, h13, rfl⟩,
            win_cmp (o := 0) (n := 8) (w := .W64) (by lia) rfl rfl (by simpa using hc) (by decide)⟩
        · (simp only [FMem, pcells_hd, LCellsC_def, LCells_def]; simp only [xcapZ_hd]; simp only [Obj.ObjCells_def, Obj.AreaCells_def, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiZ, lr0, pointsToWords64_cons, pointsToWords64_nil, Nat.mul_zero, BitVec.add_zero]; xnormt; rw [← h14, ← h15, lrec_cells_hd, hlq]; xsep hm)
        all_goals decide
      · rename_i hc
        xcut (.tie wi w16 w24)
        · exact ⟨⟨hF, hZ', hf, hbx, h12, h13, rfl⟩,
            win_cmp (o := 0) (n := 4) (w := .W32) (by lia) rfl rfl (by simpa using hc) (by decide)⟩
        · (simp only [FMem, pcells_hd, LCellsC_def, LCells_def]; simp only [xcapZ_hd]; simp only [Obj.ObjCells_def, Obj.AreaCells_def, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiZ, lr0, pointsToWords64_cons, pointsToWords64_nil, Nat.mul_zero, BitVec.add_zero]; xnormt; rw [← h14, ← h15, lrec_cells_hd, hlq]; xsep hm)
        all_goals decide
      · xcut (.gen wi w16 w24)
        · exact ⟨hF, hZ', hbx, by rw [hf]; exact h12⟩
        · (simp only [FMem, pcells_hd, LCellsC_def, LCells_def]; simp only [xcapZ_hd]; simp only [Obj.ObjCells_def, Obj.AreaCells_def, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiZ, lr0, pointsToWords64_cons, pointsToWords64_nil, Nat.mul_zero, BitVec.add_zero]; xnormt; rw [← h14, ← h15, lrec_cells_hd, hlq]; xsep hm)
        all_goals decide
  · 
    xstep 19
    · xcut (.gen wi w16 w24)
      · exact ⟨hF, hZ', hbx, by rw [hf]; exact h12⟩
      · (simp only [FMem, pcells_hd, LCellsC_def, LCells_def]; simp only [xcapZ_hd]; simp only [Obj.ObjCells_def, Obj.AreaCells_def, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiZ, lr0, pointsToWords64_cons, pointsToWords64_nil, Nat.mul_zero, BitVec.add_zero]; xnormt; rw [← h14, ← h15, lrec_cells_hd, hlq]; xsep hm)
      all_goals decide
    · rename_i hc0 _ _; simp [h13] at hc0
    · exfalso; rename_i hc0 _ _; simp [h13] at hc0
  ·
    have hf4 : x.fl = 1 ∨ x.fl = 2 ∨ x.fl = 3 := by have := x.fl_lt; lia
    xstep 19
    · rename_i hc; simp [h13] at hc
    · xcut (.gen wi w16 w24)
      · exact ⟨hF, hZ', hbx, h12⟩
      · (simp only [FMem, pcells_hd, LCellsC_def, LCells_def]; simp only [xcapZ_hd]; simp only [Obj.ObjCells_def, Obj.AreaCells_def, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiZ, lr0, pointsToWords64_cons, pointsToWords64_nil, Nat.mul_zero, BitVec.add_zero]; xnormt; rw [← h14, ← h15, lrec_cells_hd, hlq]; xsep hm)
      all_goals decide
    · exfalso; rename_i hc; rw [h12] at hc; revert hc; rcases hf4 with h | h | h <;> rw [h] <;> decide
  · exact absurd (hbf rfl) hf

end ConLecheX86.F2.Prove.F1.Gap.PgL
