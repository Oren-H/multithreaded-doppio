import ConLecheX86.Hand.Prove.F1.PgTmplIeB
import ConLecheX86.F2.Prove.F1.Gap.PgCuts
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgTmplIeDefsB
import ConLecheX86.F2.Prove.F1.Gap.Pg.CallId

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
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (Win win_cmp win_app win_sub)
variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

theorem fregs_mv_tie {dc : Nat} {x : RArgs V cap pre} {t s s' : MachineData} (h : FRegs V cap pre dc x t s)
    (hsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15)
    (hdf : s'.df = false) : FRegs V cap pre dc x t s' := by
  obtain ⟨hsp0, hal, h140, h150, -, hkept, hLA, hrL, hstk, hdc⟩ := h
  exact ⟨by rw [hsp]; exact hsp0, by rw [hsp]; exact hal, h14.trans h140, h15.trans h150, hdf, hkept, hLA, hrL,
    hstk, hdc⟩

/-- **Part 6.** -/
theorem p6_tie : P6_tie (V := V) (cap := cap) (pre := pre) := by
  intro k hk room dc hid hbool x R ra t T hlend hend wi w16 w24 s hc I B N Ty Vv c1 a D w1 w2 w3 w5 w6
    hw1 hw2 hw3 hw5 hw6 hlm hok hc1 hnl hax hdx
  have hc' := hc
  obtain ⟨hfr, hzi, hfirst, hbx, h12, hbp⟩ := hc'
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  have hlacc : LAccC cap t.regs.r14.toBitVec (wiZ wi) := hzi.2.1.2.2.2.1.2
  have hwB : WrOK s.regs.rbp.toBitVec 96 := by rw [hbp, h14]; exact hlacc.1.sub 1280 96 (by omega)
  have h65 := lf65_tie hLA hnl
  have hrd0 : RdOK s.regs.rdx.toBitVec 2 := by rw [hdx]; exact hrL.sub a 2 (by omega)
  unfold G_tie rest6_tie
  (simp only [FMem, pcells_r3, LCellsC_def, LCells_def, wiT_tie, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiT_tie, xcap_lr_r3, lrT_tie, wiZ, lr_wiZ_tie, lr0];
   rw [← h14];
   simp only [pointsToWords64_cons, pointsToWords64_nil];
   xnormt;
   rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
  xstep 1
  refine wpS_rd_r3 (a := x.base) (L := x.L) a .W16 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun r0 => ?_)
  xrun hk stops ["pg_line__end"]
  · xcut (.rz (wiT_tie wi (lrT_tie 0#64 w1 w2 w3 s.regs.rax.toBitVec w5 w6)) w16 w24)
    · exact rz_pre_tie hc _ rfl rfl rfl rfl rfl rfl hdf
    · (simp only [FMem, pcells_r3, LCellsC_def, LCells_def, wiT_tie, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiT_tie, xcap_lr_r3, lrT_tie, wiZ, lr_wiZ_tie, lr0];
       rw [← h14];
       simp only [pointsToWords64_cons, pointsToWords64_nil];
       xnormt;
       rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
      xsep hm
  · rename_i hcmp _
    have hwz : Win (bytesU x.L) a [0x7D, 0x7D] :=
      win_cmp (w := .W16) (o := a) (n := 2) (by omega) rfl rfl hcmp (by decide)
    obtain ⟨hla, hnl1, hlt1, hsk1⟩ := lconta_close2_tie hlm hok hwz hnl hc1
    refine exit_end (fun m hm => ?_)
    refine hlend ⟨a + 1, [("ie", .num (I : Int)), ("letE", .obj [("body", .num (B : Int)), ("name", .num (N : Int)),
        ("nondep", .bool D), ("type", .num (Ty : Int)), ("value", .num (Vv : Int))])], some (.ie, w1.toNat),
        .expr (.letE w2.toNat w3.toNat s.regs.rax.toBitVec.toNat w5.toNat D), wiT_tie wi (lrT_tie 13#64 w1 w2 w3 s.regs.rax.toBitVec w5 w6), w16, w24⟩ (a + 1) _
      ⟨⟨fregs_mv_tie hfr rfl rfl rfl hdf, ⟨(zimg_tie hzi rfl).1, (zimg_tie hzi rfl).2.1, ⟨_, _, dlm_tie I B N Ty Vv D, ⟨rfl, hw1⟩, by
          show ExprRec.letE 0 (wi.ids.r.exprs.word w3.toNat) (wi.ids.r.exprs.word s.regs.rax.toBitVec.toNat) (wi.ids.r.exprs.word w5.toNat) D = _
          rw [show wi.ids.r.exprs.word w3.toNat = _ from hw3.word, show wi.ids.r.exprs.word s.regs.rax.toBitVec.toNat = _ from hax.word,
            show wi.ids.r.exprs.word w5.toNat = _ from hw5.word]
          rfl⟩,
        ⟨fun _ _ => rfl, fun h => absurd h (by simp)⟩, hlt1, hnl1, hzi.2.2⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, hw6⟩, ?_⟩, hla, hsk1, Nat.le_refl _, hlt1, hnl1, ?_⟩ ?_
    · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec ||| 3#32) = _
      rw [h12, hfirst]
      show BitVec.setWidth 64 (BitVec.setWidth 32 0#64 ||| 3#32) = BitVec.ofNat 64 (3 + 256 * 0)
      decide
    · show s.regs.rdx.toBitVec + 1#64 = _
      rw [hdx, addr_add_r3]
    · (simp only [FMem, pcells_r3, LCellsC_def, LCells_def, wiT_tie, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiT_tie, xcap_lr_r3, lrT_tie, wiZ, lr_wiZ_tie, lr0];
       rw [← h14];
       simp only [pointsToWords64_cons, pointsToWords64_nil];
       xnormt;
       rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
      xsep hm

/-- `omem_comma_tie` with the value's offset named. -/
theorem omem_comma_at_tie {L : List (BitVec 8)} {c1 : Nat} {okvs : List (String × Json)} {c : Nat}
    {kb : List UInt8} {k : String} {cv : Nat} (hcv : c + 1 + kb.length + 3 = cv)
    (hk : OContA L c1 okvs c) (w : Win (bytesU L) c (0x2C :: 0x22 :: kb ++ [0x22, 0x3A])) (h10 : 10 ∉ kb)
    (hks : ∀ r, parseStringRest (kb ++ 0x22 :: r) = some (k, r)) (hno : 0x0A#8 ∉ L.take c)
    (hv : skipWs (line (L.drop cv)) = line (L.drop cv)) (hlt : cv < L.length) :
    OMem L c1 okvs k cv ∧ 0x0A#8 ∉ L.take cv := by
  subst hcv
  exact omem_comma_tie hk w h10 hks hno hv hlt

set_option maxHeartbeats 4000000 in
/-- **Part 5.** -/
theorem p5_tie : P5_tie (V := V) (cap := cap) (pre := pre) := by
  intro k hk room dc hid hbool x R ra t T hlend hend wi w16 w24 s hc I B N Ty c1 a D w1 w2 w5 w6
    hw1 hw2 hw5 hw6 hlm hok hc1 hnl hax hdx
  have hc' := hc
  obtain ⟨hfr, hzi, hfirst, hbx, h12, hbp⟩ := hc'
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  have hlacc : LAccC cap t.regs.r14.toBitVec (wiZ wi) := hzi.2.1.2.2.2.1.2
  have hwB : WrOK s.regs.rbp.toBitVec 96 := by rw [hbp, h14]; exact hlacc.1.sub 1280 96 (by omega)
  have h65 := lf65_tie hLA hnl
  have hrd0 : RdOK s.regs.rdx.toBitVec 8 := by rw [hdx]; exact hrL.sub a 8 (by omega)
  have hrd8 : RdOK (s.regs.rdx.toBitVec + 8#64) 1 := by rw [hdx, addr_add_r3]; exact hrL.sub (a + 8) 1 (by omega)
  have hrd9 : RdOK (s.regs.rdx.toBitVec + 9#64) 1 := by rw [hdx, addr_add_r3]; exact hrL.sub (a + 9) 1 (by omega)
  unfold G_tie rest5_tie
  (simp only [FMem, pcells_r3, LCellsC_def, LCells_def, wiT_tie, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiT_tie, xcap_lr_r3, lrT_tie, wiZ, lr_wiZ_tie, lr0];
   rw [← h14];
   simp only [pointsToWords64_cons, pointsToWords64_nil];
   xnormt;
   rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
  xrun hk stops ["pg_line__end"]
  refine wpS_rd_r3 (a := x.base) (L := x.L) a .W64 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun r0 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (a + 8) .W8 (addr := s.regs.rdx.toBitVec + 8#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r1 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (a + 9) .W8 (addr := s.regs.rdx.toBitVec + 9#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r2 => ?_)
  xrun hk stops ["pg_line__end"]
  all_goals try (
    xcut (.rz (wiT_tie wi (lrT_tie 0#64 w1 w2 s.regs.rax.toBitVec 0#64 w5 w6)) w16 w24)
    · exact rz_pre_tie hc _ rfl rfl rfl rfl rfl rfl hdf
    · (simp only [FMem, pcells_r3, LCellsC_def, LCells_def, wiT_tie, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiT_tie, xcap_lr_r3, lrT_tie, wiZ, lr_wiZ_tie, lr0];
       rw [← h14];
       simp only [pointsToWords64_cons, pointsToWords64_nil];
       xnormt;
       rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
      xsep hm)
  rename_i hc0 hc8 hc9
  have hw0 : Win (bytesU x.L) a [0x2C, 0x22, 0x76, 0x61, 0x6C, 0x75, 0x65, 0x22] :=
    win_cmp (w := .W64) (o := a) (n := 8) (by omega) rfl rfl hc0 (by decide)
  have hw8 : Win (bytesU x.L) (a + 8) [0x3A] :=
    win_cmp (w := .W8) (o := a + 8) (n := 1) (by omega) rfl rfl hc8 (by decide)
  have hw : Win (bytesU x.L) a ([0x2C, 0x22, 0x76, 0x61, 0x6C, 0x75, 0x65, 0x22] ++ [0x3A]) := win_app hw0 hw8
  have hws := byte_ws_tie (o := a + 9) (n := 48) (by omega) (by decide) (by decide) hc9
  obtain ⟨hom, hnl9⟩ := omem_comma_at_tie (kb := [0x76, 0x61, 0x6C, 0x75, 0x65]) (cv := a + 9) (by simp) hok hw
    (by decide) psr_value_tie hnl hws (by omega)
  refine wpS_op hid hend (fun _ _ h => Runs.done (Or.inl h)) (fregs_mv_tie hfr rfl rfl rfl (by first | rfl | exact hdf)) (zimg_tie (lr := lrT_tie 0#64 w1 w2 s.regs.rax.toBitVec 0#64 w5 w6) hzi rfl) (j := a + 9) (κ := 3) (by omega) hnl9
    (by decide) (by decide) (by show s.regs.rdx.toBitVec + 9#64 = _; rw [hdx, addr_add_r3]) rfl (by intro P; xtgt) (by
      simp only [FMem, pcells_r3, LCellsC_def, LCells_def, wiT_tie, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiT_tie, xcap_lr_r3, lrT_tie, wiZ, lr_wiZ_tie, lr0]
      rw [← h14]
      simp only [pointsToWords64_cons, pointsToWords64_nil]
      xnormt
      rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp]
      xent) (fun s1 n v hn hdx' hst => ?_)
  have hpos := hn.pos
  have hok' := hom (.num (v : Int)) (a + 9 + n) (by omega) hn.le hn.nolf hn.value
  exact p6_tie hk room dc hid hbool x R ra t hlend hend wi w16 w24 (hc_mv_tie hc (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)) hw1 hw2 hax hw5 hw6 hlm hok'  (by omega) hn.nolf (by exact hst) (by exact hdx')

/-- `lmem_comma_tie` with the value's offset named. -/
theorem lmem_comma_at_tie {L : List (BitVec 8)} {kvs : List (String × Json)} {c : Nat} {kb : List UInt8}
    {k : String} {cv : Nat} (hcv : c + 1 + kb.length + 3 = cv)
    (hk : LContA L kvs c) (w : Win (bytesU L) c (0x2C :: 0x22 :: kb ++ [0x22, 0x3A])) (h10 : 10 ∉ kb)
    (hks : ∀ r, parseStringRest (kb ++ 0x22 :: r) = some (k, r)) (hno : 0x0A#8 ∉ L.take c)
    (hv : skipWs (line (L.drop cv)) = line (L.drop cv)) (hlt : cv < L.length) :
    LMem L kvs k cv ∧ 0x0A#8 ∉ L.take cv := by
  subst hcv
  exact lmem_comma_tie hk w h10 hks hno hv hlt

/-- `omem_open_tie` with the value's offset named. -/
theorem omem_open_at_tie {L : List (BitVec 8)} {c1 : Nat} {kb : List UInt8} {k : String} {cv : Nat}
    (hcv : c1 + 1 + kb.length + 3 = cv)
    (w : Win (bytesU L) c1 (0x7B :: 0x22 :: kb ++ [0x22, 0x3A])) (h10 : 10 ∉ kb)
    (hks : ∀ r, parseStringRest (kb ++ 0x22 :: r) = some (k, r)) (hno : 0x0A#8 ∉ L.take c1)
    (hv : skipWs (line (L.drop cv)) = line (L.drop cv)) (hlt : cv < L.length) :
    OMem L c1 [] k cv ∧ 0x0A#8 ∉ L.take cv := by
  subst hcv
  exact omem_open_tie w h10 hks hno hv hlt

set_option maxHeartbeats 4000000 in
/-- **Part 4.** -/
theorem p4_tie : P4_tie (V := V) (cap := cap) (pre := pre) := by
  intro k hk room dc hid hbool x R ra t T hlend hend wi w16 w24 s hc I B N c1 a D w1 w2 w5
    hw1 hw2 hw5 hlm hok hc1 hnl hax hdx
  have hc' := hc
  obtain ⟨hfr, hzi, hfirst, hbx, h12, hbp⟩ := hc'
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  have hlacc : LAccC cap t.regs.r14.toBitVec (wiZ wi) := hzi.2.1.2.2.2.1.2
  have hwB : WrOK s.regs.rbp.toBitVec 96 := by rw [hbp, h14]; exact hlacc.1.sub 1280 96 (by omega)
  have h65 := lf65_tie hLA hnl
  have hrd0 : RdOK s.regs.rdx.toBitVec 8 := by rw [hdx]; exact hrL.sub a 8 (by omega)
  have hrd8 : RdOK (s.regs.rdx.toBitVec + 8#64) 1 := by
    rw [hdx, addr_add_r3]; exact hrL.sub (a + 8) 1 (by omega)
  unfold G_tie rest4_tie
  (simp only [FMem, pcells_r3, LCellsC_def, LCells_def, wiT_tie, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiT_tie, xcap_lr_r3, lrT_tie, wiZ, lr_wiZ_tie, lr0];
   rw [← h14];
   simp only [pointsToWords64_cons, pointsToWords64_nil];
   xnormt;
   rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
  xrun hk stops ["pg_line__end"]
  refine wpS_rd_r3 (a := x.base) (L := x.L) a .W64 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun r0 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (a + 8) .W8 (addr := s.regs.rdx.toBitVec + 8#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r1 => ?_)
  xrun hk stops ["pg_line__end"]
  all_goals try (
    xcut (.rz (wiT_tie wi (lrT_tie 0#64 w1 w2 0#64 0#64 w5 s.regs.rax.toBitVec)) w16 w24)
    · exact rz_pre_tie hc _ rfl rfl rfl rfl rfl rfl hdf
    · (simp only [FMem, pcells_r3, LCellsC_def, LCells_def, wiT_tie, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiT_tie, xcap_lr_r3, lrT_tie, wiZ, lr_wiZ_tie, lr0];
       rw [← h14];
       simp only [pointsToWords64_cons, pointsToWords64_nil];
       xnormt;
       rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
      xsep hm)
  rename_i hc0 hc8
  have hw0 : Win (bytesU x.L) a [0x2C, 0x22, 0x74, 0x79, 0x70, 0x65, 0x22, 0x3A] :=
    win_cmp (w := .W64) (o := a) (n := 8) (by omega) rfl rfl hc0 (by decide)
  have hws := byte_ws_tie (o := a + 8) (n := 48) (by omega) (by decide) (by decide) hc8
  obtain ⟨hom, hnl8⟩ := omem_comma_at_tie (kb := [0x74, 0x79, 0x70, 0x65]) (cv := a + 8) (by simp) hok hw0
    (by decide) psr_type_tie hnl hws (by omega)
  refine wpS_op hid hend (fun _ _ h => Runs.done (Or.inl h)) (fregs_mv_tie hfr rfl rfl rfl (by first | rfl | exact hdf)) (zimg_tie (lr := lrT_tie 0#64 w1 w2 0#64 0#64 w5 s.regs.rax.toBitVec) hzi rfl) (j := a + 8) (κ := 3) (by omega) hnl8
    (by decide) (by decide) (by show s.regs.rdx.toBitVec + 8#64 = _; rw [hdx, addr_add_r3]) rfl (by intro P; xtgt) (by
      simp only [FMem, pcells_r3, LCellsC_def, LCells_def, wiT_tie, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiT_tie, xcap_lr_r3, lrT_tie, wiZ, lr_wiZ_tie, lr0]
      rw [← h14]
      simp only [pointsToWords64_cons, pointsToWords64_nil]
      xnormt
      rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp]
      xent) (fun s1 n v hn hdx' hst => ?_)
  have hpos := hn.pos
  have hok' := hom (.num (v : Int)) (a + 8 + n) (by omega) hn.le hn.nolf hn.value
  exact p5_tie hk room dc hid hbool x R ra t hlend hend wi w16 w24 (hc_mv_tie hc (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)) hw1 hw2 hw5 hax hlm hok' (by omega) hn.nolf (by exact hst) (by exact hdx')

set_option maxHeartbeats 4000000 in
/-- **Part 3.** -/
theorem p3_tie : P3_tie (V := V) (cap := cap) (pre := pre) := by
  intro k hk room dc hid hbool x R ra t T hlend hend wi w16 w24 s hc I B N c1 a w1 w5
    hw1 hw5 hlm hok hc1 hnl hax hdx
  have hc' := hc
  obtain ⟨hfr, hzi, hfirst, hbx, h12, hbp⟩ := hc'
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  have hlacc : LAccC cap t.regs.r14.toBitVec (wiZ wi) := hzi.2.1.2.2.2.1.2
  have hwB : WrOK s.regs.rbp.toBitVec 96 := by rw [hbp, h14]; exact hlacc.1.sub 1280 96 (by omega)
  have h65 := lf65_tie hLA hnl
  have hrd0 : RdOK s.regs.rdx.toBitVec 8 := by rw [hdx]; exact hrL.sub a 8 (by omega)
  have hrd8 : RdOK (s.regs.rdx.toBitVec + 8#64) 2 := by
    rw [hdx, addr_add_r3]; exact hrL.sub (a + 8) 2 (by omega)
  have hrd10 : RdOK (s.regs.rdx.toBitVec + 10#64) 1 := by
    rw [hdx, addr_add_r3]; exact hrL.sub (a + 10) 1 (by omega)
  unfold G_tie rest3_tie
  (simp only [FMem, pcells_r3, LCellsC_def, LCells_def, wiT_tie, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiT_tie, xcap_lr_r3, lrT_tie, wiZ, lr_wiZ_tie, lr0];
   rw [← h14];
   simp only [pointsToWords64_cons, pointsToWords64_nil];
   xnormt;
   rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
  xstep 2
  refine wpS_rd_r3 (a := x.base) (L := x.L) a .W64 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun r0 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (a + 8) .W16 (addr := s.regs.rdx.toBitVec + 8#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r1 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (a + 10) .W8 (addr := s.regs.rdx.toBitVec + 10#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r2 => ?_)
  xrun hk stops ["pg_line__end"]
  all_goals try (
    xcut (.rz (wiT_tie wi (lrT_tie 0#64 w1 s.regs.rax.toBitVec 0#64 0#64 w5 0#64)) w16 w24)
    · exact rz_pre_tie hc _ rfl rfl rfl rfl rfl rfl hdf
    · (simp only [FMem, pcells_r3, LCellsC_def, LCells_def, wiT_tie, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiT_tie, xcap_lr_r3, lrT_tie, wiZ, lr_wiZ_tie, lr0];
       rw [← h14];
       simp only [pointsToWords64_cons, pointsToWords64_nil];
       xnormt;
       rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
      xsep hm)
  rename_i hc0 hc8 hc10
  have hw0 : Win (bytesU x.L) a [0x2C, 0x22, 0x6E, 0x6F, 0x6E, 0x64, 0x65, 0x70] :=
    win_cmp (w := .W64) (o := a) (n := 8) (by omega) rfl rfl hc0 (by decide)
  have hw8 : Win (bytesU x.L) (a + 8) [0x22, 0x3A] :=
    win_cmp (w := .W16) (o := a + 8) (n := 2) (by omega) rfl rfl hc8 (by decide)
  have hw : Win (bytesU x.L) a ([0x2C, 0x22, 0x6E, 0x6F, 0x6E, 0x64, 0x65, 0x70] ++ [0x22, 0x3A]) := win_app hw0 hw8
  have hws := byte_ws_tie (o := a + 10) (n := 33) (by omega) (by decide) (by decide) hc10
  obtain ⟨hom, hnl10⟩ := omem_comma_at_tie (kb := [0x6E, 0x6F, 0x6E, 0x64, 0x65, 0x70]) (cv := a + 10) (by simp)
    hok hw (by decide) psr_nondep_tie hnl hws (by omega)
  rw [lend_split_r3 x.base x.L (j := a + 10) (by omega)]
  xnormt
  xcallHe hbool with (⟨x.base + BitVec.ofNat 64 (a + 10), x.L.drop (a + 10)⟩ : LineArgs) (frame := Fc3)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.Prove.F1.piBoolC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, lineInv_drop_r3 hLA hnl10⟩
    show s.regs.rdx.toBitVec + 10#64 = _
    rw [hdx, addr_add_r3]
  case hacc => exact rd_drop_r3 hrL (by omega)
  case hstk => exact stk_call_r3 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (hend a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept)
      (by xdrop_r3 hm')))
  case hret =>
    intro s1 hres
    have hbr : ConLecheX86.Prove.F1.BoolRes ⟨x.base + BitVec.ofNat 64 (a + 10), x.L.drop (a + 10)⟩
      s1.regs.rax.toBitVec s1.regs.rdx.toBitVec := hres
    simp only [ConLecheX86.Prove.F1.piBoolC]
    obtain ⟨n', b', hdx', hax', hn', hn'L, hn'nl, hpv'⟩ := bool_step_pj (L := x.L) (a := a + 10) (by omega) hnl10 hbr
    have hok' := hom (.bool b') (a + 10 + n') (by omega) hn'L hn'nl hpv'
    xnormt
    refine wpS_ent2_tie (fun m hm => ?_) (p4_tie hk room dc hid hbool x R ra t hlend hend wi w16 w24
      (hc_mv_tie hc (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)) hw1 hax hw5 hlm hok' (by omega) hn'nl
      (by show s1.regs.rax.toBitVec.toNat = b'.toNat; rw [hax', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cases b' <;> decide)])
      (by show s1.regs.rdx.toBitVec = _; rw [hdx', addr_add_r3]))
    (simp only [FMem, pcells_r3, LCellsC_def, LCells_def, wiT_tie, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiT_tie, xcap_lr_r3, lrT_tie, wiZ, lr_wiZ_tie, lr0];
     rw [← h14];
     simp only [pointsToWords64_cons, pointsToWords64_nil];
     xnormt;
     rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
    rw [lend_split_r3 x.base x.L (j := a + 10) (by omega)]
    xsep hm

set_option maxHeartbeats 4000000 in
/-- **Part 2.** -/
theorem p2_tie : P2_tie (V := V) (cap := cap) (pre := pre) := by
  intro k hk room dc hid hbool x R ra t T hlend hend wi w16 w24 s hc I B c1 a w1
    hw1 hlm hok hc1 hnl hax hdx
  have hc' := hc
  obtain ⟨hfr, hzi, hfirst, hbx, h12, hbp⟩ := hc'
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  have hlacc : LAccC cap t.regs.r14.toBitVec (wiZ wi) := hzi.2.1.2.2.2.1.2
  have hwB : WrOK s.regs.rbp.toBitVec 96 := by rw [hbp, h14]; exact hlacc.1.sub 1280 96 (by omega)
  have h65 := lf65_tie hLA hnl
  have hrd0 : RdOK s.regs.rdx.toBitVec 8 := by rw [hdx]; exact hrL.sub a 8 (by omega)
  have hrd8 : RdOK (s.regs.rdx.toBitVec + 8#64) 1 := by
    rw [hdx, addr_add_r3]; exact hrL.sub (a + 8) 1 (by omega)
  unfold G_tie rest2_tie
  (simp only [FMem, pcells_r3, LCellsC_def, LCells_def, wiT_tie, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiT_tie, xcap_lr_r3, lrT_tie, wiZ, lr_wiZ_tie, lr0];
   rw [← h14];
   simp only [pointsToWords64_cons, pointsToWords64_nil];
   xnormt;
   rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
  xrun hk stops ["pg_line__end"]
  refine wpS_rd_r3 (a := x.base) (L := x.L) a .W64 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun r0 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (a + 8) .W8 (addr := s.regs.rdx.toBitVec + 8#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r1 => ?_)
  xrun hk stops ["pg_line__end"]
  all_goals try (
    xcut (.rz (wiT_tie wi (lrT_tie 0#64 w1 0#64 0#64 0#64 s.regs.rax.toBitVec 0#64)) w16 w24)
    · exact rz_pre_tie hc _ rfl rfl rfl rfl rfl rfl hdf
    · (simp only [FMem, pcells_r3, LCellsC_def, LCells_def, wiT_tie, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiT_tie, xcap_lr_r3, lrT_tie, wiZ, lr_wiZ_tie, lr0];
       rw [← h14];
       simp only [pointsToWords64_cons, pointsToWords64_nil];
       xnormt;
       rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
      xsep hm)
  rename_i hc0 hc8
  have hw0 : Win (bytesU x.L) a [0x2C, 0x22, 0x6E, 0x61, 0x6D, 0x65, 0x22, 0x3A] :=
    win_cmp (w := .W64) (o := a) (n := 8) (by omega) rfl rfl hc0 (by decide)
  have hws := byte_ws_tie (o := a + 8) (n := 48) (by omega) (by decide) (by decide) hc8
  obtain ⟨hom, hnl8⟩ := omem_comma_at_tie (kb := [0x6E, 0x61, 0x6D, 0x65]) (cv := a + 8) (by simp) hok hw0
    (by decide) psr_name_tie hnl hws (by omega)
  refine wpS_op hid hend (fun _ _ h => Runs.done (Or.inl h)) (fregs_mv_tie hfr rfl rfl rfl (by first | rfl | exact hdf)) (zimg_tie (lr := lrT_tie 0#64 w1 0#64 0#64 0#64 s.regs.rax.toBitVec 0#64) hzi rfl) (j := a + 8) (κ := 1) (by omega) hnl8
    (by decide) (by decide) (by show s.regs.rdx.toBitVec + 8#64 = _; rw [hdx, addr_add_r3]) rfl (by intro P; xtgt) (by
      simp only [FMem, pcells_r3, LCellsC_def, LCells_def, wiT_tie, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiT_tie, xcap_lr_r3, lrT_tie, wiZ, lr_wiZ_tie, lr0]
      rw [← h14]
      simp only [pointsToWords64_cons, pointsToWords64_nil]
      xnormt
      rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp]
      xent) (fun s1 n v hn hdx' hst => ?_)
  have hpos := hn.pos
  have hok' := hom (.num (v : Int)) (a + 8 + n) (by omega) hn.le hn.nolf hn.value
  exact p3_tie hk room dc hid hbool x R ra t hlend hend wi w16 w24 (hc_mv_tie hc (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)) hw1 hax hlm hok' (by omega) hn.nolf (by exact hst) (by exact hdx')

set_option maxHeartbeats 4000000 in
/-- **Part 1.** -/
theorem p1_tie : P1_tie (V := V) (cap := cap) (pre := pre) := by
  intro k hk room dc hid hbool x R ra t T hlend hend wi w16 w24 s hc I a hlc hnl hax hdx
  have hc' := hc
  obtain ⟨hfr, hzi, hfirst, hbx, h12, hbp⟩ := hc'
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  have hlacc : LAccC cap t.regs.r14.toBitVec (wiZ wi) := hzi.2.1.2.2.2.1.2
  have hwB : WrOK s.regs.rbp.toBitVec 96 := by rw [hbp, h14]; exact hlacc.1.sub 1280 96 (by omega)
  have h65 := lf65_tie hLA hnl
  have hrd0 : RdOK s.regs.rdx.toBitVec 8 := by rw [hdx]; exact hrL.sub a 8 (by omega)
  have hrd8 : RdOK (s.regs.rdx.toBitVec + 8#64) 8 := by
    rw [hdx, addr_add_r3]; exact hrL.sub (a + 8) 8 (by omega)
  have hrd16 : RdOK (s.regs.rdx.toBitVec + 16#64) 1 := by
    rw [hdx, addr_add_r3]; exact hrL.sub (a + 16) 1 (by omega)
  unfold G_tie rest1_tie
  (simp only [FMem, pcells_r3, LCellsC_def, LCells_def, wiT_tie, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiT_tie, xcap_lr_r3, lrT_tie, wiZ, lr_wiZ_tie, lr0];
   rw [← h14];
   simp only [pointsToWords64_cons, pointsToWords64_nil];
   xnormt;
   rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
  xstep 2
  refine wpS_rd_r3 (a := x.base) (L := x.L) a .W64 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun r0 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (a + 8) .W64 (addr := s.regs.rdx.toBitVec + 8#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r1 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (a + 16) .W8 (addr := s.regs.rdx.toBitVec + 16#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r2 => ?_)
  xrun hk stops ["pg_line__end"]
  all_goals try (
    xcut (.rz (wiT_tie wi (lrT_tie 0#64 s.regs.rax.toBitVec 0#64 0#64 0#64 0#64 0#64)) w16 w24)
    · exact rz_pre_tie hc _ rfl rfl rfl rfl rfl rfl hdf
    · (simp only [FMem, pcells_r3, LCellsC_def, LCells_def, wiT_tie, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiT_tie, xcap_lr_r3, lrT_tie, wiZ, lr_wiZ_tie, lr0];
       rw [← h14];
       simp only [pointsToWords64_cons, pointsToWords64_nil];
       xnormt;
       rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
      xsep hm)
  rename_i hc0 hc8 hc16
  have hw0 : Win (bytesU x.L) a [0x2C, 0x22, 0x6C, 0x65, 0x74, 0x45, 0x22, 0x3A] :=
    win_cmp (w := .W64) (o := a) (n := 8) (by omega) rfl rfl hc0 (by decide)
  have hw8 : Win (bytesU x.L) (a + 8) [0x7B, 0x22, 0x62, 0x6F, 0x64, 0x79, 0x22, 0x3A] :=
    win_cmp (w := .W64) (o := a + 8) (n := 8) (by omega) rfl rfl hc8 (by decide)
  have hws := byte_ws_tie (o := a + 16) (n := 48) (by omega) (by decide) (by decide) hc16
  have hv8 : skipWs (line (x.L.drop (a + 8))) = line (x.L.drop (a + 8)) :=
    skip_cons_tie (b := 0x7B) (by rw [line_win_tie hw8 (by decide)]; rfl) (by decide)
  obtain ⟨hlm, hnl8⟩ := lmem_comma_at_tie (kb := [0x6C, 0x65, 0x74, 0x45]) (cv := a + 8) (by simp) hlc hw0
    (by decide) psr_letE_tie hnl hv8 (by omega)
  obtain ⟨hom, hnl16⟩ := omem_open_at_tie (kb := [0x62, 0x6F, 0x64, 0x79]) (cv := a + 16) (by simp) hw8
    (by decide) psr_body_tie hnl8 hws (by omega)
  refine wpS_op hid hend (fun _ _ h => Runs.done (Or.inl h)) (fregs_mv_tie hfr rfl rfl rfl (by first | rfl | exact hdf)) (zimg_tie (lr := lrT_tie 0#64 s.regs.rax.toBitVec 0#64 0#64 0#64 0#64 0#64) hzi rfl) (j := a + 16) (κ := 3) (by omega) hnl16
    (by decide) (by decide) (by show s.regs.rdx.toBitVec + 16#64 = _; rw [hdx, addr_add_r3]) rfl (by intro P; xtgt) (by
      simp only [FMem, pcells_r3, LCellsC_def, LCells_def, wiT_tie, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiT_tie, xcap_lr_r3, lrT_tie, wiZ, lr_wiZ_tie, lr0]
      rw [← h14]
      simp only [pointsToWords64_cons, pointsToWords64_nil]
      xnormt
      rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp]
      xent) (fun s1 n v hn hdx' hst => ?_)
  have hpos := hn.pos
  have hok' := hom (.num (v : Int)) (a + 16 + n) (by omega) hn.le hn.nolf hn.value
  exact p2_tie hk room dc hid hbool x R ra t hlend hend wi w16 w24 (hc_mv_tie hc (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)) hax hlm hok' (by omega) hn.nolf (by exact hst) (by exact hdx')

set_option maxHeartbeats 4000000 in
theorem r_tie_of (p1_tie : P1_tie (V := V) (cap := cap) (pre := pre))
    {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hid : psIdC.Meets dc (Kraken.Labels.label! "ps_id"))
    (hbool : ConLecheX86.Prove.F1.piBoolC.Meets dc (Kraken.Labels.label! "pi_bool"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (hlend : LendH V cap pre dc x R ra t T) (hend : EndH R t T) (wi : GImg) (w16 w24 : BitVec 64) :
    (zcuts V cap pre room dc x R ra t).Region (fun st => Runs st.pc st.data T) (.tie wi w16 w24) := by
  xenter hk
  obtain ⟨⟨hfr, hzi, hfirst, hbx, h12, h13, hbp⟩, hw0⟩ := hpre
  have hc0 : HC_tie dc x t wi s := ⟨hfr, hzi, hfirst, hbx, h12, hbp⟩
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  have hL65 : 0 + 65 ≤ x.L.length := lf65_tie hLA (by simp)
  have hrd4 : RdOK (s.regs.rbx.toBitVec + 4#64) 2 := by rw [hbx]; exact hrL.sub 4 2 (by omega)
  have hrd6 : RdOK (s.regs.rbx.toBitVec + 6#64) 1 := by rw [hbx]; exact hrL.sub 6 1 (by omega)
  simp only [FMem]
  refine wpS_rd_r3 (a := x.base) (L := x.L) 4 .W16 (addr := s.regs.rbx.toBitVec + 4#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hbx]) (fun r4 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) 6 .W8 (addr := s.regs.rbx.toBitVec + 6#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hbx]) (fun r6 => ?_)
  xrun hk
  · xcut (.gen wi w16 w24)
    · exact ⟨hfr, hzi, hbx, by rw [h12, hfirst]⟩
    · simp only [FMem]; exact hm
  · xcut (.gen wi w16 w24)
    · exact ⟨hfr, hzi, hbx, by rw [h12, hfirst]⟩
    · simp only [FMem]; exact hm
  rename_i hc4 hc6
  have hw4 : Win (bytesU x.L) 4 [34, 58] :=
    win_cmp (w := .W16) (o := 4) (n := 2) (by omega) rfl rfl hc4 (by decide)
  have hw : Win (bytesU x.L) 0 ([123, 34, 105, 101] ++ [34, 58]) := win_app hw0 hw4
  have hws6 := byte_ws_tie (o := 6) (n := 48) (by omega) (by decide) (by decide) hc6
  obtain ⟨hlm, hnl6⟩ := lmem_open_tie (kb := [0x69, 0x65]) hw (by decide) psr_ie_tie hws6 (by simp; omega)
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hlm hnl6
  refine wpS_own (psIdOwn_of hid) hend (fun _ _ h => Runs.done (Or.inl h)) (fregs_mv_tie hfr rfl rfl rfl (by first | rfl | exact hdf)) hzi (j := 6) (κ := 3) (by omega) hnl6
    (by decide) (by decide) (by show s.regs.rbx.toBitVec + 6#64 = _; rw [hbx]) rfl (by intro P; xtgt) (by simp only [FMem]; xent) (fun s1 n v i hn hdx' _ hzi' hst => ?_)
  have hpos := hn.pos
  have hlc := hlm (.num (v : Int)) (6 + n) (by omega) hn.le hn.nolf hn.value
  exact p1_tie hk room dc (psIdOp_of hid) hbool x R ra t hlend hend ⟨wi.toLImg, i⟩ w16 w24
    (hc_mv_tie (wi := ⟨wi.toLImg, i⟩) ⟨hfr, hzi', hfirst, hbx, h12, hbp⟩ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)) hlc hn.nolf (by exact hst) (by exact hdx')

theorem r_tie {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hid : psIdC.Meets dc (Kraken.Labels.label! "ps_id"))
    (hbool : ConLecheX86.Prove.F1.piBoolC.Meets dc (Kraken.Labels.label! "pi_bool"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (hlend : LendH V cap pre dc x R ra t T) (hend : EndH R t T) (wi : GImg) (w16 w24 : BitVec 64) :
    (zcuts V cap pre room dc x R ra t).Region (fun st => Runs st.pc st.data T) (.tie wi w16 w24) :=
  r_tie_of p1_tie hk room dc hid hbool x R ra t hlend hend wi w16 w24

end ConLecheX86.F2.Prove.F1.Gap.PgL
