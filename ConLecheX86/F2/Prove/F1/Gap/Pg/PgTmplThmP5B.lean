import ConLecheX86.Hand.Prove.F1.PgTmplThmP5B
import ConLecheX86.F2.Prove.F1.Gap.PgCuts
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgTmplThmEndB
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgTmplIeB
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgTmplThmDefsB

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

/-- Slot 32 given up: `FMem32` with any word there is `FMem`. -/
theorem fmem_of_fmem32_th5 {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64} {t : MachineData}
    {q : PImg V (W cap pre)} {s16 s24 w32 r : BitVec 64} :
    FMem32 V cap pre dc x R ra t q s16 s24 w32 r ⊢ FMem V cap pre dc x R ra t q s16 s24 r := by
  unfold FMem32 FMem
  exact SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
    (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left (pointsTo64_memRegion _ _))))))

theorem fregs_mv_th5 {dc : Nat} {x : RArgs V cap pre} {t s s' : MachineData} (h : FRegs V cap pre dc x t s)
    (hsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15)
    (hdf : s'.df = false) : FRegs V cap pre dc x t s' := by
  obtain ⟨hsp0, hal, h140, h150, -, hkept, hLA, hrL, hstk, hdc⟩ := h
  exact ⟨by rw [hsp]; exact hsp0, by rw [hsp]; exact hal, h14.trans h140, h15.trans h150, hdf, hkept, hLA, hrL,
    hstk, hdc⟩

set_option maxHeartbeats 4000000 in
/-- From the state after the `ps_nat` of the value returned `Vv` (`rdx` at `e`, LREC words 2, 5 = `N`, `Ty`), the
rest of the block `hTThm` (`rest6_th5`) reaches the head's end or a cut below `tthm`'s measure. -/
theorem p6_th5 {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (hlend : LendH V cap pre dc x R ra t T) (_hend : EndH R t T) (wi : GImg) (w16 w24 : BitVec 64)
    {s : MachineData} (hc : HC_tie dc x t wi s)
    {aN pN as ps : List Nat} {a b c d e N Ty Vv : Nat} {f w2 w5 : BitVec 64}
    (h0 : Win (bytesU x.L) 0 [123, 34, 116, 104, 109, 34, 58, 123, 34, 97, 108, 108, 34, 58, 91]) (ha : 14 < a)
    (hA : parseValue (line (x.L.drop 14)) = some (.arr (aN.map NatList.numJ), line (x.L.drop a)))
    (h1 : Win (bytesU x.L) a [44, 34, 108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115, 34, 58, 91])
    (hab : a + 15 < b)
    (hP : parseValue (line (x.L.drop (a + 15))) = some (.arr (pN.map NatList.numJ), line (x.L.drop b)))
    (h2 : Win (bytesU x.L) b [44, 34, 110, 97, 109, 101, 34, 58]) (hbc : b + 8 < c)
    (hN : parseValue (line (x.L.drop (b + 8))) = some (.num (N : Int), line (x.L.drop c)))
    (hNs : skipWs (line (x.L.drop (b + 8))) = line (x.L.drop (b + 8)))
    (h3 : Win (bytesU x.L) c [44, 34, 116, 121, 112, 101, 34, 58]) (hcd : c + 8 < d)
    (hT : parseValue (line (x.L.drop (c + 8))) = some (.num (Ty : Int), line (x.L.drop d)))
    (hTs : skipWs (line (x.L.drop (c + 8))) = line (x.L.drop (c + 8)))
    (h4 : Win (bytesU x.L) d [44, 34, 118, 97, 108, 117, 101, 34, 58]) (hde : d + 9 < e)
    (hV : parseValue (line (x.L.drop (d + 9))) = some (.num (Vv : Int), line (x.L.drop e)))
    (hVs : skipWs (line (x.L.drop (d + 9))) = line (x.L.drop (d + 9)))
    (hnl : 0x0A#8 ∉ x.L.take e) (hps64 : ∀ v ∈ ps, v < 2 ^ 64) (sP : StandsP wi.ids 1 pN ps)
    (hasl : as.length ≤ wi.c.LA.W.length) (hpsl : ps.length ≤ wi.c.LA.W.length)
    (hf : f.toNat ≤ wi.c.fuel.toNat) (hw2 : StW wi 1 N w2) (hw5 : StW wi 3 Ty w5)
    (hax : StW wi 3 Vv s.regs.rax.toBitVec) (hdx : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 e) :
    G_th k room dc x R ra t T rest6_th5 s (FMem32 V cap pre dc x R ra t (qw V cap pre x (thmImg_th wi
      (lrT_tie 0#64 0#64 w2 (wiZ wi).c.LA.b (BitVec.ofNat 64 ps.length) w5 0#64) f
      (NatList.put (NatList.put (wiZ wi).c.LA.W 0 as) 0 ps) ps.length)) w16 w24 (wiZ wi).c.fuel
      s.regs.rsp.toBitVec) := by
  have hc' := hc
  obtain ⟨hfr, hzi, hfirst, hbx, h12, hbp⟩ := hc'
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  have hlacc : LAccC cap t.regs.r14.toBitVec (wiZ wi) := hzi.2.1.2.2.2.1.2
  have hwB : WrOK s.regs.rbp.toBitVec 96 := by rw [hbp, h14]; exact hlacc.1.sub 1280 96 (by omega)
  have h65 := lf65_tie hLA hnl
  have hWl := thmW_len_th wi as ps hasl hpsl
  have hrd0 : RdOK s.regs.rdx.toBitVec 2 := by rw [hdx]; exact hrL.sub e 2 (by omega)
  unfold G_th rest6_th5
  (simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, thmImg_th, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.thmImg_th, wiThm,
      ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiThm, lrT_tie, wiZ, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiZ, lr0, LImg.xcap];
   rw [← h14];
   simp only [pointsToWords64_cons, pointsToWords64_nil];
   xnormt;
   rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
  xrun hk stops ["pg_line__end"]
  refine wpS_rd_r3 (a := x.base) (L := x.L) e .W16 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun r0 => ?_)
  xrun hk stops ["pg_line__end"]
  · xcut (.rzf (thmImg_th wi (lrT_tie 0#64 0#64 w2 (wiZ wi).c.LA.b (BitVec.ofNat 64 ps.length)
      w5 s.regs.rax.toBitVec) f (NatList.put (NatList.put (wiZ wi).c.LA.W 0 as) 0 ps) ps.length)
      w16 w24 (wiZ wi).c.fuel)
    · exact rzf_pre_th hc _ _ rfl hasl hpsl rfl rfl rfl rfl rfl hdf
    · (simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, thmImg_th, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.thmImg_th, wiThm,
          ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiThm, lrT_tie, wiZ, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiZ, lr0, LImg.xcap];
       rw [← h14];
       simp only [pointsToWords64_cons, pointsToWords64_nil];
       xnormt;
       rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
      xsep hm
  · have hcmp : wordOfBytes Width.W16 (List.take 2 (List.drop e x.L)) = 32125#16 := by
      assumption
    have hwz : Win (bytesU x.L) e [0x7D, 0x7D] :=
      win_cmp (w := .W16) (o := e) (n := 2) (by omega) rfl rfl hcmp (by decide)
    refine exit_end (fun m hm => ?_)
    refine hlend ⟨e + 1, [("thm", .obj [("all", .arr (aN.map NatList.numJ)),
        ("levelParams", .arr (pN.map NatList.numJ)), ("name", .num (N : Int)), ("type", .num (Ty : Int)),
        ("value", .num (Vv : Int))])], none, .decl (.thm ⟨w2.toNat, ps, w5.toNat⟩ s.regs.rax.toBitVec.toNat), wiThm wi w2.toNat w5.toNat s.regs.rax.toBitVec.toNat as ps f, w16, w24⟩
      (e + 1) _ ?_ ?_
    · refine tthm_end (fregs_mv_th5 hfr rfl rfl rfl hdf) hzi hfirst ?_ ?_ h0 ha hA h1 hab hP h2 hbc hN hNs h3 hcd
        hT hTs h4 hde hV hVs hwz hnl w2.isLt w5.isLt s.regs.rax.toBitVec.isLt hps64 hw2 hw5 hax sP hasl hpsl hf
      · first
          | exact h12
          | (show s.regs.r12.toBitVec = _; exact h12)
      · show s.regs.rdx.toBitVec + 1#64 = _
        rw [hdx, addr_add_r3]
    · refine Satisfies.mono (fmem_of_fmem32_th5 (w32 := (wiZ wi).c.fuel)) ?_
      (simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, thmImg_th, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.thmImg_th, wiThm,
          ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiThm, lrT_tie, wiZ, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiZ, lr0, LImg.xcap];
       rw [← h14];
       simp only [pointsToWords64_cons, pointsToWords64_nil];
       xnormt;
       rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      xsep hm

set_option maxHeartbeats 4000000 in
/-- **Part 5.** -/
theorem p5_thm : P5_thm (V := V) (cap := cap) (pre := pre) := by
  intro k hk room dc hid x R ra t T hlend hend wi w16 w24 s hc aN pN as ps a b c d N Ty f w2
    h0 ha hA h1 hab hP h2 hbc hN hNs h3 hcd hT hTs hnl hps64 sP hasl hpsl hf hw2 hax hdx
  have hc' := hc
  obtain ⟨hfr, hzi, hfirst, hbx, h12, hbp⟩ := hc'
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  have hlacc : LAccC cap t.regs.r14.toBitVec (wiZ wi) := hzi.2.1.2.2.2.1.2
  have hwB : WrOK s.regs.rbp.toBitVec 96 := by rw [hbp, h14]; exact hlacc.1.sub 1280 96 (by omega)
  have h65 := lf65_tie hLA hnl
  have hWl := thmW_len_th wi as ps hasl hpsl
  have hrd0 : RdOK s.regs.rdx.toBitVec 8 := by rw [hdx]; exact hrL.sub d 8 (by omega)
  have hrd8 : RdOK (s.regs.rdx.toBitVec + 8#64) 1 := by rw [hdx, addr_add_r3]; exact hrL.sub (d + 8) 1 (by omega)
  have hrd9 : RdOK (s.regs.rdx.toBitVec + 9#64) 1 := by rw [hdx, addr_add_r3]; exact hrL.sub (d + 9) 1 (by omega)
  unfold G_th rest5_th
  (simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, thmImg_th, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.thmImg_th, wiThm,
      ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiThm, lrT_tie, wiZ, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiZ, lr0, LImg.xcap];
   rw [← h14];
   simp only [pointsToWords64_cons, pointsToWords64_nil];
   xnormt;
   rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
  xrun hk stops ["pg_line__end"]
  refine wpS_rd_r3 (a := x.base) (L := x.L) d .W64 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun r0 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (d + 8) .W8 (addr := s.regs.rdx.toBitVec + 8#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r1 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (d + 9) .W8 (addr := s.regs.rdx.toBitVec + 9#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r2 => ?_)
  xrun hk stops ["pg_line__end"]
  all_goals try (
    xcut (.rzf (thmImg_th wi (lrT_tie 0#64 0#64 w2 (wiZ wi).c.LA.b (BitVec.ofNat 64 ps.length) s.regs.rax.toBitVec
      0#64) f (NatList.put (NatList.put (wiZ wi).c.LA.W 0 as) 0 ps) ps.length) w16 w24 (wiZ wi).c.fuel)
    · exact rzf_pre_th hc _ _ rfl hasl hpsl rfl rfl rfl rfl rfl hdf
    · (simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, thmImg_th, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.thmImg_th, wiThm,
          ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiThm, lrT_tie, wiZ, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiZ, lr0, LImg.xcap];
       rw [← h14];
       simp only [pointsToWords64_cons, pointsToWords64_nil];
       xnormt;
       rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
      xsep hm)
  rename_i hc0 hc8 hc9
  have hw0 : Win (bytesU x.L) d [0x2C, 0x22, 0x76, 0x61, 0x6C, 0x75, 0x65, 0x22] :=
    win_cmp (w := .W64) (o := d) (n := 8) (by omega) rfl rfl hc0 (by decide)
  have hw8 : Win (bytesU x.L) (d + 8) [0x3A] :=
    win_cmp (w := .W8) (o := d + 8) (n := 1) (by omega) rfl rfl hc8 (by decide)
  have hw4 : Win (bytesU x.L) d [44, 34, 118, 97, 108, 117, 101, 34, 58] := win_app hw0 hw8
  have hws := byte_ws_tie (o := d + 9) (n := 48) (by omega) (by decide) (by decide) hc9
  have hnl9 : 0x0A#8 ∉ x.L.take (d + 9) := nolf_win_tie hw4 (by decide) hnl
  refine wpS_op32 hid hend (fun _ _ h => Runs.done (Or.inl h)) (fregs_mv_tie hfr rfl rfl rfl (by first | rfl | exact hdf)) (zimg_thm_th (lr := lrT_tie 0#64 0#64 w2 (wiZ wi).c.LA.b (BitVec.ofNat 64 ps.length) s.regs.rax.toBitVec 0#64) hzi rfl hWl (by rw [hWl]; exact hpsl) hf)
    (j := d + 9) (κ := 3) (by omega) hnl9 (by decide) (by decide) (by show s.regs.rdx.toBitVec + 9#64 = _; rw [hdx, addr_add_r3]) rfl (by intro P; xtgt) (by
      simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, thmImg_th, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.thmImg_th, wiThm,
            ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiThm, lrT_tie, wiZ, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiZ, lr0, LImg.xcap]
      rw [← h14]
      simp only [pointsToWords64_cons, pointsToWords64_nil]
      xnormt
      rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp]
      xent)
    (fun s1 n v hn hdx' hst => ?_)
  have hpos := hn.pos
  exact p6_th5 hk room dc x R ra t hlend hend wi w16 w24 (hc_mv_tie hc (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)) h0 ha hA h1 hab hP h2 hbc hN
    hNs h3 hcd hT hTs hw4 (by omega) hn.value hws hn.nolf hps64 sP hasl hpsl hf hw2 hax (by exact hst) (by exact hdx')

end ConLecheX86.F2.Prove.F1.Gap.PgL
