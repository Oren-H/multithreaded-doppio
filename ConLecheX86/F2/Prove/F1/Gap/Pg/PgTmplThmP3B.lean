import ConLecheX86.Hand.Prove.F1.PgTmplThmP5B
import ConLecheX86.F2.Prove.F1.PgViewCB
import ConLecheX86.F2.Prove.F1.Gap.PgCuts
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgTmplThmP5B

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

set_option maxHeartbeats 4000000 in
/-- From the state after the `ps_nat` of the name returned `N` (`rdx` at `c`), the rest of the block `hTThm`
(`rest4_th3`) reaches the head's end or a cut below `tthm`'s measure. -/
theorem p4_th3 {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hid : psIdOpC.Meets dc (Kraken.Labels.label! "ps_id"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (hlend : LendH V cap pre dc x R ra t T) (hend : EndH R t T) (wi : GImg) (w16 w24 : BitVec 64)
    {s : MachineData} (hc : HC_tie dc x t wi s)
    {aN pN as ps : List Nat} {a b c N : Nat} {f : BitVec 64}
    (h0 : Win (bytesU x.L) 0 [123, 34, 116, 104, 109, 34, 58, 123, 34, 97, 108, 108, 34, 58, 91]) (ha : 14 < a)
    (hA : parseValue (line (x.L.drop 14)) = some (.arr (aN.map NatList.numJ), line (x.L.drop a)))
    (h1 : Win (bytesU x.L) a [44, 34, 108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115, 34, 58, 91])
    (hab : a + 15 < b)
    (hP : parseValue (line (x.L.drop (a + 15))) = some (.arr (pN.map NatList.numJ), line (x.L.drop b)))
    (h2 : Win (bytesU x.L) b [44, 34, 110, 97, 109, 101, 34, 58]) (hbc : b + 8 < c)
    (hN : parseValue (line (x.L.drop (b + 8))) = some (.num (N : Int), line (x.L.drop c)))
    (hNs : skipWs (line (x.L.drop (b + 8))) = line (x.L.drop (b + 8)))
    (hnl : 0x0A#8 ∉ x.L.take c) (hps64 : ∀ v ∈ ps, v < 2 ^ 64) (sP : StandsP wi.ids 1 pN ps)
    (hasl : as.length ≤ wi.c.LA.W.length) (hpsl : ps.length ≤ wi.c.LA.W.length) (hf : f.toNat ≤ wi.c.fuel.toNat)
    (hax : StW wi 1 N s.regs.rax.toBitVec) (hdx : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 c) :
    G_th k room dc x R ra t T rest4_th3 s (FMem32 V cap pre dc x R ra t (qw V cap pre x (thmImg_th wi
      (lrT_tie 0#64 0#64 0#64 (wiZ wi).c.LA.b (BitVec.ofNat 64 ps.length) 0#64 0#64) f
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
  have hrd0 : RdOK s.regs.rdx.toBitVec 8 := by rw [hdx]; exact hrL.sub c 8 (by omega)
  have hrd8 : RdOK (s.regs.rdx.toBitVec + 8#64) 1 := by rw [hdx, addr_add_r3]; exact hrL.sub (c + 8) 1 (by omega)
  unfold G_th rest4_th3
  (simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, thmImg_th, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.thmImg_th, wiThm,
      ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiThm, lrT_tie, wiZ, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiZ, lr0, LImg.xcap];
   rw [← h14];
   simp only [pointsToWords64_cons, pointsToWords64_nil];
   xnormt;
   rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
  xrun hk stops ["pg_line__end"]
  refine wpS_rd_r3 (a := x.base) (L := x.L) c .W64 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun r0 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (c + 8) .W8 (addr := s.regs.rdx.toBitVec + 8#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r1 => ?_)
  xrun hk stops ["pg_line__end"]
  all_goals try (
    xcut (.rzf (thmImg_th wi (lrT_tie 0#64 0#64 s.regs.rax.toBitVec (wiZ wi).c.LA.b (BitVec.ofNat 64 ps.length)
      0#64 0#64) f (NatList.put (NatList.put (wiZ wi).c.LA.W 0 as) 0 ps) ps.length) w16 w24 (wiZ wi).c.fuel)
    · exact rzf_pre_th hc _ _ rfl hasl hpsl rfl rfl rfl rfl rfl hdf
    · (simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, thmImg_th, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.thmImg_th, wiThm,
          ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiThm, lrT_tie, wiZ, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiZ, lr0, LImg.xcap];
       rw [← h14];
       simp only [pointsToWords64_cons, pointsToWords64_nil];
       xnormt;
       rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
      xsep hm)
  rename_i hc0 hc8
  have h3 : Win (bytesU x.L) c [44, 34, 116, 121, 112, 101, 34, 58] :=
    win_cmp (w := .W64) (o := c) (n := 8) (by omega) rfl rfl hc0 (by decide)
  have hTs := byte_ws_tie (o := c + 8) (n := 48) (by omega) (by decide) (by decide) hc8
  have hnl8 : 0x0A#8 ∉ x.L.take (c + 8) := nolf_win_tie h3 (by decide) hnl
  refine wpS_op32 hid hend (fun _ _ h => Runs.done (Or.inl h)) (fregs_mv_tie hfr rfl rfl rfl (by first | rfl | exact hdf)) (zimg_thm_th (lr := lrT_tie 0#64 0#64 s.regs.rax.toBitVec (wiZ wi).c.LA.b (BitVec.ofNat 64 ps.length) 0#64 0#64) hzi rfl hWl (by rw [hWl]; exact hpsl) hf)
    (j := c + 8) (κ := 3) (by omega) hnl8 (by decide) (by decide) (by show s.regs.rdx.toBitVec + 8#64 = _; rw [hdx, addr_add_r3]) rfl (by intro P; xtgt) (by
      simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, thmImg_th, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.thmImg_th, wiThm,
            ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiThm, lrT_tie, wiZ, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiZ, lr0, LImg.xcap]
      rw [← h14]
      simp only [pointsToWords64_cons, pointsToWords64_nil]
      xnormt
      rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp]
      xent)
    (fun s1 n v hn hdx' hst => ?_)
  have hpos := hn.pos
  exact p5_thm hk room dc hid x R ra t hlend hend wi w16 w24 (hc_mv_tie hc (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)) h0 ha hA h1 hab hP h2 hbc hN
    hNs h3 (by omega) hn.value hTs hn.nolf hps64 sP hasl hpsl hf hax (by exact hst) (by exact hdx')

set_option maxHeartbeats 4000000 in
/-- **Part 3.** -/
theorem p3_thm : P3_thm (V := V) (cap := cap) (pre := pre) := by
  intro k hk room dc hid x R ra t T hlend hend wi w16 w24 s hc aN pN as ps a b f
    h0 ha hA h1 hab hP hnl hps64 sP hasl hpsl hf hdx
  have hc' := hc
  obtain ⟨hfr, hzi, hfirst, hbx, h12, hbp⟩ := hc'
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  have h65 := lf65_tie hLA hnl
  have hWl := thmW_len_th wi as ps hasl hpsl
  have hrd0 : RdOK s.regs.rdx.toBitVec 8 := by rw [hdx]; exact hrL.sub b 8 (by omega)
  have hrd8 : RdOK (s.regs.rdx.toBitVec + 8#64) 1 := by rw [hdx, addr_add_r3]; exact hrL.sub (b + 8) 1 (by omega)
  unfold G_th rest3_th
  (simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, thmImg_th, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.thmImg_th, wiThm,
      ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiThm, lrT_tie, wiZ, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiZ, lr0, LImg.xcap];
   rw [← h14];
   simp only [pointsToWords64_cons, pointsToWords64_nil];
   xnormt;
   rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
  refine wpS_rd_r3 (a := x.base) (L := x.L) b .W64 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun r0 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (b + 8) .W8 (addr := s.regs.rdx.toBitVec + 8#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r1 => ?_)
  xrun hk stops ["pg_line__end"]
  all_goals try (
    xcut (.rzf (thmImg_th wi (lrT_tie 0#64 0#64 0#64 (wiZ wi).c.LA.b (BitVec.ofNat 64 ps.length) 0#64 0#64) f
      (NatList.put (NatList.put (wiZ wi).c.LA.W 0 as) 0 ps) ps.length) w16 w24 (wiZ wi).c.fuel)
    · exact rzf_pre_th hc _ _ rfl hasl hpsl rfl rfl rfl rfl rfl hdf
    · (simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, thmImg_th, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.thmImg_th, wiThm,
          ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiThm, lrT_tie, wiZ, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiZ, lr0, LImg.xcap];
       rw [← h14];
       simp only [pointsToWords64_cons, pointsToWords64_nil];
       xnormt;
       rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
      xsep hm)
  rename_i hc0 hc8
  have h2 : Win (bytesU x.L) b [44, 34, 110, 97, 109, 101, 34, 58] :=
    win_cmp (w := .W64) (o := b) (n := 8) (by omega) rfl rfl hc0 (by decide)
  have hNs := byte_ws_tie (o := b + 8) (n := 48) (by omega) (by decide) (by decide) hc8
  have hnl8 : 0x0A#8 ∉ x.L.take (b + 8) := nolf_win_tie h2 (by decide) hnl
  refine wpS_op32 hid hend (fun _ _ h => Runs.done (Or.inl h)) (fregs_mv_tie hfr rfl rfl rfl (by first | rfl | exact hdf)) (zimg_thm_th (lr := lrT_tie 0#64 0#64 0#64 (wiZ wi).c.LA.b (BitVec.ofNat 64 ps.length) 0#64 0#64) hzi rfl hWl (by rw [hWl]; exact hpsl) hf)
    (j := b + 8) (κ := 1) (by omega) hnl8 (by decide) (by decide) (by show s.regs.rdx.toBitVec + 8#64 = _; rw [hdx, addr_add_r3]) rfl (by intro P; xtgt) (by
      simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, thmImg_th, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.thmImg_th, wiThm,
            ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiThm, lrT_tie, wiZ, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiZ, lr0, LImg.xcap]
      rw [← h14]
      simp only [pointsToWords64_cons, pointsToWords64_nil]
      xnormt
      rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp]
      xent)
    (fun s1 n v hn hdx' hst => ?_)
  have hpos := hn.pos
  exact p4_th3 hk room dc hid x R ra t hlend hend wi w16 w24 (hc_mv_tie hc (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)) h0 ha hA h1 hab hP h2
    (by omega) hn.value hNs hn.nolf hps64 sP hasl hpsl hf (by exact hst) (by exact hdx')

end ConLecheX86.F2.Prove.F1.Gap.PgL
