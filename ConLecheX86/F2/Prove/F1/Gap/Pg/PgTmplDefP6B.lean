import ConLecheX86.Hand.Prove.F1.PgTmplDefP6B
import ConLecheX86.F2.Prove.F1.Gap.PgCuts
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgTmplDefDefsB
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgTmplDefEndB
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
/-- From the state after the `ps_nat` of the value returned `Vv` (`rdx` at `h`, LREC words 2, 5, 7, 8, 9, 10 =
`N`, `Ty`, the hints' code and height, the string's pointer and size), the rest of the block `hTDefLp`
(`rest7_td6`) reaches the head's end or a cut below `tdef`'s measure. -/
theorem p7_td6 {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (hlend : LendH V cap pre dc x R ra t T) (wi : GImg) (w16 w24 : BitVec 64)
    {s : MachineData} (hc : HC_tie dc x t wi s)
    {aN pN as ps : List Nat} {a b c d e g h N Ty Vv : Nat} {Hj : Json} {H : HintsRec} {S : String} {f w2 w5 w7 w8 ptr : BitVec 64}
    {buf : List (BitVec 8)}
    (h0 : Win (bytesU x.L) 0 [123, 34, 100, 101, 102, 34, 58, 123, 34, 97, 108, 108, 34, 58, 91]) (ha : 14 < a)
    (hA : parseValue (line (x.L.drop 14)) = some (.arr (aN.map NatList.numJ), line (x.L.drop a)))
    (h1 : Win (bytesU x.L) a [44, 34, 104, 105, 110, 116, 115, 34, 58]) (hab : a + 9 < b)
    (hH : parseValue (line (x.L.drop (a + 9))) = some (Hj, line (x.L.drop b)))
    (hHs : skipWs (line (x.L.drop (a + 9))) = line (x.L.drop (a + 9))) (hHv : Hj.hints? = some H)
    (h2 : Win (bytesU x.L) b [44, 34, 108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115, 34, 58, 91])
    (hbc : b + 15 < c)
    (hP : parseValue (line (x.L.drop (b + 15))) = some (.arr (pN.map NatList.numJ), line (x.L.drop c)))
    (h3 : Win (bytesU x.L) c [44, 34, 110, 97, 109, 101, 34, 58]) (hcd : c + 8 < d)
    (hN : parseValue (line (x.L.drop (c + 8))) = some (.num (N : Int), line (x.L.drop d)))
    (hNs : skipWs (line (x.L.drop (c + 8))) = line (x.L.drop (c + 8)))
    (h4 : Win (bytesU x.L) d [44, 34, 115, 97, 102, 101, 116, 121, 34, 58]) (hq : x.L[d + 10]? = some 0x22#8)
    (hde : d + 10 < e)
    (hS : parseValue (line (x.L.drop (d + 10))) = some (.str S, line (x.L.drop e)))
    (h5 : Win (bytesU x.L) e [44, 34, 116, 121, 112, 101, 34, 58]) (heg : e + 8 < g)
    (hT : parseValue (line (x.L.drop (e + 8))) = some (.num (Ty : Int), line (x.L.drop g)))
    (hTs : skipWs (line (x.L.drop (e + 8))) = line (x.L.drop (e + 8)))
    (h6 : Win (bytesU x.L) g [44, 34, 118, 97, 108, 117, 101, 34, 58]) (hgh : g + 9 < h)
    (hV : parseValue (line (x.L.drop (g + 9))) = some (.num (Vv : Int), line (x.L.drop h)))
    (hVs : skipWs (line (x.L.drop (g + 9))) = line (x.L.drop (g + 9)))
    (hnl : 0x0A#8 ∉ x.L.take h) (hps64 : ∀ v ∈ ps, v < 2 ^ 64) (sP : StandsP wi.ids 1 pN ps) (hh19 : hHeight H < 10 ^ 19)
       (hS64 : S.utf8ByteSize < 2 ^ 64)
    (hbuf : buf.length = cap) (hasl : as.length ≤ wi.c.LA.W.length) (hpsl : ps.length ≤ wi.c.LA.W.length)
    (hf : f.toNat ≤ wi.c.fuel.toNat) (hw2 : StW wi 1 N w2) (hw5 : StW wi 3 Ty w5) (hw7 : w7.toNat = hCode H)
    (hw8 : w8.toNat = hHeight H)
    (hstr : StrAt x.base x.L (defImg_td wi (lrD_td 0#64 w2 (wiZ wi).c.LA.b (BitVec.ofNat 64 ps.length) 0#64 0#64 w7
      w8 ptr (BitVec.ofNat 64 S.utf8ByteSize)) f (NatList.put (NatList.put (wiZ wi).c.LA.W 0 as) 0 ps) ps.length
      buf) ptr S)
    (hax : StW wi 3 Vv s.regs.rax.toBitVec) (hdx : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 h) :
    G_td k room dc x R ra t T rest7_td6 s (FMem32 V cap pre dc x R ra t (qw V cap pre x (defImg_td wi
      (lrD_td 0#64 w2 (wiZ wi).c.LA.b (BitVec.ofNat 64 ps.length) w5 0#64 w7 w8 ptr
        (BitVec.ofNat 64 S.utf8ByteSize)) f
      (NatList.put (NatList.put (wiZ wi).c.LA.W 0 as) 0 ps) ps.length buf)) w16 w24 (wiZ wi).c.fuel
      s.regs.rsp.toBitVec) := by
  obtain rfl := eq_ofNat_th5 hw7
  obtain rfl := eq_ofNat_th5 hw8
  have hc' := hc
  obtain ⟨hfr, hzi, hfirst, hbx, h12, hbp⟩ := hc'
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  have hlacc : LAccC cap t.regs.r14.toBitVec (wiZ wi) := hzi.2.1.2.2.2.1.2
  have hwB : WrOK s.regs.rbp.toBitVec 96 := by rw [hbp, h14]; exact hlacc.1.sub 1280 96 (by omega)
  have h65 := lf65_tie hLA hnl
  have hrd0 : RdOK s.regs.rdx.toBitVec 2 := by rw [hdx]; exact hrL.sub h 2 (by omega)
  have hWl := thmW_len_th wi as ps hasl hpsl
  unfold G_td rest7_td6
  (simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, defImg_td, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.defImg_td, thmImg_th,
      ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.thmImg_th, lrD_td, wiZ, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiZ, lr0, LImg.xcap];
   rw [← h14];
   simp only [pointsToWords64_cons, pointsToWords64_nil];
   xnormt;
   rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
  xrun hk stops ["pg_line__end"]
  refine wpS_rd_r3 (a := x.base) (L := x.L) h .W16 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun r0 => ?_)
  xrun hk stops ["pg_line__end"]
  · xcut (.rzf (defImg_td wi (lrD_td 0#64 w2 (wiZ wi).c.LA.b (BitVec.ofNat 64 ps.length)
      w5 s.regs.rax.toBitVec (BitVec.ofNat 64 (hCode H)) (BitVec.ofNat 64 (hHeight H)) ptr
      (BitVec.ofNat 64 S.utf8ByteSize)) f (NatList.put (NatList.put (wiZ wi).c.LA.W 0 as) 0 ps) ps.length buf)
      w16 w24 (wiZ wi).c.fuel)
    · exact rzf_pre_tds hc _ _ rfl hWl (by rw [hWl]; exact hpsl) hbuf rfl rfl rfl rfl rfl hdf
    · (simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, defImg_td, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.defImg_td, thmImg_th,
          ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.thmImg_th, lrD_td, wiZ, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiZ, lr0, LImg.xcap];
       rw [← h14];
       simp only [pointsToWords64_cons, pointsToWords64_nil];
       xnormt;
       rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
      xsep hm
  · have hcmp : wordOfBytes Width.W16 (List.take 2 (List.drop h x.L)) = 32125#16 := by
      assumption
    have hwz : Win (bytesU x.L) h [0x7D, 0x7D] :=
      win_cmp (w := .W16) (o := h) (n := 2) (by omega) rfl rfl hcmp (by decide)
    refine exit_end (fun m hm => ?_)
    refine hlend ⟨h + 1, [("def", .obj [("all", .arr (aN.map NatList.numJ)), ("hints", Hj),
        ("levelParams", .arr (pN.map NatList.numJ)), ("name", .num (N : Int)), ("safety", .str S),
        ("type", .num (Ty : Int)), ("value", .num (Vv : Int))])], none, .decl (.defn ⟨w2.toNat, ps, w5.toNat⟩ s.regs.rax.toBitVec.toNat H S),
        wiDef wi w2.toNat w5.toNat s.regs.rax.toBitVec.toNat H as ps f ptr S buf, w16, w24⟩ (h + 1) _ ?_ ?_
    · refine tdef_end (fregs_mv_th5 hfr rfl rfl rfl hdf) hzi hfirst ?_ ?_ h0 ha hA h1 hab hH hHs
        hHv h2 hbc hP h3 hcd hN hNs h4 hq hde hS h5 heg hT hTs h6 hgh hV hVs hwz hnl w2.isLt w5.isLt s.regs.rax.toBitVec.isLt
        hps64 hw2 hw5 hax sP hh19 hS64 hbuf hstr hasl hpsl hf
      · first
          | exact h12
          | (show s.regs.r12.toBitVec = _; exact h12)
      · show s.regs.rdx.toBitVec + 1#64 = _
        rw [hdx, addr_add_r3]
    · refine Satisfies.mono (fmem_of_fmem32_th5 (w32 := (wiZ wi).c.fuel)) ?_
      simp only [wiDef, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiDef, lrDef]
      (simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, defImg_td, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.defImg_td, thmImg_th,
          ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.thmImg_th, lrD_td, wiZ, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiZ, lr0, LImg.xcap];
       rw [← h14];
       simp only [pointsToWords64_cons, pointsToWords64_nil];
       xnormt;
       rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      xsep hm

set_option maxHeartbeats 4000000 in
/-- **Part 6.** -/
theorem p6_def : P6_def (V := V) (cap := cap) (pre := pre) := by
  intro k hk room dc hid x R ra t T hlend hend wi w16 w24 s hc aN pN as ps a b c d e g N Ty Hj H S f w2 w7 w8 ptr
    buf h0 ha hA h1 hab hH hHs hHv h2 hbc hP h3 hcd hN hNs h4 hq hde hS h5 heg hT hTs hnl hps64 sP hh19 hS64 hbuf
    hasl hpsl hf hw2 hw7 hw8 hstr hax hdx
  have hc' := hc
  obtain ⟨hfr, hzi, hfirst, hbx, h12, hbp⟩ := hc'
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  have hlacc : LAccC cap t.regs.r14.toBitVec (wiZ wi) := hzi.2.1.2.2.2.1.2
  have hwB : WrOK s.regs.rbp.toBitVec 96 := by rw [hbp, h14]; exact hlacc.1.sub 1280 96 (by omega)
  have h65 := lf65_tie hLA hnl
  have hrd0 : RdOK s.regs.rdx.toBitVec 8 := by rw [hdx]; exact hrL.sub g 8 (by omega)
  have hrd8 : RdOK (s.regs.rdx.toBitVec + 8#64) 1 := by rw [hdx, addr_add_r3]; exact hrL.sub (g + 8) 1 (by omega)
  have hrd9 : RdOK (s.regs.rdx.toBitVec + 9#64) 1 := by rw [hdx, addr_add_r3]; exact hrL.sub (g + 9) 1 (by omega)
  have hWl := thmW_len_th wi as ps hasl hpsl
  unfold G_td rest6_td
  (simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, defImg_td, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.defImg_td, thmImg_th,
      ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.thmImg_th, lrD_td, wiZ, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiZ, lr0, LImg.xcap];
   rw [← h14];
   simp only [pointsToWords64_cons, pointsToWords64_nil];
   xnormt;
   rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
  xrun hk stops ["pg_line__end"]
  refine wpS_rd_r3 (a := x.base) (L := x.L) g .W64 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun r0 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (g + 8) .W8 (addr := s.regs.rdx.toBitVec + 8#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r1 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (g + 9) .W8 (addr := s.regs.rdx.toBitVec + 9#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r2 => ?_)
  xrun hk stops ["pg_line__end"]
  all_goals try (
    xcut (.rzf (defImg_td wi (lrD_td 0#64 w2 (wiZ wi).c.LA.b (BitVec.ofNat 64 ps.length) s.regs.rax.toBitVec 0#64
      w7 w8 ptr (BitVec.ofNat 64 S.utf8ByteSize)) f (NatList.put (NatList.put (wiZ wi).c.LA.W 0 as) 0 ps)
      ps.length buf) w16 w24 (wiZ wi).c.fuel)
    · exact rzf_pre_tds hc _ _ rfl hWl (by rw [hWl]; exact hpsl) hbuf rfl rfl rfl rfl rfl hdf
    · (simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, defImg_td, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.defImg_td, thmImg_th,
          ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.thmImg_th, lrD_td, wiZ, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiZ, lr0, LImg.xcap];
       rw [← h14];
       simp only [pointsToWords64_cons, pointsToWords64_nil];
       xnormt;
       rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
      xsep hm)
  rename_i hc0 hc8 hc9
  have hy0 : Win (bytesU x.L) g [0x2C, 0x22, 0x76, 0x61, 0x6C, 0x75, 0x65, 0x22] :=
    win_cmp (w := .W64) (o := g) (n := 8) (by omega) rfl rfl hc0 (by decide)
  have hy8 : Win (bytesU x.L) (g + 8) [0x3A] :=
    win_cmp (w := .W8) (o := g + 8) (n := 1) (by omega) rfl rfl hc8 (by decide)
  have hw6 : Win (bytesU x.L) g [44, 34, 118, 97, 108, 117, 101, 34, 58] := win_app hy0 hy8
  have hws := byte_ws_tie (o := g + 9) (n := 48) (by omega) (by decide) (by decide) hc9
  have hnl9 : 0x0A#8 ∉ x.L.take (g + 9) := nolf_win_tie hw6 (by decide) hnl
  refine wpS_op32 hid hend (fun _ _ h => Runs.done (Or.inl h)) (fregs_mv_tie hfr rfl rfl rfl (by first | rfl | exact hdf)) (zimg_def_td (lr := lrD_td 0#64 w2 (wiZ wi).c.LA.b (BitVec.ofNat 64 ps.length) s.regs.rax.toBitVec 0#64 w7 w8 ptr (BitVec.ofNat 64 S.utf8ByteSize)) hzi rfl hWl (by rw [hWl]; exact hpsl) hf hbuf)
    (j := g + 9) (κ := 3) (by omega) hnl9 (by decide) (by decide) (by show s.regs.rdx.toBitVec + 9#64 = _; rw [hdx, addr_add_r3]) rfl (by intro P; xtgt) (by
      simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, defImg_td, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.defImg_td, thmImg_th,
            ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.thmImg_th, lrD_td, wiZ, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiZ, lr0, LImg.xcap]
      rw [← h14]
      simp only [pointsToWords64_cons, pointsToWords64_nil]
      xnormt
      rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp]
      xent)
    (fun s1 n v hn hdx' hst => ?_)
  have hpos := hn.pos
  exact p7_td6 hk room dc x R ra t hlend wi w16 w24 (hc_mv_tie hc (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)) h0 ha hA h1 hab hH hHs hHv h2
    hbc hP h3 hcd hN hNs h4 hq hde hS h5 heg hT hTs hw6 (by omega) hn.value hws hn.nolf hps64 sP hh19 hS64
    hbuf hasl hpsl hf hw2 hax hw7 hw8 hstr (by exact hst) (by exact hdx')

end ConLecheX86.F2.Prove.F1.Gap.PgL
