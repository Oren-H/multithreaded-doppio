import ConLecheX86.Hand.Prove.F1.PgTmplInB
import ConLecheX86.F2.Prove.F1.Gap.PgCuts
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgTmplDefsB
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgTmplTailDefsB
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgR3BaseB
import ConLecheX86.F2.Prove.F1.Gap.DecStep

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText parseNumber)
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
open ConLecheX86.Prove.F1.PsLines (Win win_cmp win_sub win_app)
variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- `lrw` of the reader's cells, the maps' image as it is. -/
abbrev lrw (w0 w1 w2 w3 w4 : BitVec 64) (wi : GImg) : GImg := ⟨ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.lrw w0 w1 w2 w3 w4 wi.toLImg, wi.ids⟩

/-- **The line `{"in":I,"num":{"i":K,"pre":P}}`**, read from the windows of its fixed bytes and the three numbers'
values: con-leche's object after its last `}` at `c + 1`. -/
theorem tnum_json_tmpl {L : List (BitVec 8)} {I K P a b c : Nat} (hL : LineAt L)
    (h0 : Win (bytesU L) 0 [123, 34, 105, 110, 34, 58]) (ha6 : 6 < a)
    (hI : parseValue (line (L.drop 6)) = some (.num (I : Int), line (L.drop a)))
    (hIs : skipWs (line (L.drop 6)) = line (L.drop 6))
    (h1 : Win (bytesU L) a [44, 34, 110, 117, 109, 34, 58, 123])
    (h2 : Win (bytesU L) (a + 8) [34, 105, 34, 58]) (hab : a + 12 < b)
    (hK : parseValue (line (L.drop (a + 12))) = some (.num (K : Int), line (L.drop b)))
    (hKs : skipWs (line (L.drop (a + 12))) = line (L.drop (a + 12)))
    (h3 : Win (bytesU L) b [44, 34, 112, 114, 101, 34, 58]) (hbc : b + 7 < c)
    (hP : parseValue (line (L.drop (b + 7))) = some (.num (P : Int), line (L.drop c)))
    (hPs : skipWs (line (L.drop (b + 7))) = line (L.drop (b + 7)))
    (h4 : Win (bytesU L) c [125, 125]) (hnl : 0x0A#8 ∉ L.take c) :
    LContA L [("in", .num (I : Int)), ("num", .obj [("i", .num (K : Int)), ("pre", .num (P : Int))])] (c + 1) ∧
      0x0A#8 ∉ L.take (c + 2) ∧ c + 2 < L.length ∧ skipWs (line (L.drop (c + 1))) = line (L.drop (c + 1)) := by
  have hc0 : L[c + 0]? = some 0x7D#8 := win_byte_tmpl h4 0 (b := 0x7D#8) rfl
  have hc1 : L[c + 1]? = some 0x7D#8 := win_byte_tmpl h4 1 (b := 0x7D#8) rfl
  rw [Nat.add_zero] at hc0
  have hn1 : 0x0A#8 ∉ L.take (c + 1) := nolf_succ_pj hnl hc0 (by decide)
  have hn2 : 0x0A#8 ∉ L.take (c + 2) := nolf_succ_pj hn1 hc1 (by decide)
  have hlen : c + 2 < L.length := lt_of_nolf_r3 hL hn2
  have nl : ∀ j, j ≤ c → 0x0A#8 ∉ L.take j := fun j hj => nolf_le_tmpl hj hnl
  have b0 : L[0 + 0]? = some 0x7B#8 := win_byte_tmpl h0 0 (b := 0x7B#8) rfl
  have b1 : L[0 + 1]? = some 0x22#8 := win_byte_tmpl h0 1 (b := 0x22#8) rfl
  have b5 : L[0 + 5]? = some 0x3A#8 := win_byte_tmpl h0 5 (b := 0x3A#8) rfl
  simp only [Nat.zero_add] at b0 b1 b5
  have w0 : skipWs (line (L.drop 0)) = line (L.drop 0) := ws_lit_tmpl b0 (by decide) rfl
  rw [List.drop_zero] at w0
  have w1 : skipWs (line (L.drop 1)) = line (L.drop 1) := ws_lit_tmpl b1 (by decide) rfl
  have w5 : skipWs (line (L.drop 5)) = line (L.drop 5) := ws_lit_tmpl b5 (by decide) rfl
  have k0 : parseStringRest (line (L.drop (1 + 1))) = some ("in", line (L.drop 5)) :=
    key_lit_tmpl sb_in_tmpl ue_in_tmpl (win_sub h0 2 ([105, 110] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl 5 (by omega))
  have s0 : LCont L [] 1 := lcont_open_pj (c0 := 0) (by rw [List.drop_zero]; exact w0) b0 w1 (by omega) (nl 1 (by omega))
  obtain ⟨m0, -⟩ := lmem_key_pj (k := "in") (c := 1) (e := 5) (c2 := 5) (cv := 6) s0 k0 b1 w5 b5 hIs (by omega)
    (nl 6 (by omega)) (by omega)
  have s1 := m0 (.num (I : Int)) a (by omega) (by omega) (nl a (by omega)) hI
  have ba : L[a + 0]? = some 0x2C#8 := win_byte_tmpl h1 0 (b := 0x2C#8) rfl
  have ba1 : L[a + 1]? = some 0x22#8 := win_byte_tmpl h1 1 (b := 0x22#8) rfl
  have ba6 : L[a + 6]? = some 0x3A#8 := win_byte_tmpl h1 6 (b := 0x3A#8) rfl
  have ba7 : L[a + 7]? = some 0x7B#8 := win_byte_tmpl h1 7 (b := 0x7B#8) rfl
  rw [Nat.add_zero] at ba
  have s2 := lconta_comma_pj s1 (ws_lit_tmpl ba (by decide) rfl) ba (ws_lit_tmpl ba1 (by decide) rfl) (by omega)
    (nl (a + 1) (by omega))
  have k1 : parseStringRest (line (L.drop (a + 1 + 1))) = some ("num", line (L.drop (a + 6))) :=
    key_lit_tmpl sb_num_tmpl ue_num_tmpl (win_sub h1 2 ([110, 117, 109] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl (a + 6) (by omega))
  obtain ⟨m1, -⟩ := lmem_key_pj (k := "num") (c := a + 1) (e := a + 6) (c2 := a + 6) (cv := a + 7) s2 k1 ba1
    (ws_lit_tmpl ba6 (by decide) rfl) ba6 (ws_lit_tmpl ba7 (by decide) rfl) (by omega) (nl (a + 7) (by omega))
    (by omega)
  have bi0 : L[a + 8 + 0]? = some 0x22#8 := win_byte_tmpl h2 0 (b := 0x22#8) rfl
  have bi3 : L[a + 8 + 3]? = some 0x3A#8 := win_byte_tmpl h2 3 (b := 0x3A#8) rfl
  rw [Nat.add_zero] at bi0
  have o0 : OCont L (a + 7) [] (a + 8) := ocont_open_pj ba7 (ws_lit_tmpl bi0 (by decide) rfl)
  have k2 : parseStringRest (line (L.drop (a + 8 + 1))) = some ("i", line (L.drop (a + 8 + 3))) :=
    key_lit_tmpl sb_i_tmpl ue_i_tmpl (win_sub h2 1 ([105] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl (a + 8 + 3) (by omega))
  obtain ⟨om0, -⟩ := omem_key_pj (k := "i") (c := a + 8) (e := a + 8 + 3) (c2 := a + 8 + 3) (cv := a + 12) o0 k2
    bi0 (ws_lit_tmpl bi3 (by decide) rfl) bi3 hKs (by omega) (nl (a + 12) (by omega)) (by omega)
  have o1 := om0 (.num (K : Int)) b (by omega) (by omega) (nl b (by omega)) hK
  have bb : L[b + 0]? = some 0x2C#8 := win_byte_tmpl h3 0 (b := 0x2C#8) rfl
  have bb1 : L[b + 1]? = some 0x22#8 := win_byte_tmpl h3 1 (b := 0x22#8) rfl
  have bb6 : L[b + 6]? = some 0x3A#8 := win_byte_tmpl h3 6 (b := 0x3A#8) rfl
  rw [Nat.add_zero] at bb
  have o2 := oconta_comma_pj o1 (ws_lit_tmpl bb (by decide) rfl) bb (ws_lit_tmpl bb1 (by decide) rfl) (by omega)
    (nl (b + 1) (by omega))
  have k3 : parseStringRest (line (L.drop (b + 1 + 1))) = some ("pre", line (L.drop (b + 6))) :=
    key_lit_tmpl sb_pre_tmpl ue_pre_tmpl (win_sub h3 2 ([112, 114, 101] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl (b + 6) (by omega))
  obtain ⟨om1, -⟩ := omem_key_pj (k := "pre") (c := b + 1) (e := b + 6) (c2 := b + 6) (cv := b + 7) o2 k3 bb1
    (ws_lit_tmpl bb6 (by decide) rfl) bb6 hPs (by omega) (nl (b + 7) (by omega)) (by omega)
  have o3 := om1 (.num (P : Int)) c (by omega) (by omega) hnl hP
  have pv := oconta_close_pj o3 (ws_lit_tmpl hc0 (by decide) rfl) hc0 hn1
  have s3 := m1 _ (c + 1) (by omega) (by omega) hn1 pv
  refine ⟨?_, hn2, hlen, ws_lit_tmpl hc1 (by decide) rfl⟩
  simpa using s3

omit [XHost] in
/-- The line `{"in":I,"num":{"i":K,"pre":P}}` decodes to the name `num P K` at index `I`. -/
theorem tnum_dec_tmpl (I K P : Nat) :
    decodeLineMembers [("in", .num (I : Int)), ("num", .obj [("i", .num (K : Int)), ("pre", .num (P : Int))])]
      none .absent = .ok (some (.in, I), .name (.num P K)) := by
  have e1 : Key.ofString "in" = .kIn := by decide +kernel
  have e2 : Key.ofString "num" = .kNum := by decide +kernel
  have e3 : Key.ofString "i" = .kI := by decide +kernel
  have e4 : Key.ofString "pre" = .kPre := by decide +kernel
  have h3 : ((3 : UInt32) &&& 3) = 3 := by decide
  simp [decodeLineMembers, decodeLineMember, e1, e2, decodeNumName, decodeObject, decodeMembers, numNameFields,
    e3, e4, Json.nat?, LinePayload.isAbsent, Field.of]
  simp only [bind, Except.bind]
  rw [if_pos h3]

set_option maxHeartbeats 4000000 in
/-- **The region `tnum`**: from `pg_line__t_num` to `pg_line__end` (the matched line) or to `pg_line__rezero`, or the
line applied. The index is a plain number (`ps_nat`), the prefix an id (`ps_id`). -/
theorem r_tnum {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat")) (hid : psIdOpC.Meets dc (Kraken.Labels.label! "ps_id"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (hlend : LendH V cap pre dc x R ra t T) (hend : EndH R t T)
    (hcall : CallH V cap pre dc x R ra t (AcPre3 V cap pre dc x t 2) cNNum T) (wi : GImg) (w16 w24 : BitVec 64)
    (i n : Nat) :
    (zcuts V cap pre room dc x R ra t).Region (fun st => Runs st.pc st.data T) (.tnum wi w16 w24 i n) := by
  xenter hk
  obtain ⟨⟨hfr, hzi, hfirst, hbx, h12, h13, hbp⟩, hwin, hdx, hi64, hnL, hnnl, iN, hpn, hown⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlineat, hrL, hstk, hdc⟩ := hfr'
  have hzi' := hzi
  obtain ⟨hpok, hpacc, hkeep⟩ := hzi'
  have hlok : LOKc cap x.p (wiI wi i) := hpok.2.2.2
  have hlacc : LAccC cap t.regs.r14.toBitVec (wiI wi i) := hpacc.2.2.2.1.2
  have hroom : 6 + n + 64 < x.L.length := room_tmpl hlineat hnnl
  have hwS : WrOK (s.regs.r14.toBitVec + 1280#64) 96 := by
    rw [h14]; exact hlacc.1.sub 1280 96 (by omega)
  have hwB : WrOK s.regs.rbp.toBitVec 96 := by rw [hbp]; exact hwS
  have hrd0 : RdOK s.regs.rdx.toBitVec 8 := by rw [hdx]; exact hrL.sub (6 + n) 8 (by omega)
  have hrd1 : RdOK (s.regs.rdx.toBitVec + 8#64) 4 := by
    rw [hdx, addr_add_r3]; exact hrL.sub (6 + n + 8) 4 (by omega)
  have hrd2 : RdOK (s.regs.rdx.toBitVec + 12#64) 1 := by
    rw [hdx, addr_add_r3]; exact hrL.sub (6 + n + 12) 1 (by omega)
  simp only [FMem, pcells_r3, LCellsC_def, LCells_def]
  rw [lr_wiI, ← h14]
  simp only [pointsToWords64_cons, pointsToWords64_nil]
  xnormt
  rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp]
  refine wpS_rd_r3 (a := x.base) (L := x.L) (6 + n) .W64 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun r0 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (6 + n + 8) .W32 (addr := s.regs.rdx.toBitVec + 8#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r1 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (6 + n + 12) .W8 (addr := s.regs.rdx.toBitVec + 12#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r2 => ?_)
  xrun hk stops ["pg_line__end"]
  all_goals try (
    xcut (.rz (wiI wi i) w16 w24)
    · exact ⟨hfr, hzi, hfirst, hbx, h12⟩
    · simp only [FMem, pcells_r3, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.lrw, lr_wiI, xcap_with_tmpl]
      rw [← h14]
      simp only [pointsToWords64_cons, pointsToWords64_nil]
      xnormt
      rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp]
      xsep hm)
  rename_i hc0 hc1 hc2
  have hw1 : Win (bytesU x.L) (6 + n) [44, 34, 110, 117, 109, 34, 58, 123] :=
    win_cmp (w := .W64) (o := 6 + n) (n := 8) (by omega) rfl rfl hc0 (by decide)
  have hw2 : Win (bytesU x.L) (6 + n + 8) [34, 105, 34, 58] :=
    win_cmp (w := .W32) (o := 6 + n + 8) (n := 4) (by omega) rfl rfl hc1 (by decide)
  have hnl8 : 0x0A#8 ∉ x.L.take (6 + n + 8) := nolf_win_tmpl hnnl hw1 (by decide)
  have hnl12 : 0x0A#8 ∉ x.L.take (6 + n + 12) := nolf_win_tmpl hnl8 hw2 (by decide)
  clear r0 r1 r2
  xcallHe (psNum_of hnat) with (⟨x.base, x.L, 6 + n + 12⟩ : NumPA) (frame := F1)
  case hd => omega
  case hmem =>
    simp only [psNumC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs => exact ⟨by show s.regs.rdx.toBitVec + 12#64 = _; rw [hdx, addr_add_r3], hlineat, hnl12, by show 6 + n + 12 ≤ x.L.length; omega⟩
  case hacc => exact hrL
  case hstk => exact stk_call_r3 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (hend a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept) (by xdrop_r3 hm')))
  case hret =>
    intro s1 hres
    obtain ⟨n2, K, hK, hdx2, hax2, hK19⟩ := hres
    simp only [psNumC]
    have hdx2 : s1.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (6 + n + 12 + n2) := hdx2
    have hax2 : s1.regs.rax.toBitVec = BitVec.ofNat 64 K := hax2
    have hn2 : 0 < n2 := hK.pos
    have hn2nl : 0x0A#8 ∉ x.L.take (6 + n + 12 + n2) := hK.nolf
    have hroom2 : 6 + n + 12 + n2 + 64 < x.L.length := room_tmpl hlineat hn2nl
    have hrd3 : RdOK s1.regs.rdx.toBitVec 4 := by rw [hdx2]; exact hrL.sub (6 + n + 12 + n2) 4 (by omega)
    have hrd4 : RdOK (s1.regs.rdx.toBitVec + 3#64) 4 := by
      rw [hdx2, addr_add_r3]; exact hrL.sub (6 + n + 12 + n2 + 3) 4 (by omega)
    have hrd5 : RdOK (s1.regs.rdx.toBitVec + 7#64) 1 := by
      rw [hdx2, addr_add_r3]; exact hrL.sub (6 + n + 12 + n2 + 7) 1 (by omega)
    xstep 1
    refine wpS_rd_r3 (a := x.base) (L := x.L) (6 + n + 12 + n2) .W32
      (addr := s1.regs.rdx.toBitVec) (by xent) (by simp only [Width.bytes]; omega) hdx2 (fun r3 => ?_)
    refine wpS_rd_r3 (a := x.base) (L := x.L) (6 + n + 12 + n2 + 3) .W32
      (addr := s1.regs.rdx.toBitVec + 3#64) (by xent) (by simp only [Width.bytes]; omega)
      (by rw [hdx2, addr_add_r3]) (fun r4 => ?_)
    refine wpS_rd_r3 (a := x.base) (L := x.L) (6 + n + 12 + n2 + 7) .W8
      (addr := s1.regs.rdx.toBitVec + 7#64) (by xent) (by simp only [Width.bytes]; omega)
      (by rw [hdx2, addr_add_r3]) (fun r5 => ?_)
    xrun hk stops ["pg_line__end"]
    all_goals try (
      xcut (.rz (lrw 0#64 (BitVec.ofNat 64 i) 0#64 s1.regs.rax.toBitVec 0#64 (wiI wi i)) w16 w24)
      · exact ⟨⟨hsp, hal, h14, h15, (by first | rfl | exact hdf), hkept, hlineat, hrL, hstk, hdc⟩,
          ⟨pok_lr_r3 hpok rfl, pacc_lr_r3 hpacc, hkeep⟩, hfirst, hbx, h12⟩
      · simp only [FMem, pcells_r3, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.lrw, lr_wiI, xcap_with_tmpl]
        rw [← h14]
        simp only [pointsToWords64_cons, pointsToWords64_nil]
        xnormt
        rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp]
        xsep hm)
    rename_i hc3 hc4 hc5
    have w3a : Win (bytesU x.L) (6 + n + 12 + n2) [44, 34, 112, 114] :=
      win_cmp (w := .W32) (o := 6 + n + 12 + n2) (n := 4) (by omega) rfl rfl hc3 (by decide)
    have w3b : Win (bytesU x.L) (6 + n + 12 + n2 + 3) [114, 101, 34, 58] :=
      win_cmp (w := .W32) (o := 6 + n + 12 + n2 + 3) (n := 4) (by omega) rfl rfl hc4 (by decide)
    have w3 : Win (bytesU x.L) (6 + n + 12 + n2) [44, 34, 112, 114, 101, 34, 58] :=
      win_app (c := [44, 34, 112, 114]) (d := [101, 34, 58]) w3a (win_sub w3b 1 [101, 34, 58] (by decide) (by decide))
    have hnl19 : 0x0A#8 ∉ x.L.take (6 + n + 12 + n2 + 7) := nolf_win_tmpl hn2nl w3 (by decide)
    clear r3 r4 r5
    xcallHe hid with (⟨x.p, x.q.img, wi.ids, x.base, x.L, 6 + n + 12 + n2 + 7, 1⟩ : IdPA) (frame := F2)
    case hd => omega
    case hmem =>
      simp only [psIdOpC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => exact hal
    case hdf => rfl
    case hargs =>
      exact ⟨by show s1.regs.rdx.toBitVec + 7#64 = _; rw [hdx2, addr_add_r3], hlineat, hnl19, by show 6 + n + 12 + n2 + 7 ≤ x.L.length; omega, Nat.le_refl 1, by show 1 ≤ 3; decide, rfl, hpok.1, KeepG.has hkeep⟩
    case hacc => exact ⟨hrL, by show WrOK s.regs.r14.toBitVec 4096; rw [h14]; exact hlacc.1, hpacc.2.2.1⟩
    case hstk => exact stk_call_r3 hsp hstk hdc
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (hend a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept)
        (by xdrop_r3 hm')))
    case hret =>
      intro s2 hres2
      obtain ⟨n3, P, hP, hst⟩ := hres2
      simp only [psIdOpC]
      have hdx3 : s2.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (6 + n + 12 + n2 + 7 + n3) := hP.rdx
      have hP := hP.num
      have hn3 : 0 < n3 := hP.pos
      have hn3nl : 0x0A#8 ∉ x.L.take (6 + n + 12 + n2 + 7 + n3) := hP.nolf
      have hroom3 : 6 + n + 12 + n2 + 7 + n3 + 64 < x.L.length := room_tmpl hlineat hn3nl
      have hrd6 : RdOK s2.regs.rdx.toBitVec 2 := by
        rw [hdx3]; exact hrL.sub (6 + n + 12 + n2 + 7 + n3) 2 (by omega)
      xstep 1
      refine wpS_rd_r3 (a := x.base) (L := x.L) (6 + n + 12 + n2 + 7 + n3) .W16 (addr := s2.regs.rdx.toBitVec) (by xent)
        (by simp only [Width.bytes]; omega) hdx3 (fun r6 => ?_)
      xrun hk stops ["pg_line__end"]
      · xcut (.rz (lrw 0#64 (BitVec.ofNat 64 i) s2.regs.rax.toBitVec s1.regs.rax.toBitVec 0#64 (wiI wi i)) w16 w24)
        · exact ⟨⟨hsp, hal, h14, h15, (by first | rfl | exact hdf), hkept, hlineat, hrL, hstk, hdc⟩,
            ⟨pok_lr_r3 hpok rfl, pacc_lr_r3 hpacc, hkeep⟩, hfirst, hbx, h12⟩
        · simp only [FMem, pcells_r3, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.lrw, lr_wiI, xcap_with_tmpl]
          rw [← h14]
          simp only [pointsToWords64_cons, pointsToWords64_nil]
          xnormt
          rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp]
          xsep hm
      · rename_i hc6 _
        have hn0 : 0 < n := by
          have := (parseValue_of_number_pj hpn).2
          simp only [List.length_drop] at this
          omega
        have hdrop : (x.L.drop 6).drop n = x.L.drop (6 + n) := by rw [List.drop_drop, Nat.add_comm]
        have hI : parseValue (line (x.L.drop 6)) = some (.num (iN : Int), line (x.L.drop (6 + n))) := by
          rw [(parseValue_of_number_pj hpn).1, line_drop_eq_pj (by simp only [List.length_drop]; omega)
            (fun h => hnnl (by rw [List.take_add]; exact List.mem_append_right _ h)), hdrop]
        have h4 : Win (bytesU x.L) (6 + n + 12 + n2 + 7 + n3) [125, 125] :=
          win_cmp (w := .W16) (o := 6 + n + 12 + n2 + 7 + n3) (n := 2) (by omega) rfl rfl hc6 (by decide)
        obtain ⟨hLC, hnlc, hlenc, hskc⟩ := tnum_json_tmpl (I := iN) (K := K) (P := P) (a := 6 + n)
          (b := 6 + n + 12 + n2) (c := 6 + n + 12 + n2 + 7 + n3) hlineat hwin (by omega) hI (ws_num_tmpl hpn)
          hw1 hw2 (by omega) hK.value hK.ws w3 (by omega) hP.value hP.ws h4 hn3nl
        have hb7 : x.L[6 + n + 12 + n2 + 7 + n3 + 1]? = some 0x7D#8 := win_byte_tmpl h4 1 rfl
        have hrdlf : RdOK (s2.regs.rdx.toBitVec + 2#64) 1 := by
          rw [hdx3, addr_add_r3]; exact hrL.sub (6 + n + 12 + n2 + 7 + n3 + 2) 1 (by omega)
        have hdecG : DecG wi.ids [("in", .num (iN : Int)), ("num", .obj [("i", .num (K : Int)), ("pre", .num (P : Int))])]
            (some (.in, i)) (.name (.num s2.regs.rax.toBitVec.toNat K)) :=
          ⟨_, _, tnum_dec_tmpl iN K P, ⟨rfl, hown⟩, congrArg (fun p => ConLeche.Frontend.NameRec.num p K) hst.word⟩
        have hpl : ∀ (wj : LImg) (w1 : BitVec 64), PlAt x.base x.L wj (ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.lrw 2#64 w1 s2.regs.rax.toBitVec s1.regs.rax.toBitVec 0#64
            (ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiI wi.toLImg i)).lr (.name (.num s2.regs.rax.toBitVec.toNat K)) := fun wj w1 =>
          plat_num_tmpl _ (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) hax2 (BitVec.isLt _) (Nat.lt_trans hK19 (by decide))
        refine wpS_rd_r3 (a := x.base) (L := x.L) (6 + n + 12 + n2 + 7 + n3 + 2) .W8 (addr := s2.regs.rdx.toBitVec + 2#64) (by xent)
          (by simp only [Width.bytes]; omega) (by rw [hdx3, addr_add_r3]) (fun r7 => ?_)
        xrun hk stops ["pg_line__end"]
        · refine exit_end fun m hm' => hlend ⟨6 + n + 12 + n2 + 7 + n3 + 1,
              [("in", .num (iN : Int)), ("num", .obj [("i", .num (K : Int)), ("pre", .num (P : Int))])],
              some (.in, i), .name (.num s2.regs.rax.toBitVec.toNat K),
              lrw 2#64 (BitVec.ofNat 64 i) s2.regs.rax.toBitVec s1.regs.rax.toBitVec 0#64 (wiI wi i), w16, w24⟩
            (6 + n + 12 + n2 + 7 + n3 + 1) _
            ⟨⟨⟨hsp, hal, h14, h15, (by first | rfl | exact hdf), hkept, hlineat, hrL, hstk, hdc⟩,
              ⟨pok_lr_r3 hpok rfl, pacc_lr_r3 hpacc, hdecG,
                ⟨fun _ _ => wn1_tmpl _ _ _ _ _ hi64, fun h => absurd h (by simp)⟩,
                (show 6 + n + 12 + n2 + 7 + n3 + 1 < x.L.length by omega),
                (show 0x0A#8 ∉ x.L.take (6 + n + 12 + n2 + 7 + n3 + 1) from nolf_le_tmpl (by omega) hnlc), hkeep⟩,
              hpl _ _, ?_⟩,
              hLC, hskc, Nat.le_refl _, (by omega), nolf_le_tmpl (by omega) hnlc, ?_⟩ ?_
          · show _ = BitVec.ofNat 64 (idxCode _ + 256 * x.fl)
            simp only [idxCode, h12, hfirst] <;> decide
          · show s2.regs.rdx.toBitVec + 1#64 = _
            rw [hdx3, addr_add_r3]
          · simp only [FMem, pcells_r3, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.lrw, lr_wiI, xcap_with_tmpl]
            rw [← h14]
            simp only [pointsToWords64_cons, pointsToWords64_nil]
            xnormt
            rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp]
            xsep hm'
        ·
          rename_i hlf0
          have hstk' := hstk
          obtain ⟨hsr, hsw⟩ := hstk'
          rw [hsp] at hsr hsw
          xrun hk stops ["pg_line__end"]
          have hlf : x.L[6 + n + 12 + n2 + 7 + n3 + 1 + 1]'(by omega) = 0x0A#8 :=
            lf_of_cmp0 (o := 6 + n + 12 + n2 + 7 + n3 + 2) (by omega) (by omega) hlf0
          have hdone := done_tail V cap pre (x := x)
            (g := ⟨6 + n + 12 + n2 + 7 + n3 + 1, [("in", .num (iN : Int)), ("num", .obj [("i", .num (K : Int)), ("pre", .num (P : Int))])], some (.in, i),
              .name (.num s2.regs.rax.toBitVec.toNat K), lrw 2#64 (BitVec.ofNat 64 i) s2.regs.rax.toBitVec s1.regs.rax.toBitVec 0#64 (wiI wi i), w16, w24⟩)
            (c1 := 6 + n + 12 + n2 + 7 + n3 + 1) hLC hskc hb7 (nolf_le_tmpl (by omega) hnlc) (by omega) hlf hdecG
            (show (2 : Nat) ≠ 0 by decide) (show (1 : Nat) = clsOf 2 by decide)
            (s16 := s2.regs.rdx.toBitVec + 3#64) (by rw [hdx3, addr_add_r3])
          refine wpS_mono (fun _ h => h) (fun a s' h => Runs.done (Or.inl h)) ?_
          refine wpS_conseq (M' := Satisfies (FMem V cap pre dc x R ra t (qw V cap pre x (lrw 2#64 (BitVec.ofNat 64 i) s2.regs.rax.toBitVec s1.regs.rax.toBitVec 0#64 (wiI wi i)))
            (s2.regs.rdx.toBitVec + 3#64) w24 s.regs.rsp.toBitVec)) (fun m hm => ?_) ?_
          · simp only [FMem, pcells_r3, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.lrw, lr_wiI, xcap_with_tmpl]
            rw [← h14]
            simp only [pointsToWords64_cons, pointsToWords64_nil]
            xnormt
            rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp]
            xsep hm
          · refine hcall ⟨6 + n + 12 + n2 + 7 + n3 + 1, [("in", .num (iN : Int)), ("num", .obj [("i", .num (K : Int)), ("pre", .num (P : Int))])], some (.in, i),
                .name (.num s2.regs.rax.toBitVec.toNat K), lrw 2#64 (BitVec.ofNat 64 i) s2.regs.rax.toBitVec s1.regs.rax.toBitVec 0#64 (wiI wi i),
                s2.regs.rdx.toBitVec + 3#64, w24⟩ _ _
              ⟨⟨⟨hsp, hal, h14, h15, (by first | rfl | exact hdf), hkept, hlineat, hrL, hstk, hdc⟩,
                ⟨pok_lr_r3 hpok rfl, pacc_lr_r3 hpacc, hdecG,
                  ⟨fun _ _ => wn1_tmpl _ _ _ _ _ hi64, fun h => absurd h (by simp)⟩,
                  (show 6 + n + 12 + n2 + 7 + n3 + 1 < x.L.length by omega),
                  (show 0x0A#8 ∉ x.L.take (6 + n + 12 + n2 + 7 + n3 + 1) from nolf_le_tmpl (by omega) hnlc), hkeep⟩,
                hpl _ _, ?r12⟩,
              hdone, rfl, by decide, hfirst, rfl, rfl, rfl⟩
            case r12 =>
              show _ = BitVec.ofNat 64 (idxCode _ + 256 * x.fl)
              simp only [idxCode, h12, hfirst] <;> decide

end ConLecheX86.F2.Prove.F1.Gap.PgL
