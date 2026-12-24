import ConLecheX86.Hand.Prove.F1.PgTmplInStrB
import ConLecheX86.F2.Prove.F1.Gap.PgCuts
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgTmplDefsB
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgR3BaseB
import ConLecheX86.F2.Prove.F1.Gap.Pg.CallId
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgR2C16TB
import ConLecheX86.Hand.Prove.F1.PgTmplInJB
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgR3C16TB
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgTmplInStrDefsB
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgTmplInStrP3B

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
variable (V : Tables2) (cap : Nat) (pre : Array DeclH) [XHost]
variable {V cap pre}
variable (V cap pre)

set_option maxHeartbeats 4000000 in
/-- **Part 2**: from the state `s` after the second call of `ps_id` returned the place of `P` (the line read up to `b`; LREC word 1 =
the place `w1` of `I`), the rest of the block `hTIn` (`rest2_tin`) reaches the head's end or a cut below `tin`'s measure. -/
theorem p2_tin {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hstr : PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (hlend : LendH V cap pre dc x R ra t T) (hend : EndH R t T) (hcall : CallH V cap pre dc x R ra t (AcPre4 V cap pre dc x t 1) cNStr T)
    (wi : GImg) (w16 w24 : BitVec 64) {s : MachineData} (hc : HC_tin dc x t wi s) {I P a b : Nat} {w1 : BitVec 64}
    (hown : ConLecheX86.Model.Renum.Own (farAt wi.ids.fs 1) I w1.toNat ∨ wi.ids.cap ≤ w1.toNat)
    (hst : ConLecheX86.Model.Renum.Stands (renAt wi.ids.m 1) (renAt wi.ids.r 1) P s.regs.rax.toBitVec.toNat)
    (h0 : Win (bytesU x.L) 0 [123, 34, 105, 110, 34, 58]) (ha6 : 6 < a)
    (hI : parseValue (line (x.L.drop 6)) = some (.num (I : Int), line (x.L.drop a)))
    (hIs : skipWs (line (x.L.drop 6)) = line (x.L.drop 6))
    (h1 : Win (bytesU x.L) a [44, 34, 115, 116, 114, 34, 58, 123])
    (h2 : Win (bytesU x.L) (a + 8) [34, 112, 114, 101, 34, 58]) (hab : a + 14 < b)
    (hP : parseValue (line (x.L.drop (a + 14))) = some (.num (P : Int), line (x.L.drop b)))
    (hPs : skipWs (line (x.L.drop (a + 14))) = line (x.L.drop (a + 14)))
    (hnl : 0x0A#8 ∉ x.L.take b)
    (hdx : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 b) :
    G_tin k room dc x R ra t T rest2_tin s
      (FMem V cap pre dc x R ra t (qw V cap pre x (lrw_tin 0#64 w1 0#64 0#64 0#64 (wiZ wi)))
        w16 w24 s.regs.rsp.toBitVec) := by
  have hc' := hc
  obtain ⟨hfr, hzi, hfirst, hbx, h12, hbp⟩ := hc'
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlineat, hrL, hstk, hdc⟩ := hfr'
  have hlok : LOKc cap x.p (wiZ wi) := hzi.1.2.2.2
  have hlacc : LAccC cap t.regs.r14.toBitVec (wiZ wi) := hzi.2.1.2.2.2.1.2
  have hL64 : x.L.length < 2 ^ 64 := hlineat.2
  have hwB : WrOK s.regs.rbp.toBitVec 96 := by rw [hbp, h14]; exact hlacc.1.sub 1280 96 (by omega)
  have hroom : b + 64 < x.L.length := room_tin hlineat hnl
  have hrd0 : RdOK s.regs.rdx.toBitVec 8 := by rw [hdx]; exact hrL.sub b 8 (by omega)
  have hzi2 : ZImg V cap pre x t (lrw_tin 0#64 w1 s.regs.rax.toBitVec 0#64 0#64 (wiZ wi)) :=
    ⟨pok_lr_r3 (wi := wiZ wi) hzi.1 rfl, pacc_lr_r3 (wi := wiZ wi) hzi.2.1, hzi.2.2⟩
  unfold G_tin rest2_tin
  tmem_tin (lrw_lr_tin 0#64 w1 0#64 0#64 0#64 (wiZ wi))
  rw [xcap_lrw_tin]
  dsimp only [ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.lrw_tin]
  xrun hk stops ["pg_line__end"]
  refine wpS_rd_r3 (a := x.base) (L := x.L) b .W64 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun r0 => ?_)
  xrun hk stops ["pg_line__end"]
  · xcut (.rz (lrw_tin 0#64 w1 s.regs.rax.toBitVec 0#64 0#64 (wiZ wi)) w16 w24)
    · exact ⟨⟨hsp, hal, h14, h15, hdf, hkept, hlineat, hrL, hstk, hdc⟩, hzi2, hfirst, hbx, h12⟩
    · tmem_tin (lrw_lr_tin 0#64 w1 s.regs.rax.toBitVec 0#64 0#64 (wiZ wi))
      rw [xcap_lrw_tin]
      dsimp only [ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.lrw_tin]
      xsep hm
  rename_i hcs
  have hws : Win (bytesU x.L) b [44, 34, 115, 116, 114, 34, 58, 34] :=
    win_cmp (w := .W64) (o := b) (n := 8) (v := 2466321620914086444#64) (by omega) rfl rfl hcs (by decide)
  have hq : x.L[b + 7]? = some 0x22#8 := win_byte_tin hws 7 rfl
  have hw3 : Win (bytesU x.L) b [44, 34, 115, 116, 114, 34, 58] := by
    have h := win_sub hws 0 [44, 34, 115, 116, 114, 34, 58] (by decide) (by decide)
    rw [Nat.add_zero] at h
    exact h
  have hnl7 : 0x0A#8 ∉ x.L.take (b + 7) := nolf_win_tin hnl hw3 (by decide)
  have hnl8 : 0x0A#8 ∉ x.L.take (b + 8) := nolf_win_tin hnl hws (by decide)
  have hstrL := strL_r2 hstr
  simp only [ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def]
  rw [lend_split_r3 x.base x.L (j := b + 8) (by omega)]
  xcallHe hstrL with (⟨x.base + BitVec.ofNat 64 (b + 8), x.L.drop (b + 8), s.regs.rbp.toBitVec + 24#64,
    0#64, 0#64, s.regs.r14.toBitVec, (wiZ wi).sbase, (wiZ wi).sbuf, cap⟩ : PsStrC16.StrArgs) (frame := fr1)
  case hd => omega
  case hmem =>
    simp only [strLC_r2, lendC, strOwn_r2, strQ_r2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, rfl, rfl, ObjList.lineInv_drop ⟨by obtain ⟨⟨e, he, hlen⟩, h64⟩ := hlineat; exact ⟨e, he, by omega⟩,
      hL64⟩ hnl8, hlok.sbuf, hlok.cap28⟩
    show s.regs.rdx.toBitVec + 8#64 = _
    rw [hdx, addr_add_r3]
  case hacc =>
    have hW := hlacc.1
    rw [← h14] at hW
    have e24 : s.regs.rbp.toBitVec + 24#64 = s.regs.r14.toBitVec + 1304#64 := by
      rw [hbp, BitVec.add_assoc]; rfl
    refine ⟨?_, hlacc.2.2.2.2.2.2, ?_, ?_, hlacc.2.2.1, ?_⟩
    · rw [List.length_drop]; exact hrL.sub (b + 8) (x.L.length - (b + 8)) (by omega)
    · exact RdOK.of_wr (hW.sub 1616 8 (by omega))
    · rw [e24]; exact hW.sub 1304 16 (by omega)
    · exact RdOK.of_wr (hW.sub 2176 8 (by omega))
  case hstk => exact stk_call_r3 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    simp only [strLC_r2, lendC, PsStrC16.psStrC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hends
    have hg : ConLecheX86.Prove.Exit.GiveUpAt s a' s' := by
      obtain ⟨g1, g2, g3, g4, g5⟩ := hends
      exact ⟨g1, g2, g3, g4, g5⟩
    exact Runs.done (Or.inl (hend a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hg h14 h15 hkept) (by xdrop_r3 hm')))
  case hret =>
    intro s' hres
    simp only [strLC_r2, lendC, strQ'_r2]
    refine wpS_open2o_r2 (fun ptr buf' hsr => ?_)
    obtain ⟨nS, str, hdxS, haxS, hn0, hnL, hnl2, hps, hpv, hsat⟩ :=
      str_step_r2 (wi := wiS_tin wi 1#64 w1 s.regs.rax.toBitVec ptr 0#64 buf') (a := b + 7) rfl rfl (by omega) hq hnl7 hsr rfl rfl
    have hsat' : StrAt x.base x.L (wiS_tin wi 1#64 w1 s.regs.rax.toBitVec ptr
        (BitVec.ofNat 64 str.utf8ByteSize) buf') ptr str := hsat
    have haxS' : s'.regs.rax.toBitVec = BitVec.ofNat 64 str.utf8ByteSize := haxS
    have hdxS' : s'.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (b + 8) + BitVec.ofNat 64 nS := hdxS
    have hsb' : buf'.length = cap := by
      obtain ⟨n', str', -, hwh⟩ := hsr
      rcases hwh with ⟨-, hb, -⟩ | ⟨-, hb, -⟩
      · rw [hb]; exact hlok.sbuf
      · exact hb
    have hsz := strAt_size_r2 hsat hL64 hsb' hlok.cap28
    refine wpS_ent_tin ?_ (p3_tin hk room dc x R ra t hlend hend hcall wi w16 w24 ?_ hown hst hsz hsb' h0 ha6
      hI hIs h1 h2 hab hP hPs hw3 hq (by omega) hpv hnl2 hsat' ?_)
    · tmem_tin (lr_wiS_tin wi 0#64 w1 s.regs.rax.toBitVec ptr (BitVec.ofNat 64 str.utf8ByteSize) buf')
      rw [xcap_wiS_tin]
      dsimp only [ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiS_tin]
      simp only [ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def]
      rw [lend_split_r3 x.base x.L (j := b + 8) (by omega)]
      simp only [strOwn_r2, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc,
        BitVec.reduceAdd, Reg64s.get64, afterCall, LImg.xcap]
      rw [haxS']
      try rw [eight_tin]
      xent
    · exact ⟨⟨hsp, hal, h14, h15, rfl, hkept, hlineat, hrL, hstk, hdc⟩, hzi, hfirst, hbx, h12, hbp⟩
    · show s'.regs.rdx.toBitVec = _
      rw [hdxS', addr_add_r3]

set_option maxHeartbeats 4000000 in
/-- **The region at `pg_line__t_in`.** -/
theorem r_tin {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hid : psIdOpC.Meets dc (Kraken.Labels.label! "ps_id")) (hown : psIdOwnC.Meets dc (Kraken.Labels.label! "ps_id"))
    (hstr : PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (hlend : LendH V cap pre dc x R ra t T) (hend : EndH R t T) (hcall : CallH V cap pre dc x R ra t (AcPre4 V cap pre dc x t 1) cNStr T)
    (wi : GImg) (w16 w24 : BitVec 64) :
    (zcuts V cap pre room dc x R ra t).Region (fun st => Runs st.pc st.data T) (.tin wi w16 w24) := by
  xenter hk
  obtain ⟨⟨hfr, hzi, hfirst, hbx, h12, h13, hbp⟩, hwin⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlineat, hrL, hstk, hdc⟩ := hfr'
  have hzi' := hzi
  obtain ⟨hpok, hpacc, hkeep⟩ := hzi'
  have hlok : LOKc cap x.p (wiZ wi) := hpok.2.2.2
  have hlacc : LAccC cap t.regs.r14.toBitVec (wiZ wi) := hpacc.2.2.2.1.2
  have hroom : 0 + 64 < x.L.length := room_tin hlineat (by simp)
  have hwS : WrOK (s.regs.r14.toBitVec + 1280#64) 96 := by
    rw [h14]; exact hlacc.1.sub 1280 96 (by omega)
  have hwB : WrOK s.regs.rbp.toBitVec 96 := by rw [hbp]; exact hwS
  have hrd0 : RdOK (s.regs.rbx.toBitVec + 4#64) 2 := by rw [hbx]; exact hrL.sub 4 2 (by omega)
  have hrd1 : RdOK (s.regs.rbx.toBitVec + 6#64) 1 := by rw [hbx]; exact hrL.sub 6 1 (by omega)
  simp only [FMem, pcells_r3, LCellsC_def, LCells_def]
  rw [lr_wiZ_tin, ← h14]
  simp only [pointsToWords64_cons, pointsToWords64_nil]
  xnormt
  rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp]
  refine wpS_rd_r3 (a := x.base) (L := x.L) 4 .W16 (addr := s.regs.rbx.toBitVec + 4#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hbx]) (fun r0 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) 6 .W8 (addr := s.regs.rbx.toBitVec + 6#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hbx]) (fun r1 => ?_)
  xrun hk stops ["pg_line__end"]
  · xcut (.gen wi w16 w24)
    · exact ⟨hfr, hzi, hbx, by rw [h12, hfirst]⟩
    · tmem_tin lr_wiZ_tin
      xsep hm
  · xcut (.gen wi w16 w24)
    · exact ⟨hfr, hzi, hbx, by rw [h12, hfirst]⟩
    · tmem_tin lr_wiZ_tin
      xsep hm
  rename_i hc0 hc1
  have hw4 : Win (bytesU x.L) 4 [34, 58] :=
    win_cmp (w := .W16) (o := 4) (n := 2) (by omega) rfl rfl hc0 (by decide)
  have hnl4 : 0x0A#8 ∉ x.L.take (0 + 4) := nolf_win_tin (by simp) hwin (by decide)
  have hnl6 : 0x0A#8 ∉ x.L.take 6 := nolf_win_tin hnl4 hw4 (by decide)
  clear r0 r1
  refine wpS_own hown hend (fun _ _ h => Runs.done (Or.inl h)) (wi := wiZ wi) (w16 := w16) (w24 := w24)
    ⟨hsp, hal, h14, h15, hdf, hkept, hlineat, hrL, hstk, hdc⟩ hzi (j := 6) (κ := 1) (by omega) hnl6 (by decide) (by decide)
    (by show s.regs.rbx.toBitVec + 6#64 = _; rw [hbx]) rfl (by intro P; xtgt) (by tmem_tin lr_wiZ_tin; xent) (fun s1 n I i hI hdx1 hs hz hon => ?_)
  have hzw : ZImg V cap pre x t (wiZ ⟨wi.toLImg, i⟩) := hz
  have hon' : ConLecheX86.Model.Renum.Own (farAt (⟨wi.toLImg, i⟩ : GImg).ids.fs 1) I s1.regs.rax.toBitVec.toNat ∨ (⟨wi.toLImg, i⟩ : GImg).ids.cap ≤ s1.regs.rax.toBitVec.toNat := hon
  show wpS _ _ _ _ (Satisfies (FMem V cap pre dc x R ra t (qw V cap pre x (wiZ ⟨wi.toLImg, i⟩)) w16 w24 s.regs.rsp.toBitVec))
  generalize (⟨wi.toLImg, i⟩ : GImg) = wj at hzw hon' ⊢
  obtain ⟨q, hq⟩ : ∃ q, q = s1.regs.rax.toBitVec.toNat := ⟨_, rfl⟩
  have hq64 : q < 2 ^ 64 := by rw [hq]; exact BitVec.isLt _
  have hax1 : s1.regs.rax.toBitVec = BitVec.ofNat 64 q := by rw [hq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [← hq] at hon'
  have hn0 := hI.pos
  have hnl6n := hI.nolf
  have hroom1 : 6 + n + 64 < x.L.length := room_tin hlineat hnl6n
  have hrd2 : RdOK s1.regs.rdx.toBitVec 8 := by rw [hdx1]; exact hrL.sub (6 + n) 8 (by omega)
  have hrd3 : RdOK (s1.regs.rdx.toBitVec + 8#64) 4 := by rw [hdx1, addr_add_r3]; exact hrL.sub (6 + n + 8) 4 (by omega)
  have hrd4 : RdOK (s1.regs.rdx.toBitVec + 12#64) 2 := by rw [hdx1, addr_add_r3]; exact hrL.sub (6 + n + 12) 2 (by omega)
  have hrd5 : RdOK (s1.regs.rdx.toBitVec + 14#64) 1 := by rw [hdx1, addr_add_r3]; exact hrL.sub (6 + n + 14) 1 (by omega)
  have hziI : ZImg V cap pre x t (wiI wj q) :=
    ⟨pok_lr_r3 (wi := wiZ wj) (lr' := lr1 q) hzw.1 rfl, pacc_lr_r3 (wi := wiZ wj) (lr' := lr1 q) hzw.2.1, hzw.2.2⟩
  tmem_tin lr_wiZ_tin
  xrun hk
  refine wpS_rd_r3 (a := x.base) (L := x.L) (6 + n) .W64 (addr := s1.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx1 (fun r2 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (6 + n + 8) .W32 (addr := s1.regs.rdx.toBitVec + 8#64)
    (by xent) (by simp only [Width.bytes]; omega) (by rw [hdx1, addr_add_r3]) (fun r3 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (6 + n + 12) .W16 (addr := s1.regs.rdx.toBitVec + 12#64)
    (by xent) (by simp only [Width.bytes]; omega) (by rw [hdx1, addr_add_r3]) (fun r4 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (6 + n + 14) .W8 (addr := s1.regs.rdx.toBitVec + 14#64)
    (by xent) (by simp only [Width.bytes]; omega) (by rw [hdx1, addr_add_r3]) (fun r5 => ?_)
  xrun hk stops ["pg_line__end"]
  · xcut (.tnum wj w16 w24 q n)
    · exact ⟨⟨⟨hsp, hal, h14, h15, rfl, hkept, hlineat, hrL, hstk, hdc⟩, hziI, hfirst, hbx, h12, h13, hbp⟩,
        win_app hwin hw4, hdx1, hq64, hI.le, hnl6n, I, by rw [hI.number, line_drop_eq_pj (by simp only [List.length_drop]; have := hI.le; omega)
          (fun h => hnl6n (by rw [List.take_add]; exact List.mem_append_right _ h)), List.drop_drop], hon'⟩
    · tmem_tin lr_wiI_tin
      rw [hax1] at hm
      rw [xcap_wiI_tin]
      dsimp only [ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiI]
      xsep hm
  all_goals try (
    xcut (.rz (wiI wj q) w16 w24)
    · exact ⟨⟨hsp, hal, h14, h15, rfl, hkept, hlineat, hrL, hstk, hdc⟩, hziI, hfirst, hbx, h12⟩
    · tmem_tin lr_wiI_tin
      rw [hax1] at hm
      rw [xcap_wiI_tin]
      dsimp only [ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiI]
      xsep hm)
  rename_i hc2 hc3 hc4 hc5
  have hwa : Win (bytesU x.L) (6 + n) [44, 34, 115, 116, 114, 34, 58, 123] :=
    win_cmp (w := .W64) (n := 8) (v := 8879447490289672748#64) (by omega) rfl rfl hc2 (by decide)
  have hwb : Win (bytesU x.L) (6 + n + 8) [34, 112, 114, 101] :=
    win_cmp (w := .W32) (n := 4) (v := 1701998626#32) (by omega) rfl rfl hc3 (by decide)
  have hwc : Win (bytesU x.L) (6 + n + 8 + 4) [34, 58] :=
    win_cmp (w := .W16) (n := 2) (v := 14882#16) (by omega) rfl rfl hc4 (by decide)
  have hnla : 0x0A#8 ∉ x.L.take (6 + n + 8) := nolf_win_tin hnl6n hwa (by decide)
  have hnlb : 0x0A#8 ∉ x.L.take (6 + n + 8 + 4) := nolf_win_tin hnla hwb (by decide)
  have hnl20 : 0x0A#8 ∉ x.L.take (6 + n + 14) := nolf_win_tin hnlb hwc (by decide)
  have hroom2 : 6 + n + 14 + 64 < x.L.length := room_tin hlineat hnl20
  clear r2 r3 r4 r5
  refine wpS_op hid hend (fun _ _ h => Runs.done (Or.inl h)) (wi := lrw_tin 0#64 (BitVec.ofNat 64 q) 0#64 0#64 0#64 (wiZ wj)) (w16 := w16) (w24 := w24)
    ⟨hsp, hal, h14, h15, rfl, hkept, hlineat, hrL, hstk, hdc⟩
    ⟨pok_lr_r3 (wi := wiZ wj) hzw.1 rfl, pacc_lr_r3 (wi := wiZ wj) hzw.2.1, hzw.2.2⟩ (j := 6 + n + 14) (κ := 1) (by omega) hnl20 (by decide) (by decide)
    (by show s1.regs.rdx.toBitVec + 14#64 = _; rw [hdx1, addr_add_r3]) rfl (by intro P; xtgt) (by
      tmem_tin (lrw_lr_tin 0#64 (BitVec.ofNat 64 q) 0#64 0#64 0#64 (wiZ wj))
      rw [xcap_lrw_tin, hax1]
      dsimp only [ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.lrw_tin]
      xent) (fun s2 n2 P hP hdx2 hst => ?_)
  have hn2 := hP.pos
  refine p2_tin V cap pre hk room dc hstr x R ra t hlend hend hcall wj w16 w24 (w1 := BitVec.ofNat 64 q) ?_ ?_ ?_ (win_app hwin hw4) (by omega) hI.value hI.ws hwa
    (win_app hwb hwc) (by omega) hP.value hP.ws hP.nolf ?_
  · exact ⟨⟨hsp, hal, h14, h15, rfl, hkept, hlineat, hrL, hstk, hdc⟩, hzw, hfirst, hbx, h12, hbp⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq64]; exact hon'
  · exact hst
  · exact hdx2

end ConLecheX86.F2.Prove.F1.Gap.PgL
