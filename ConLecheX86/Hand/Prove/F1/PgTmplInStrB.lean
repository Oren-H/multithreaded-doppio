import ConLecheX86.Hand.Prove.F1.PgTmplCode
import ConLecheX86.Hand.Prove.F1.PgTmplDefsB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16B
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR3C16TB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR2C16TB
import ConLecheX86.Prove.F1.SkipWs
import ConLecheX86.Prove.F1.PsNat
import ConLecheX86.Prove.F1.PsStrC16
import ConLecheX86.Prove.F1.NatList
import ConLecheX86.Prove.F1.PiBool
import ConLecheX86.Prove.F1.PsLinesFast
import ConLecheX86.Prove.F1.PgJson
import ConLecheX86.Prove.F1.PgKeys
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PgViewC
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLeche.Verify.Scan.Proof.Objects

import ConLecheX86.Hand.Prove.F1.PgTmplInJB
import ConLecheX86.Hand.Prove.F1.PgTmplInStrDefsB
import ConLecheX86.Hand.Prove.F1.PgTmplInStrP3B
import ConLecheX86.F2.Prove.F1.PgViewCB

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

open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LOKc.toLOK LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (Win win_cmp win_sub win_app)

variable (V : Tables2) (cap : Nat) (pre : Array DeclH) [XHost]
variable {V cap pre}

variable (V cap pre)

omit [XHost] in
/-- The literal 8 of the callee frame's stack words, in the frame's form. -/
theorem eight_tin : (8 : BitVec 64) = 8#64 := rfl

set_option maxHeartbeats 4000000 in
/-- **Part 2**: from the state `s` after the second `ps_nat` returned `P` (the line read up to `b`; LREC word 1 =
`I`), the rest of the block `hTIn` (`rest2_tin`) reaches the head's end or a cut below `tin`'s measure. -/
theorem p2_tin {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) (room : Room) (dc : Nat)
    (hstr : PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (hlend : LendH V cap pre dc x R ra t T) (hend : EndH R t T) (hcall : CallH V cap pre dc x R ra t (AcPre4 V cap pre dc x t 1) cNStr T)
    (wi : LImg) (w16 w24 : BitVec 64) {s : MachineData} (hc : HC_tin dc x t wi s) {I P a b : Nat}
    (hI19 : I < 10 ^ 19) (hP19 : P < 10 ^ 19)
    (h0 : Win (bytesU x.L) 0 [123, 34, 105, 110, 34, 58]) (ha6 : 6 < a)
    (hI : parseValue (line (x.L.drop 6)) = some (.num (I : Int), line (x.L.drop a)))
    (hIs : skipWs (line (x.L.drop 6)) = line (x.L.drop 6))
    (h1 : Win (bytesU x.L) a [44, 34, 115, 116, 114, 34, 58, 123])
    (h2 : Win (bytesU x.L) (a + 8) [34, 112, 114, 101, 34, 58]) (hab : a + 14 < b)
    (hP : parseValue (line (x.L.drop (a + 14))) = some (.num (P : Int), line (x.L.drop b)))
    (hPs : skipWs (line (x.L.drop (a + 14))) = line (x.L.drop (a + 14)))
    (hnl : 0x0A#8 ∉ x.L.take b)
    (hax : s.regs.rax.toBitVec = BitVec.ofNat 64 P) (hdx : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 b) :
    G_tin k room dc x R ra t T rest2_tin s
      (FMem V cap pre dc x R ra t (qw V cap pre x (lrw_tin 0#64 (BitVec.ofNat 64 I) 0#64 0#64 0#64 (wiZ wi)))
        w16 w24 s.regs.rsp.toBitVec) := by
  have hc' := hc
  obtain ⟨hfr, hzi, hfirst, hbx, h12, hbp⟩ := hc'
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlineat, hrL, hstk, hdc⟩ := hfr'
  have hlok : LOKc cap x.p (wiZ wi) := hzi.1.2.2.2
  have hlacc : LAccC cap t.regs.r14.toBitVec (wiZ wi) := hzi.2.1.2.2.2.2
  have hL64 : x.L.length < 2 ^ 64 := hlineat.2
  have hwB : WrOK s.regs.rbp.toBitVec 96 := by rw [hbp, h14]; exact hlacc.1.sub 1280 96 (by omega)
  have hroom : b + 64 < x.L.length := room_tin hlineat hnl
  have hrd0 : RdOK s.regs.rdx.toBitVec 8 := by rw [hdx]; exact hrL.sub b 8 (by omega)
  have hzi2 : ZImg V cap pre x t (lrw_tin 0#64 (BitVec.ofNat 64 I) (BitVec.ofNat 64 P) 0#64 0#64 (wiZ wi)) :=
    ⟨pok_lr_r3 (wi := wiZ wi) hzi.1 rfl, pacc_lr_r3 (wi := wiZ wi) hzi.2.1, hzi.2.2⟩
  unfold G_tin rest2_tin
  tmem_tin (lrw_lr_tin 0#64 (BitVec.ofNat 64 I) 0#64 0#64 0#64 (wiZ wi))
  rw [xcap_lrw_tin]
  dsimp only [lrw_tin]
  xrun hk stops ["pg_line__end"]
  refine wpS_rd_r3 (a := x.base) (L := x.L) b .W64 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun r0 => ?_)
  xrun hk stops ["pg_line__end"]
  · xcut (.rz (lrw_tin 0#64 (BitVec.ofNat 64 I) (BitVec.ofNat 64 P) 0#64 0#64 (wiZ wi)) w16 w24)
    · exact ⟨⟨hsp, hal, h14, h15, hdf, hkept, hlineat, hrL, hstk, hdc⟩, hzi2, hfirst, hbx, h12⟩
    · tmem_tin (lrw_lr_tin 0#64 (BitVec.ofNat 64 I) (BitVec.ofNat 64 P) 0#64 0#64 (wiZ wi))
      rw [xcap_lrw_tin]
      dsimp only [lrw_tin]
      rw [hax] at hm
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
      str_step_r2 (wi := wiS_tin wi 1#64 (BitVec.ofNat 64 I) (BitVec.ofNat 64 P) ptr 0#64 buf') (a := b + 7) rfl rfl (by omega) hq hnl7 hsr rfl rfl
    have hsat' : StrAt x.base x.L (wiS_tin wi 1#64 (BitVec.ofNat 64 I) (BitVec.ofNat 64 P) ptr
        (BitVec.ofNat 64 str.utf8ByteSize) buf') ptr str := hsat
    have haxS' : s'.regs.rax.toBitVec = BitVec.ofNat 64 str.utf8ByteSize := haxS
    have hdxS' : s'.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (b + 8) + BitVec.ofNat 64 nS := hdxS
    have hsb' : buf'.length = cap := by
      obtain ⟨n', str', -, hwh⟩ := hsr
      rcases hwh with ⟨-, hb, -⟩ | ⟨-, hb, -⟩
      · rw [hb]; exact hlok.sbuf
      · exact hb
    have hsz := strAt_size_r2 hsat hL64 hsb' hlok.cap28
    refine wpS_ent_tin ?_ (p3_tin hk room dc x R ra t hlend hend hcall wi w16 w24 ?_ hI19 hP19 hsz hsb' h0 ha6
      hI hIs h1 h2 hab hP hPs hw3 hq (by omega) hpv hnl2 hsat' ?_)
    · tmem_tin (lr_wiS_tin wi 0#64 (BitVec.ofNat 64 I) (BitVec.ofNat 64 P) ptr (BitVec.ofNat 64 str.utf8ByteSize) buf')
      rw [xcap_wiS_tin]
      dsimp only [wiS_tin]
      simp only [ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def]
      rw [lend_split_r3 x.base x.L (j := b + 8) (by omega)]
      simp only [strOwn_r2, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc,
        BitVec.reduceAdd, Reg64s.get64, afterCall, LImg.xcap]
      rw [haxS', hax]
      try rw [eight_tin]
      xent
    · exact ⟨⟨hsp, hal, h14, h15, rfl, hkept, hlineat, hrL, hstk, hdc⟩, hzi, hfirst, hbx, h12, hbp⟩
    · show s'.regs.rdx.toBitVec = _
      rw [hdxS', addr_add_r3]

set_option maxHeartbeats 4000000 in
/-- **The region at `pg_line__t_in`.** -/
theorem r_tin {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) (room : Room) (dc : Nat)
    (hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (hstr : PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (hlend : LendH V cap pre dc x R ra t T) (hend : EndH R t T) (hcall : CallH V cap pre dc x R ra t (AcPre4 V cap pre dc x t 1) cNStr T)
    (wi : LImg) (w16 w24 : BitVec 64) :
    (zcuts V cap pre room dc x R ra t).Region (fun st => Runs st.pc st.data T) (.tin wi w16 w24) := by
  xenter hk
  obtain ⟨⟨hfr, hzi, hfirst, hbx, h12, h13, hbp⟩, hwin⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlineat, hrL, hstk, hdc⟩ := hfr'
  have hzi' := hzi
  obtain ⟨hpok, hpacc, hkeep⟩ := hzi'
  have hlok : LOKc cap x.p (wiZ wi) := hpok.2.2.2
  have hlacc : LAccC cap t.regs.r14.toBitVec (wiZ wi) := hpacc.2.2.2.2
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
  rw [lend_split_r3 x.base x.L (j := 6) (by omega)]
  xcallHe hnat with (⟨x.base + BitVec.ofNat 64 6, x.L.drop 6⟩ : LineArgs) (frame := F1)
  case hd => omega
  case hmem =>
    simp only [PsNat.psNatC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, lineInv_drop_r3 hlineat hnl6⟩
    show s.regs.rbx.toBitVec + 6#64 = _
    rw [hbx]
  case hacc => exact rd_drop_r3 hrL (by omega)
  case hstk => exact stk_call_r3 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (hend a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept) (by xdrop_r3 hm')))
  case hret =>
    intro s1 hres
    obtain ⟨hnr, hrsi, hrdi, -, -, -, -⟩ := hres
    simp only [PsNat.psNatC]
    have hnr' : PsNat.NatRes ⟨x.base + BitVec.ofNat 64 6, x.L.drop 6⟩ s1.regs.rax.toBitVec s1.regs.rdx.toBitVec := hnr
    obtain ⟨n, I, hdx, hax, hI19, hnL, hnnl, hpn⟩ := hnr'
    have hdx1 : s1.regs.rdx.toBitVec = x.base + 6#64 + BitVec.ofNat 64 n := hdx
    have hax1 : s1.regs.rax.toBitVec = BitVec.ofNat 64 I := hax
    obtain ⟨hn0, hnL6, hnl6n, hpvI⟩ := nat_facts_tin (a := 6) (by omega) hnl6 hnL hnnl hpn
    have hroom1 : 6 + n + 64 < x.L.length := room_tin hlineat hnl6n
    have ha8 : s1.regs.rdx.toBitVec + 8#64 = x.base + 6#64 + BitVec.ofNat 64 (n + 8) := by
      rw [hdx1, BitVec.add_assoc (x.base + 6#64) (BitVec.ofNat 64 n) 8#64, BitVec.ofNat_add_ofNat]
    have ha12 : s1.regs.rdx.toBitVec + 12#64 = x.base + 6#64 + BitVec.ofNat 64 (n + 12) := by
      rw [hdx1, BitVec.add_assoc (x.base + 6#64) (BitVec.ofNat 64 n) 12#64, BitVec.ofNat_add_ofNat]
    have ha14 : s1.regs.rdx.toBitVec + 14#64 = x.base + 6#64 + BitVec.ofNat 64 (n + 14) := by
      rw [hdx1, BitVec.add_assoc (x.base + 6#64) (BitVec.ofNat 64 n) 14#64, BitVec.ofNat_add_ofNat]
    have hrdL : RdOK (x.base + 6#64) (x.L.drop 6).length := rd_drop_r3 hrL (i := 6) (by omega)
    have hrd2 : RdOK s1.regs.rdx.toBitVec 8 := by
      rw [hdx1]; exact hrdL.sub n 8 (by simp only [List.length_drop]; omega)
    have hrd3 : RdOK (s1.regs.rdx.toBitVec + 8#64) 4 := by
      rw [ha8]; exact hrdL.sub (n + 8) 4 (by simp only [List.length_drop]; omega)
    have hrd4 : RdOK (s1.regs.rdx.toBitVec + 12#64) 2 := by
      rw [ha12]; exact hrdL.sub (n + 12) 2 (by simp only [List.length_drop]; omega)
    have hrd5 : RdOK (s1.regs.rdx.toBitVec + 14#64) 1 := by
      rw [ha14]; exact hrdL.sub (n + 14) 1 (by simp only [List.length_drop]; omega)
    xrun hk
    refine wpS_rd_r3 (a := x.base + 6#64) (L := x.L.drop 6) n .W64 (addr := s1.regs.rdx.toBitVec) (by xent)
      (by simp only [Width.bytes, List.length_drop]; omega) hdx1 (fun r2 => ?_)
    refine wpS_rd_r3 (a := x.base + 6#64) (L := x.L.drop 6) (n + 8) .W32 (addr := s1.regs.rdx.toBitVec + 8#64)
      (by xent) (by simp only [Width.bytes, List.length_drop]; omega) ha8 (fun r3 => ?_)
    refine wpS_rd_r3 (a := x.base + 6#64) (L := x.L.drop 6) (n + 12) .W16 (addr := s1.regs.rdx.toBitVec + 12#64)
      (by xent) (by simp only [Width.bytes, List.length_drop]; omega) ha12 (fun r4 => ?_)
    refine wpS_rd_r3 (a := x.base + 6#64) (L := x.L.drop 6) (n + 14) .W8 (addr := s1.regs.rdx.toBitVec + 14#64)
      (by xent) (by simp only [Width.bytes, List.length_drop]; omega) ha14 (fun r5 => ?_)
    have hziI : ZImg V cap pre x t (wiI wi I) :=
      ⟨pok_lr_r3 (wi := wiZ wi) (lr' := lr1 I) hzi.1 rfl, pacc_lr_r3 (wi := wiZ wi) (lr' := lr1 I) hzi.2.1, hzi.2.2⟩
    have hdx6 : s1.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (6 + n) := by rw [hdx1, addr_add_r3]
    xrun hk stops ["pg_line__end"]
    · xcut (.tnum wi w16 w24 I n)
      · exact ⟨⟨⟨hsp, hal, h14, h15, rfl, hkept, hlineat, hrL, hstk, hdc⟩, hziI, hfirst, hbx, h12, h13, hbp⟩,
          win_app hwin hw4, hdx6, hI19, hnL6, hnl6n, hpn⟩
      · tmem_tin lr_wiI_tin
        rw [lend_split_r3 x.base x.L (j := 6) (by omega)]
        xnormt
        rw [hax1] at hm
        rw [xcap_wiI_tin]
        dsimp only [wiI]
        xsep hm
    · xcut (.rz (wiI wi I) w16 w24)
      · exact ⟨⟨hsp, hal, h14, h15, rfl, hkept, hlineat, hrL, hstk, hdc⟩, hziI, hfirst, hbx, h12⟩
      · tmem_tin lr_wiI_tin
        rw [lend_split_r3 x.base x.L (j := 6) (by omega)]
        xnormt
        rw [hax1] at hm
        rw [xcap_wiI_tin]
        dsimp only [wiI]
        xsep hm
    · xcut (.rz (wiI wi I) w16 w24)
      · exact ⟨⟨hsp, hal, h14, h15, rfl, hkept, hlineat, hrL, hstk, hdc⟩, hziI, hfirst, hbx, h12⟩
      · tmem_tin lr_wiI_tin
        rw [lend_split_r3 x.base x.L (j := 6) (by omega)]
        xnormt
        rw [hax1] at hm
        rw [xcap_wiI_tin]
        dsimp only [wiI]
        xsep hm
    · xcut (.rz (wiI wi I) w16 w24)
      · exact ⟨⟨hsp, hal, h14, h15, rfl, hkept, hlineat, hrL, hstk, hdc⟩, hziI, hfirst, hbx, h12⟩
      · tmem_tin lr_wiI_tin
        rw [lend_split_r3 x.base x.L (j := 6) (by omega)]
        xnormt
        rw [hax1] at hm
        rw [xcap_wiI_tin]
        dsimp only [wiI]
        xsep hm
    rename_i hc2 hc3 hc4 hc5
    have hwa : Win (bytesU x.L) (6 + n) [44, 34, 115, 116, 114, 34, 58, 123] :=
      win_cmp (w := .W64) (n := 8) (v := 8879447490289672748#64) (by omega) rfl rfl (by rw [List.drop_drop] at hc2; exact hc2) (by decide)
    have hwb : Win (bytesU x.L) (6 + (n + 8)) [34, 112, 114, 101] :=
      win_cmp (w := .W32) (n := 4) (v := 1701998626#32) (by omega) rfl rfl (by rw [List.drop_drop] at hc3; exact hc3) (by decide)
    have hwc : Win (bytesU x.L) (6 + (n + 12)) [34, 58] :=
      win_cmp (w := .W16) (n := 2) (v := 14882#16) (by omega) rfl rfl (by rw [List.drop_drop] at hc4; exact hc4) (by decide)
    have hnla : 0x0A#8 ∉ x.L.take (6 + n + 8) := nolf_win_tin hnl6n hwa (by decide)
    have hnlb : 0x0A#8 ∉ x.L.take (6 + (n + 8) + 4) := nolf_win_tin (by rw [← Nat.add_assoc]; exact hnla) hwb (by decide)
    have hnlc : 0x0A#8 ∉ x.L.take (6 + (n + 12) + 2) :=
      nolf_win_tin (by rw [show 6 + (n + 12) = 6 + (n + 8) + 4 by omega]; exact hnlb) hwc (by decide)
    have hnl20 : 0x0A#8 ∉ x.L.take (6 + n + 14) := by rw [show 6 + n + 14 = 6 + (n + 12) + 2 by omega]; exact hnlc
    have hroom2 : 6 + n + 14 + 64 < x.L.length := room_tin hlineat hnl20
    rw [lend_split2_tin x.base x.L (i := 6) (j := 6 + n + 14) (by omega) (by omega)]
    xnormt
    xcallHe hnat with (⟨x.base + BitVec.ofNat 64 (6 + n + 14), x.L.drop (6 + n + 14)⟩ : LineArgs) (frame := F2)
    case hd => omega
    case hmem => simp only [PsNat.psNatC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]; xent
    case hal => exact hal
    case hdf => rfl
    case hargs =>
      refine ⟨?_, lineInv_drop_r3 hlineat hnl20⟩
      show s1.regs.rdx.toBitVec + 14#64 = _
      rw [hdx1, addr3_tin x.base (x := 6) (y := n) (c := 14) rfl]
    case hacc => exact rd_drop_r3 hrL (by omega)
    case hstk => exact stk_call_r3 hsp hstk hdc
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (hend a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept) (by xdrop_r3 hm')))
    case hret =>
      intro s2 hres2
      obtain ⟨hnr2, hrsi2, hrdi2, -, -, -, -⟩ := hres2
      simp only [PsNat.psNatC]
      have hnr2' : PsNat.NatRes ⟨x.base + BitVec.ofNat 64 (6 + n + 14), x.L.drop (6 + n + 14)⟩ s2.regs.rax.toBitVec
        s2.regs.rdx.toBitVec := hnr2
      obtain ⟨n2, P, hdx2, hax2, hP19, hn2L, hn2nl, hpn2⟩ := hnr2'
      dsimp only at hdx2 hn2L hn2nl hpn2
      obtain ⟨hn2pos, hn2L', hnl2n, hpvP⟩ := nat_facts_tin (a := 6 + n + 14) (by omega) hnl20 hn2L hn2nl hpn2
      rw [show 6 + (n + 8) = 6 + n + 8 by omega] at hwb
      rw [show 6 + (n + 12) = 6 + n + 8 + 4 by omega] at hwc
      refine wpS_ent_tin ?_ (p2_tin V cap pre hk room dc hstr x R ra t hlend hend hcall wi w16 w24 ?_
        hI19 hP19 (win_app hwin hw4) (by omega) hpvI (ws_numv_tin hpn) hwa (win_app hwb hwc) (by omega) hpvP
        (ws_numv_tin hpn2) hnl2n ?_ ?_)
      rotate_left
      · exact ⟨⟨hsp, hal, h14, h15, rfl, hkept, hlineat, hrL, hstk, hdc⟩, hzi, hfirst, hbx, h12, hbp⟩
      · exact hax2
      · show s2.regs.rdx.toBitVec = _
        rw [hdx2, addr_add_r3]
      tmem_tin (lrw_lr_tin 0#64 (BitVec.ofNat 64 I) 0#64 0#64 0#64 (wiZ wi))
      rw [xcap_lrw_tin]
      dsimp only [lrw_tin]
      rw [lend_split_r3 x.base x.L (j := 6) (by omega),
        lend_split2_tin x.base x.L (i := 6) (j := 6 + n + 14) (by omega) (by omega)]
      xnormt
      try simp only [Reg64s.get64]
      rw [hax1]
      try rw [eight_tin]
      xent

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
