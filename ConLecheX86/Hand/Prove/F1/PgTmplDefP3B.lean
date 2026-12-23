import ConLecheX86.Hand.Prove.F1.PgTmplDefP5B
import ConLecheX86.Hand.Prove.F1.PgTmplInStrB
import ConLecheX86.F2.Prove.F1.PgViewCB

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

open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LOKc.toLOK LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (Win win_cmp win_app win_sub)

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- The rest of the block `hTDefLp` after the `ps_nat` of the name (its result in `rax`, at `,"safety":"`). -/
def rest4_td3 : Program := ⸨prog|
  movq %rax, 16(%rbp)
  movabsq $8751731466283721260, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpl $574235257, 7(%rdx)
  jne pg_line__rezero_f
  leaq 11(%rdx), %rdi
  leaq 72(%rbp), %rsi
  callq ps_str
  movabsq $4189022137156379180, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpb $48, 8(%rdx)
  jb pg_line__rezero_f
  leaq 8(%rdx), %rdi
  callq ps_nat
  movq %rax, 40(%rbp)
  movabsq $2478516278289375788, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpb $58, 8(%rdx)
  jne pg_line__rezero_f
  cmpb $48, 9(%rdx)
  jb pg_line__rezero_f
  leaq 9(%rdx), %rdi
  callq ps_nat
  movq %rax, 48(%rbp)
  cmpw $32125, (%rdx)
  jne pg_line__rezero_f
  leaq 1(%rdx), %rbx
  movq $18, 0(%rbp)
  jmp pg_line__end⸩

set_option maxHeartbeats 4000000 in
/-- From the state after the `ps_nat` of the name returned `N` (`rdx` at `d`), the rest of the block `hTDefLp`
(`rest4_td3`) reaches the head's end or a cut below `tdef`'s measure. -/
theorem p4_td3 {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) (room : Room) (dc : Nat)
    (hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (hstr : PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (hlend : LendH V cap pre dc x R ra t T) (hend : EndH R t T) (wi : LImg) (w16 w24 : BitVec 64)
    {s : MachineData} (hc : HC_tie dc x t wi s)
    {as ps : List Nat} {a b c d N : Nat} {Hj : Json} {H : HintsRec} {f w7 w8 : BitVec 64}
    (h0 : Win (bytesU x.L) 0 [123, 34, 100, 101, 102, 34, 58, 123, 34, 97, 108, 108, 34, 58, 91]) (ha : 14 < a)
    (hA : parseValue (line (x.L.drop 14)) = some (.arr (as.map NatList.numJ), line (x.L.drop a)))
    (h1 : Win (bytesU x.L) a [44, 34, 104, 105, 110, 116, 115, 34, 58]) (hab : a + 9 < b)
    (hH : parseValue (line (x.L.drop (a + 9))) = some (Hj, line (x.L.drop b)))
    (hHs : skipWs (line (x.L.drop (a + 9))) = line (x.L.drop (a + 9))) (hHv : Hj.hints? = some H)
    (h2 : Win (bytesU x.L) b [44, 34, 108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115, 34, 58, 91])
    (hbc : b + 15 < c)
    (hP : parseValue (line (x.L.drop (b + 15))) = some (.arr (ps.map NatList.numJ), line (x.L.drop c)))
    (h3 : Win (bytesU x.L) c [44, 34, 110, 97, 109, 101, 34, 58]) (hcd : c + 8 < d)
    (hN : parseValue (line (x.L.drop (c + 8))) = some (.num (N : Int), line (x.L.drop d)))
    (hNs : skipWs (line (x.L.drop (c + 8))) = line (x.L.drop (c + 8)))
    (hnl : 0x0A#8 ∉ x.L.take d) (hps19 : ∀ v ∈ ps, v < 10 ^ 19) (hh19 : hHeight H < 10 ^ 19)
    (hN19 : N < 10 ^ 19)
    (hasl : as.length ≤ wi.c.LA.W.length) (hpsl : ps.length ≤ wi.c.LA.W.length) (hf : f.toNat ≤ wi.c.fuel.toNat)
    (hw7 : w7.toNat = hCode H) (hw8 : w8.toNat = hHeight H)
    (hax : s.regs.rax.toBitVec.toNat = N) (hdx : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 d) :
    G_td k room dc x R ra t T rest4_td3 s (FMem32 V cap pre dc x R ra t (qw V cap pre x (thmImg_th wi
      (lrD_td 0#64 0#64 (wiZ wi).c.LA.b (BitVec.ofNat 64 ps.length) 0#64 0#64 w7 w8 0#64 0#64) f
      (NatList.put (NatList.put (wiZ wi).c.LA.W 0 as) 0 ps) ps.length)) w16 w24 (wiZ wi).c.fuel
      s.regs.rsp.toBitVec) := by
  have hc' := hc
  obtain ⟨hfr, hzi, hfirst, hbx, h12, hbp⟩ := hc'
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  have hlok : LOKc cap x.p (wiZ wi) := hzi.1.2.2.2
  have hlacc : LAccC cap t.regs.r14.toBitVec (wiZ wi) := hzi.2.1.2.2.2.2
  have hL64 : x.L.length < 2 ^ 64 := hLA.2
  have hwB : WrOK s.regs.rbp.toBitVec 96 := by rw [hbp, h14]; exact hlacc.1.sub 1280 96 (by omega)
  have h65 := lf65_tie hLA hnl
  have hrd0 : RdOK s.regs.rdx.toBitVec 8 := by rw [hdx]; exact hrL.sub d 8 (by omega)
  have hrd7 : RdOK (s.regs.rdx.toBitVec + 7#64) 4 := by rw [hdx, addr_add_r3]; exact hrL.sub (d + 7) 4 (by omega)
  have hWl := thmW_len_th wi as ps hasl hpsl
  unfold G_td rest4_td3
  (simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, defImg_td,
     thmImg_th, wiDef, lrDef, lrD_td, wiZ, lr0, LImg.xcap];
   rw [← h14];
   simp only [pointsToWords64_cons, pointsToWords64_nil];
   xnormt;
   rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
  xrun hk stops ["pg_line__end"]
  refine wpS_rd_r3 (a := x.base) (L := x.L) d .W64 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun r0 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (d + 7) .W32 (addr := s.regs.rdx.toBitVec + 7#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r1 => ?_)
  xrun hk stops ["pg_line__end"]
  all_goals try (
    xcut (.rzf (thmImg_th wi (lrD_td 0#64 s.regs.rax.toBitVec (wiZ wi).c.LA.b (BitVec.ofNat 64 ps.length) 0#64 0#64
      w7 w8 0#64 0#64) f (NatList.put (NatList.put (wiZ wi).c.LA.W 0 as) 0 ps) ps.length) w16 w24 (wiZ wi).c.fuel)
    · exact rzf_pre_td hc _ _ rfl hWl (by rw [hWl]; exact hpsl) rfl rfl rfl rfl rfl hdf
    · (simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, defImg_td,
         thmImg_th, wiDef, lrDef, lrD_td, wiZ, lr0, LImg.xcap];
       rw [← h14];
       simp only [pointsToWords64_cons, pointsToWords64_nil];
       xnormt;
       rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
      xsep hm)
  rename_i hc0 hc7
  have hy0 : Win (bytesU x.L) d [44, 34, 115, 97, 102, 101, 116, 121] :=
    win_cmp (w := .W64) (o := d) (n := 8) (by omega) rfl rfl hc0 (by decide)
  have hy7 : Win (bytesU x.L) (d + 7) [121, 34, 58, 34] :=
    win_cmp (w := .W32) (o := d + 7) (n := 4) (by omega) rfl rfl hc7 (by decide)
  have hy8 : Win (bytesU x.L) (d + 8) [34, 58] := by
    have h := win_sub hy7 1 [34, 58] (by decide) (by decide)
    rw [show d + 7 + 1 = d + 8 by omega] at h
    exact h
  have h4 : Win (bytesU x.L) d [44, 34, 115, 97, 102, 101, 116, 121, 34, 58] := win_app hy0 hy8
  have hq : x.L[d + 10]? = some 0x22#8 := by
    have h := win_byte_th hy7 3 (b := 0x22#8) rfl
    rw [show d + 7 + 3 = d + 10 by omega] at h
    exact h
  have hnl10 : 0x0A#8 ∉ x.L.take (d + 10) := nolf_win_tie h4 (by decide) hnl
  have hnl11 : 0x0A#8 ∉ x.L.take (d + 11) := nolf_succ_pj hnl10 hq (by decide)
  have hstrL := strL_r2 hstr
  simp only [ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def]
  rw [lend_split_r3 x.base x.L (j := d + 11) (by omega)]
  xcallHe hstrL with (⟨x.base + BitVec.ofNat 64 (d + 11), x.L.drop (d + 11), s.regs.rbp.toBitVec + 72#64,
    0#64, 0#64, s.regs.r14.toBitVec, wi.sbase, wi.sbuf, cap⟩ : PsStrC16.StrArgs) (frame := fr4)
  case hd => omega
  case hmem =>
    simp only [strLC_r2, lendC, strOwn_r2, strQ_r2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
    try rw [eight_tin]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, rfl, rfl, ObjList.lineInv_drop ⟨by obtain ⟨⟨e, he, hlen⟩, h64⟩ := hLA; exact ⟨e, he, by omega⟩,
      hL64⟩ hnl11, hlok.sbuf, hlok.cap28⟩
    show s.regs.rdx.toBitVec + 11#64 = _
    rw [hdx, addr_add_r3]
  case hacc =>
    have hW := hlacc.1
    rw [← h14] at hW
    have e72 : s.regs.rbp.toBitVec + 72#64 = s.regs.r14.toBitVec + 1352#64 := by
      rw [hbp, BitVec.add_assoc]; rfl
    refine ⟨?_, hlacc.2.2.2.2.2.2, ?_, ?_, hlacc.2.2.1, ?_⟩
    · rw [List.length_drop]; exact hrL.sub (d + 11) (x.L.length - (d + 11)) (by omega)
    · exact RdOK.of_wr (hW.sub 1616 8 (by omega))
    · rw [e72]; exact hW.sub 1352 16 (by omega)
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
      str_step_r2 (wi := defImg_td wi (lrD_td 0#64 s.regs.rax.toBitVec (wiZ wi).c.LA.b (BitVec.ofNat 64 ps.length)
        0#64 0#64 w7 w8 ptr 0#64) f (NatList.put (NatList.put (wiZ wi).c.LA.W 0 as) 0 ps) ps.length buf')
        (a := d + 10) rfl rfl (by omega) hq hnl10 hsr rfl rfl
    have hsat' : StrAt x.base x.L (defImg_td wi (lrD_td 0#64 s.regs.rax.toBitVec (wiZ wi).c.LA.b
        (BitVec.ofNat 64 ps.length) 0#64 0#64 w7 w8 ptr (BitVec.ofNat 64 str.utf8ByteSize)) f
        (NatList.put (NatList.put (wiZ wi).c.LA.W 0 as) 0 ps) ps.length buf') ptr str := hsat
    have haxS' : s'.regs.rax.toBitVec = BitVec.ofNat 64 str.utf8ByteSize := haxS
    have hdxS' : s'.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (d + 11) + BitVec.ofNat 64 nS := hdxS
    have hsb' : buf'.length = cap := by
      obtain ⟨n', str', -, hwh⟩ := hsr
      rcases hwh with ⟨-, hb, -⟩ | ⟨-, hb, -⟩
      · rw [hb]; exact hlok.sbuf
      · exact hb
    have hsz := strAt_size_r2 hsat hL64 hsb' hlok.cap28
    refine wpS_ent_tin ?_ (p5_def hk room dc hnat x R ra t hlend hend wi w16 w24 ?_ h0 ha hA h1 hab hH hHs hHv h2
      hbc hP h3 hcd hN hNs h4 hq (by omega) hpv hnl2 hps19 hh19 hN19 hsz hsb' hasl hpsl hf hax hw7 hw8 hsat' ?_)
    · (simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, defImg_td,
         thmImg_th, wiDef, lrDef, lrD_td, wiZ, lr0, LImg.xcap];
       rw [← h14];
       simp only [pointsToWords64_cons, pointsToWords64_nil];
       xnormt;
       rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
      simp only [ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def]
      rw [lend_split_r3 x.base x.L (j := d + 11) (by omega)]
      simp only [strOwn_r2, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc,
        BitVec.reduceAdd, Reg64s.get64, afterCall, LImg.xcap]
      rw [haxS']
      try rw [eight_tin]
      xent
    · exact ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hzi, hfirst, hbx, h12, hbp⟩
    · show s'.regs.rdx.toBitVec = _
      rw [hdxS', addr_add_r3]

set_option maxHeartbeats 4000000 in
/-- **Part 3.** -/
theorem p3_def : P3_def (V := V) (cap := cap) (pre := pre) := by
  intro k hk room dc hnat hstr x R ra t T hlend hend wi w16 w24 s hc as ps a b c Hj H f w7 w8
    h0 ha hA h1 hab hH hHs hHv h2 hbc hP hnl hps19 hh19 hasl hpsl hf hw7 hw8 hdx
  have hc' := hc
  obtain ⟨hfr, hzi, hfirst, hbx, h12, hbp⟩ := hc'
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  have h65 := lf65_tie hLA hnl
  have hrd0 : RdOK s.regs.rdx.toBitVec 8 := by rw [hdx]; exact hrL.sub c 8 (by omega)
  have hrd8 : RdOK (s.regs.rdx.toBitVec + 8#64) 1 := by rw [hdx, addr_add_r3]; exact hrL.sub (c + 8) 1 (by omega)
  have hWl := thmW_len_th wi as ps hasl hpsl
  unfold G_td rest3_td
  (simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, defImg_td,
     thmImg_th, wiDef, lrDef, lrD_td, wiZ, lr0, LImg.xcap];
   rw [← h14];
   simp only [pointsToWords64_cons, pointsToWords64_nil];
   xnormt;
   rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
  refine wpS_rd_r3 (a := x.base) (L := x.L) c .W64 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun r0 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (c + 8) .W8 (addr := s.regs.rdx.toBitVec + 8#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r1 => ?_)
  xrun hk stops ["pg_line__end"]
  all_goals try (
    xcut (.rzf (thmImg_th wi (lrD_td 0#64 0#64 (wiZ wi).c.LA.b (BitVec.ofNat 64 ps.length) 0#64 0#64 w7 w8 0#64
      0#64) f (NatList.put (NatList.put (wiZ wi).c.LA.W 0 as) 0 ps) ps.length) w16 w24 (wiZ wi).c.fuel)
    · exact rzf_pre_td hc _ _ rfl hWl (by rw [hWl]; exact hpsl) rfl rfl rfl rfl rfl hdf
    · (simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, defImg_td,
         thmImg_th, wiDef, lrDef, lrD_td, wiZ, lr0, LImg.xcap];
       rw [← h14];
       simp only [pointsToWords64_cons, pointsToWords64_nil];
       xnormt;
       rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
      xsep hm)
  rename_i hc0 hc8
  have h3 : Win (bytesU x.L) c [44, 34, 110, 97, 109, 101, 34, 58] :=
    win_cmp (w := .W64) (o := c) (n := 8) (by omega) rfl rfl hc0 (by decide)
  have hNs := byte_ws_tie (o := c + 8) (n := 48) (by omega) (by decide) (by decide) hc8
  have hnl8 : 0x0A#8 ∉ x.L.take (c + 8) := nolf_win_tie h3 (by decide) hnl
  rw [lend_split_r3 x.base x.L (j := c + 8) (by omega)]
  xnormt
  xcallHe hnat with (⟨x.base + BitVec.ofNat 64 (c + 8), x.L.drop (c + 8)⟩ : LineArgs) (frame := Fc3)
  case hd => omega
  case hmem =>
    simp only [PsNat.psNatC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, lineInv_drop_r3 hLA hnl8⟩
    show s.regs.rdx.toBitVec + 8#64 = _
    rw [hdx, addr_add_r3]
  case hacc => exact rd_drop_r3 hrL (by omega)
  case hstk => exact stk_call_r3 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (hend a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept)
      (by xdrop_r3 hm')))
  case hret =>
    intro s1 hres
    obtain ⟨hnr, -, -, -, -, -, -⟩ := hres
    simp only [PsNat.psNatC]
    have hnr' : PsNat.NatRes ⟨x.base + BitVec.ofNat 64 (c + 8), x.L.drop (c + 8)⟩ s1.regs.rax.toBitVec
      s1.regs.rdx.toBitVec := hnr
    obtain ⟨n1, N, hdx1, hax1, hN19, hn1, hn1L, hn1nl, hpv1⟩ := nat_step_pj (by omega) hnl8 hnr'
    xnormt
    refine wpS_ent2_th5 (fun m hm => ?_) (p4_td3 hk room dc hnat hstr x R ra t hlend hend wi w16 w24
      (hc_mv_tie hc (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)) h0 ha hA h1 hab hH hHs hHv h2
      hbc hP h3 (by omega) hpv1 hNs hn1nl hps19 hh19 hN19 hasl hpsl hf hw7 hw8
      (by show s1.regs.rax.toBitVec.toNat = N; rw [hax1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      (by show s1.regs.rdx.toBitVec = _; rw [hdx1, addr_add_r3]))
    (simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, defImg_td,
       thmImg_th, wiDef, lrDef, lrD_td, wiZ, lr0, LImg.xcap];
     rw [← h14];
     simp only [pointsToWords64_cons, pointsToWords64_nil];
     xnormt;
     rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
    rw [lend_split_r3 x.base x.L (j := c + 8) (by omega)]
    xsep hm

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
