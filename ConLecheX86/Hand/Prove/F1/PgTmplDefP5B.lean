import ConLecheX86.Hand.Prove.F1.PgTmplDefP6B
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

set_option maxHeartbeats 4000000 in
/-- **Part 5.** -/
theorem p5_def : P5_def (V := V) (cap := cap) (pre := pre) := by
  intro k hk room dc hnat x R ra t T hlend hend wi w16 w24 s hc as ps a b c d e N Hj H S f w2 w7 w8 ptr buf
    h0 ha hA h1 hab hH hHs hHv h2 hbc hP h3 hcd hN hNs h4 hq hde hS hnl hps19 hh19 hN19 hS64 hbuf hasl hpsl hf
    hw2 hw7 hw8 hstr hdx
  have hc' := hc
  obtain ⟨hfr, hzi, hfirst, hbx, h12, hbp⟩ := hc'
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  have hlacc : LAccC cap t.regs.r14.toBitVec (wiZ wi) := hzi.2.1.2.2.2.2
  have hwB : WrOK s.regs.rbp.toBitVec 96 := by rw [hbp, h14]; exact hlacc.1.sub 1280 96 (by omega)
  have h65 := lf65_tie hLA hnl
  have hrd0 : RdOK s.regs.rdx.toBitVec 8 := by rw [hdx]; exact hrL.sub e 8 (by omega)
  have hrd8 : RdOK (s.regs.rdx.toBitVec + 8#64) 1 := by rw [hdx, addr_add_r3]; exact hrL.sub (e + 8) 1 (by omega)
  have hWl := thmW_len_th wi as ps hasl hpsl
  unfold G_td rest5_td
  (simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, defImg_td,
     thmImg_th, wiDef, lrDef, lrD_td, wiZ, lr0, LImg.xcap];
   rw [← h14];
   simp only [pointsToWords64_cons, pointsToWords64_nil];
   xnormt;
   rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
  refine wpS_rd_r3 (a := x.base) (L := x.L) e .W64 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun r0 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (e + 8) .W8 (addr := s.regs.rdx.toBitVec + 8#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r1 => ?_)
  xrun hk stops ["pg_line__end"]
  all_goals try (
    xcut (.rzf (defImg_td wi (lrD_td 0#64 w2 (wiZ wi).c.LA.b (BitVec.ofNat 64 ps.length) 0#64 0#64 w7 w8 ptr
      (BitVec.ofNat 64 S.utf8ByteSize)) f (NatList.put (NatList.put (wiZ wi).c.LA.W 0 as) 0 ps) ps.length buf)
      w16 w24 (wiZ wi).c.fuel)
    · exact rzf_pre_tds hc _ _ rfl hWl (by rw [hWl]; exact hpsl) hbuf rfl rfl rfl rfl rfl hdf
    · (simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, defImg_td,
         thmImg_th, wiDef, lrDef, lrD_td, wiZ, lr0, LImg.xcap];
       rw [← h14];
       simp only [pointsToWords64_cons, pointsToWords64_nil];
       xnormt;
       rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
      xsep hm)
  rename_i hc0 hc8
  have h5 : Win (bytesU x.L) e [44, 34, 116, 121, 112, 101, 34, 58] :=
    win_cmp (w := .W64) (o := e) (n := 8) (by omega) rfl rfl hc0 (by decide)
  have hTs := byte_ws_tie (o := e + 8) (n := 48) (by omega) (by decide) (by decide) hc8
  have hnl8 : 0x0A#8 ∉ x.L.take (e + 8) := nolf_win_tie h5 (by decide) hnl
  rw [lend_split_r3 x.base x.L (j := e + 8) (by omega)]
  xnormt
  xcallHe hnat with (⟨x.base + BitVec.ofNat 64 (e + 8), x.L.drop (e + 8)⟩ : LineArgs) (frame := Fc5)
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
    have hnr' : PsNat.NatRes ⟨x.base + BitVec.ofNat 64 (e + 8), x.L.drop (e + 8)⟩ s1.regs.rax.toBitVec
      s1.regs.rdx.toBitVec := hnr
    obtain ⟨n2, Ty, hdx2, hax2, hT19, hn2, hn2L, hn2nl, hpv2⟩ := nat_step_pj (by omega) hnl8 hnr'
    xnormt
    refine wpS_ent2_th5 (fun m hm => ?_) (p6_def hk room dc hnat x R ra t hlend hend wi w16 w24
      (hc_mv_tie hc (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)) h0 ha hA h1 hab hH hHs hHv h2
      hbc hP h3 hcd hN hNs h4 hq hde hS h5 (by omega) hpv2 hTs hn2nl hps19 hh19 hN19 hT19 hS64 hbuf hasl hpsl hf hw2
      hw7 hw8 hstr
      (by show s1.regs.rax.toBitVec.toNat = Ty; rw [hax2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      (by show s1.regs.rdx.toBitVec = _; rw [hdx2, addr_add_r3]))
    (simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, defImg_td,
       thmImg_th, wiDef, lrDef, lrD_td, wiZ, lr0, LImg.xcap];
     rw [← h14];
     simp only [pointsToWords64_cons, pointsToWords64_nil];
     xnormt;
     rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
    rw [lend_split_r3 x.base x.L (j := e + 8) (by omega)]
    xsep hm

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
