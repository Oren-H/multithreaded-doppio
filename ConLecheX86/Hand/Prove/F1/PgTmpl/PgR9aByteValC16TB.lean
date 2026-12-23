import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR9C16TExprB
import ConLecheX86.F2.Prove.F1.PaByteVal

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding streamM linesM lineStep headStep applyLineM_succ linesM_nil linesM_cons streamM_nil streamM_cons linesM_append streamM_append fold_cons loopM_rdSpec loopM_rdSpec_zero
open ConLecheX86.F2.Prove.F1.Lines
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText)
open ConLecheX86.Prove.F1 (line bytesU)
open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)  
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LOKc.toLOK LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

open ConLecheX86.F2.Prove.F1.PaByteVal (paByteValCT)

omit [XHost] in
theorem pl_c24_bv {pl : LinePayload} (h : plCode pl = 24) : ∃ b, pl = .expr (.byteArrayVal b) := by
  cases pl <;> (try rename_i r; cases r) <;> simp_all [plCode]

/-- What the caller lends to `pa_byteval`: the bytes, read-write in STRBUF. -/
def bvO_bv : ExprRec → MachineData → SepProp
  | .byteArrayVal b, t => t.regs.rsi.toBitVec ↦ₛ (b.data.toList.map UInt8.toBitVec)
  | _, _ => emp

/-- What `pa_byteval` sees of them. -/
def bvL_bv : ExprRec → MachineData → SepProp
  | .byteArrayVal b, t => t.regs.rsi.toBitVec ↦ᵣ (b.data.toList.map UInt8.toBitVec)
  | _, _ => emp

/-- What the caller passes besides: the literal word. -/
def bvE_bv (lr : BitVec 64) : ExprRec → MachineData → SepProp
  | .byteArrayVal _, t => LitCell t.regs.r14.toBitVec lr
  | _, _ => emp

/-- `pa_byteval` behind its lent buffer. -/
theorem hbv_bv {dc : Nat} (lr : BitVec 64) (h : (paByteValCT V lr).Meets dc (Kraken.Labels.label! "pa_byteval")) :
    (lendC (paByteValCT V lr) (fun x t => bvO_bv x.r t) (aQ_r9 (bvE_bv lr))
      (aQ'_r9' exprEntryF2 (fun p => LitResOK p.st lr) (bvE_bv lr))).Meets dc
      (Kraken.Labels.label! "pa_byteval") :=
  lend_bic_r9' (L := bvL_bv) h
    (fun r t => by cases r <;> simp only [ConLecheX86.F2.Prove.F1.PaByteVal.buf, bvL_bv, bvE_bv, sepConj_emp])
    (fun r t => by cases r <;> first | exact Lends.emp | exact lends_bytes_r9 _ _)
    (fun r t => by cases r <;> first | exact SepProp.NoRO.emp | exact SepProp.NoRO.pointsTo64 _ _)

set_option maxHeartbeats 16000000 in
/-- Region `abyte`: `pa_byteval` on the bytes in STRBUF, lent read-only, and to `ret`. -/
theorem r_abyte' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (hbyteval : ∀ lr, (paByteValCT V lr).Meets dc (Kraken.Labels.label! "pa_byteval"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.abyte g) := by
  xenter hk
  obtain ⟨⟨hfr, hinv, hpl, h12⟩, hdone, h24, hfirst, hdi, hsi, hdx⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  have hinv' := hinv
  obtain ⟨hpok, hpacc, hdec, hidx, hc, hnl, hkpI⟩ := hinv'
  have hlok : LOKc cap x.p g.wi := hpok.2.2.2
  have hlacc : LAccC cap t.regs.r14.toBitVec g.wi := hpacc.2.2.2.2
  simp only [FMem, PCells, qw, wcells_r9, LCellsC_def, LCells_def] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  obtain ⟨hrec, hs16, hne0, hcls⟩ := hdone
  have hcode : plCode g.pl = 24 := by rw [← plAt_code_r9 hpl]; exact h24
  obtain ⟨b, hplE⟩ := pl_c24_bv hcode
  have hsome : g.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : ConLecheX86.Prove.F1.wn g.wi.lr 1 = idxVal g.idx := by
    first | exact hidx.1 hsome (by rw [hcode]; decide) | exact hidx hsome (by rw [hcode]; decide) | exact hidx hsome
  have hpl' := hpl
  rw [hplE] at hpl'
  obtain ⟨-, e3, ho, hb⟩ := hpl'
  have hlen : b.data.toList.length = b.size := Array.length_toList
  have hlen' : (b.data.toList.map UInt8.toBitVec).length = b.size := by rw [List.length_map, hlen]
  have ho' : s.regs.rsi.toBitVec = g.wi.sbase := by rw [hsi]; exact ho
  have hn28 : b.size ≤ cap := sbuf_len_r9 hlok.sbuf hb hlen
  rw [sbuf_str_r9 g.wi.sbase g.wi.sbuf (n := b.size) (by rw [hlok.sbuf]; exact hn28) hb, ← ho']
  xrunH hk
  xcallHe (hbv_bv g.wi.lit (hbyteval g.wi.lit)) with
    (⟨x.p, x.q.img, x.q.vi, x.q.ids, idxVal g.idx, .byteArrayVal b⟩ : ConLecheX86.F2.Prove.F1.Apply.Args V ExprRec) (frame := Fy)
  case hd => omega
  case hmem =>
    simp only [lendC, aQ_r9, bvO_bv, bvE_bv, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨hpok.1, hpok.2.1, ?_, ?_, hlok.lit⟩
    · show (s.regs.rdi.toBitVec).toNat = _
      rw [hdi]; exact hw1
    · show (s.regs.rdx.toBitVec).toNat = (b.data.toList.map UInt8.toBitVec).length
      rw [hdx, hlen']; exact e3
  case hacc =>
    refine ⟨?_, ?_, hpacc.2.2.1, ?_⟩
    · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.q.img
      rw [h14, h15]; exact hpacc.1
    · show V.acc s.regs.r14.toBitVec x.q.vi
      rw [h14]; exact hpacc.2.1
    · show RdOK s.regs.rsi.toBitVec (b.data.toList.map UInt8.toBitVec).length
      rw [ho', hlen']
      exact RdOK.within_wr hlacc.2.2.1 (by rw [BitVec.sub_self, BitVec.toNat_zero]; omega)
  case hstk => exact stk_call_r9 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (pg_end_r9' h14 h15 hkept hends (by xdrop_r9 hm')))
  case hret =>
    intro s' _
    simp only [lendC, aQ'_r9', bvO_bv, bvE_bv]
    refine wpS_open4l_r9 (fun p' img' vi' ids' hφ => ?_)
    obtain ⟨hentry, hok', hvok', hgr', hsa', hva', hia', -, hidk⟩ := hφ
    xrunH hk
    xcut (.ret ⟨img', vi', ids', g.wi⟩ p' g.s16 g.s24)
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hs16, step_expr_r9 hfirst hrec hplE hentry,
        ⟨hok', hvok', (W cap pre).keepE hpok.2.2 hentry⟩, ⟨?_, ?_, hia', hpacc.2.2.2⟩, hgr', hkpI, hidk⟩
      · rw [← h14, ← h15]; exact hsa'
      · rw [← h14]; exact hva'
    · simp only [FMem, PCells, wcells_r9, LCellsC_def, LCells_def]
      rw [← h14, ← h15, sbuf_str_r9 g.wi.sbase g.wi.sbuf (n := b.size)
        (by rw [hlok.sbuf]; exact hn28) hb, ← ho']
      xsep hm

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
