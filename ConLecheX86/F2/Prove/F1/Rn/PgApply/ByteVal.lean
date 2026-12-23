import ConLecheX86.F2.Prove.F1.Rn.PgApply.Cuts
import ConLecheX86.F2.Prove.F1.MakerTwinsA
import ConLecheX86.F2.Prove.F1.TwinMakersD
import ConLecheX86.F2.Prove.F1.TwinMakersC
import ConLecheX86.F2.Prove.F1.TwinMakersB
import ConLecheX86.F2.Prove.F1.PaByteVal

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLecheX86.Prove.F1 (line bytesU)
open ConLecheX86.Prove.Twin (IdKeep)
open ConLecheX86.F2.Prove.Twin (applyCT applyBCT applyBICT)
open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts aLab wn

namespace ConLecheX86.F2.Prove.F1.Rn.PgApply
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (LKeepCB LKeepCB.refl lineFcB)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAccC LCells LCellsC LCellsC_def LCells_def LImg LImg.xcap LOKc append_push)
open ConLecheX86.Prove.F1.Rn (RecAt)
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin (paNNumCT paNStrCT paNatValCT paStrValCT aQ'_r9' aQB'_r9' hsv_r9' hnv_r9' hns_r9' lend_bic_r9' lend_bc_r9')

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
theorem r_abyte {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hbyteval : ∀ lr, (paByteValCT V lr).Meets dc (Kraken.Labels.label! "pa_byteval"))
    (x : ApArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V cap pre room dc x R ra t).Region ((pgApplyCT V cap pre room).Outcome (dc + 16) x R ra t)
      .abyte := by
  xenter hk
  obtain ⟨⟨hfr, hrecAt, hpok, hpacc⟩, h24, hdi, hsi, hdx⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hsaved, hrL, hstk, hdc⟩ := hfr'
  have hpl := hrecAt.words
  have hcls := hrecAt.code
  have hlok : LOKc cap x.p (xwi x) := hpok.2.2.2
  have hlacc : LAccC cap t.regs.r14.toBitVec (xwi x) := hpacc.2.2.2.2
  simp only [FMem, PCells, xq, wcells_r9, LCellsC_def, LCells_def] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  have hcode : plCode x.pl = 24 := by rw [← plAt_code_r9 hpl]; exact h24
  obtain ⟨b, hplE⟩ := pl_c24_bv hcode
  have hsome : x.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : wn (xwi x).lr 1 = idxVal x.idx := hrecAt.word1 hsome
  have hpl' := hpl
  rw [hplE] at hpl'
  obtain ⟨-, e3, ho, hb⟩ := hpl'
  have hlen : b.data.toList.length = b.size := Array.length_toList
  have hlen' : (b.data.toList.map UInt8.toBitVec).length = b.size := by rw [List.length_map, hlen]
  have ho' : s.regs.rsi.toBitVec = (xwi x).sbase := by rw [hsi]; exact ho
  have hn28 : b.size ≤ cap := sbuf_len_r9 hlok.sbuf hb hlen
  rw [sbuf_str_r9 (xwi x).sbase (xwi x).sbuf (n := b.size) (by rw [hlok.sbuf]; exact hn28) hb, ← ho']
  xrunH hk
  xcallHe (hbv_bv (xwi x).lit (hbyteval (xwi x).lit)) with
    (⟨x.p, x.q.img, x.q.vi, x.q.ids, idxVal x.idx, .byteArrayVal b⟩ : ConLecheX86.F2.Prove.F1.Apply.Args V ExprRec) (frame := Fy)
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
  case hstk => exact stk_call hsp hstk
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (ap_end h14 h15 hkept hends (by xdrop_r9 hm')))
  case hret =>
    intro s' _
    simp only [lendC, aQ'_r9', bvO_bv, bvE_bv]
    refine wpS_open4l_r9 (fun p' img' vi' ids' hφ => ?_)
    obtain ⟨hentry, hok', hvok', hgr', hsa', hva', hia', -, hidk⟩ := hφ
    xrunH hk
    xcut (.ret ⟨img', vi', ids', (xwi x)⟩ p')
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hsaved, hrL, hstk, hdc⟩, step_expr hplE hentry,
        ⟨hok', hvok', (W cap pre).keepE hpok.2.2 hentry⟩, ⟨?_, ?_, hia', hpacc.2.2.2⟩, hgr', LKeepCB.refl _, hidk⟩
      · rw [← h14, ← h15]; exact hsa'
      · rw [← h14]; exact hva'
    · simp only [FMem, PCells, wcells_r9, LCellsC_def, LCells_def]
      rw [← h14, ← h15, sbuf_str_r9 (xwi x).sbase (xwi x).sbuf (n := b.size)
        (by rw [hlok.sbuf]; exact hn28) hb, ← ho']
      xsep hm

end ConLecheX86.F2.Prove.F1.Rn.PgApply
