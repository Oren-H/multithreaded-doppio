import ConLecheX86.F2.Prove.F1.Rn.PgApply.Cuts
import ConLecheX86.F2.Prove.F1.MakerTwinsA
import ConLecheX86.F2.Prove.F1.TwinMakersD
import ConLecheX86.F2.Prove.F1.TwinMakersC
import ConLecheX86.F2.Prove.F1.TwinMakersB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR10C16B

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
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc DeclsOK)

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- The record and the parse state as the ghost of a line's call, for the lemmas about `pa_ind`'s arguments. -/
def toPg (x : ApArgs V cap pre) : RArgs V cap pre := ⟨⟨x.p, x.q, x.base, x.L, false⟩, false⟩

/-- The record as a line state, for the same lemmas. -/
def toLS (x : ApArgs V cap pre) : LS := ⟨0, [], x.idx, x.pl, xwi x, 0#64, 0#64⟩

set_option maxHeartbeats 4000000 in
theorem r_aind {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hpind : PaInd.indC.Meets dc (Kraken.Labels.label! "pa_ind"))
    (hroom : ∀ ds dh, room ds dh = true)
    (x : ApArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V cap pre room dc x R ra t).Region ((pgApplyCT V cap pre room).Outcome (dc + 16) x R ra t)
      .aind := by
  xenter hk
  obtain ⟨⟨⟨hsp, hal, h14, h15, hdf, hkept, hsaved, hrL, hstk, hdc⟩, hrecAt, hok, hacc⟩, h22, hrdi⟩ := hpre
  have hpl := hrecAt.words
  obtain ⟨ts, cs, rs, hpl', -⟩ := pl_ind_r10 hpl h22
  have hlok0 : LOKc cap x.p (xwi x) := hok.2.2.2
  obtain ⟨hL, hA⟩ : Obj.IndLRec (((xwi x).lr.set 1 0#64).take 8) (xwi x).c (.ind ts cs rs) ∧ ApartAt_r10 (xwi x) ts cs rs := by
    have h := hpl
    rw [hpl'] at h
    obtain ⟨-, -, hL, hA⟩ := h
    exact ⟨hL, apartAt_of_take_r10 (fun ot oc oR h1 h2 h3 => hA ts cs rs rfl ot oc oR h1 h2 h3)⟩
  obtain ⟨o, oc, oR, hargs⟩ := argsOK_r10 (x := toPg x) (g := toLS x) hok hL hA hlok0.nn0 hlok0.ib0 hlok0.bb64
    s.regs.r15.toBitVec
  have hio : ImgOK x.p x.q.img x.q.ids := hok.1
  have hds : DeclsOK (pre ++ x.p.decls) (xwi x).d := hok.2.2.1
  have hlok : LOKc cap x.p (xwi x) := hok.2.2.2
  obtain ⟨hSA, hVacc, hIdA, hDA, hLAcc⟩ := hacc
  have hDA' : DeclAcc t.regs.r14.toBitVec (xwi x).d := hDA
  have hLAcc' : LAccC cap t.regs.r14.toBitVec (xwi x) := hLAcc
  have hSA' := hSA
  obtain ⟨hS4096, hBws, -, -, -⟩ := hSA'
  have hIdA' := hIdA
  obtain ⟨hnmA, -, hexA⟩ := hIdA'
  have hLAcc'' := hLAcc'
  obtain ⟨-, ⟨-, -, ⟨hLAw, -⟩, ⟨hIAw, -⟩, ⟨hRAw, -⟩, -⟩, -, -, hOw, -, -⟩ := hLAcc''
  rw [← h14] at hS4096 hDA'
  have hBws' : WrOK s.regs.r15.toBitVec (4 * x.q.img.us.length) := by rw [h15]; exact hBws
  xrun hk
  have hWc : ∀ S (wi : LImg), (W cap pre).cells S wi = (DeclCells S wi.d ∗ LCellsC cap S wi) := fun _ _ => rfl
  simp only [FMem, PCells, hWc, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, StoreCells2, xq]
  rw [← h14, ← h15]
  xcallHe hpind with (indX_r10 (toPg x) (toLS x) s.regs.r15.toBitVec ts cs rs o oc oR) (frame := F)
  case hd => omega
  case hmem =>
    simp only [PaInd.indC, PaInd.Cells, indX_r10, toPg, toLS, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hrdi]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs => exact ⟨hargs, rfl⟩
  case hacc =>
    show DeclAcc s.regs.r14.toBitVec (xwi x).d ∧ RdOK x.q.ids.nm.base (4 * x.q.ids.cap) ∧
      RdOK x.q.ids.ex.base (4 * x.q.ids.cap) ∧ RdOK s.regs.rdi.toBitVec 96 ∧
      WrOK (xwi x).c.IA.b (8 * (xwi x).c.IA.W.length) ∧ WrOK (xwi x).c.LA.b (8 * (xwi x).c.LA.W.length) ∧
      WrOK (xwi x).c.RA.b (8 * (xwi x).c.RA.W.length) ∧ WrOK (xwi x).ob (8 * (xwi x).ow.length) ∧
      RdOK s.regs.r15.toBitVec (4 * x.q.img.us.length)
    rw [hrdi]
    exact ⟨hDA', RdOK.of_wr hnmA, RdOK.of_wr hexA, RdOK.of_wr (hS4096.sub 1280 96 (by omega)), hIAw, hLAw, hRAw,
      hOw, RdOK.of_wr hBws'⟩
  case hstk => exact stk_call hsp hstk
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (ap_end h14 h15 hkept hends (by xdrop_r10 hm')))
  case hret =>
    intro s1 _
    simp only [PaInd.indC]
    refine wpS_open5_r10 (fun d' IW LW RW OW hφ => ?_)
    obtain ⟨⟨dh, hdh, hds', hdb, hcap, hbb, hbcap⟩, hIWl, hLWl, hRWl, hOWl⟩ := hφ
    have hIWl' : IW.length = (xwi x).c.IA.W.length := hIWl
    have hLWl' : LW.length = (xwi x).c.LA.W.length := hLWl
    have hRWl' : RW.length = (xwi x).c.RA.W.length := hRWl
    have hOWl' : OW.length = (xwi x).ow.length := hOWl
    have hds'' : DeclsOK ((pre ++ x.p.decls).push dh) d' := hds'
    xrun hk
    xcut (.ret ⟨x.q.img, x.q.vi, x.q.ids, wiAfter_r10 (xwi x) IW LW RW OW d'⟩ { x.p with decls := x.p.decls.push dh })
    · have KP := LKeepCB.refl (xwi x)
      refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hsaved, hrL, hstk, hdc⟩, ?_, ?_, ?_, Grow2.refl _, ⟨⟨KP.1.1, hcap.trans KP.1.2.1, hbcap.trans KP.1.2.2.1, KP.1.2.2.2⟩, hdb.trans KP.2.1, hbb.trans KP.2.2.1, KP.2.2.2⟩, ConLecheX86.Prove.Twin.IdKeep.refl' _⟩
      · exact step_decl hpl' hdh hroom
      · refine ⟨⟨hio.st, hio.nm, hio.lv, hio.ex, hio.cap, hio.nmDec, hio.lvDec, hio.exDec⟩, hok.2.1, ?_,
          lok_after_r10 hlok rfl rfl hIWl' hLWl' hRWl' hOWl' hbb hbcap hdb hcap⟩
        show DeclsOK (pre ++ x.p.decls.push dh) d'
        rw [← append_push]; exact hds''
      · exact ⟨hSA, hVacc, hIdA, declAcc_after_r10 hDA hds hds'' hdb hcap hbb hbcap,
          lacc_after_r10 hLAcc' hIWl' hLWl' hRWl' hOWl'⟩
    · simp only [FMem, PCells, hWc, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, StoreCells2, xq]
      rw [xcap_after_r10]
      simp only [wiAfter_r10]
      simp only [PaInd.Cells, indX_r10, toPg, toLS] at hm
      rw [hrdi] at hm
      rw [← h14, ← h15, hIWl', hLWl', hRWl', hOWl']
      xsep hm

end ConLecheX86.F2.Prove.F1.Rn.PgApply
