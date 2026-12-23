import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR10C16B
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16TB
import ConLecheX86.F2.Prove.F10.PartTwinC
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.F1.PgTmplCode

open Kraken.X64

set_option autoImplicit false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open_if_ns ConLecheX86.Prove.F1.Lines
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText)
open ConLecheX86.Prove.F1 (line bytesU)

open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)  
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LOKc.toLOK LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)

namespace Twin

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc DeclsOK)

/-- A give-up of a callee called at `s` (`r14`, `r15` there as at the entry `t`): `pg_line`'s end
. -/
theorem pg_end_r10' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64}
    {t s st : MachineData} {a : Int64} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hkept : Kept t s) (hends : GiveUpAt s a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1, Kept.trans' hkept hends.2.2.2.2⟩,
    hm⟩

/-- **The region `aind`**, given the facts of `IndFacts_r10`. -/
theorem r_aind_core_r10' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (hpind : PaInd.indC.Meets dc (Kraken.Labels.label! "pa_ind"))
    (hroom : ∀ ds dh, room ds dh = true)
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (hX : IndFacts_r10 x.p g) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.aind g) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, ⟨hok, hacc, hdec, hidx, hcl, hnl, hkpI⟩, hpl, hr12⟩,
    ⟨hrec, hs16, hne, hcls⟩, h22, hfirst, hrdi⟩ := hpre
  obtain ⟨ts, cs, rs, hpl', -⟩ := pl_ind_r10 hpl h22
  obtain ⟨hL, hA⟩ := hX.lrec ts cs rs hpl'
  obtain ⟨o, oc, oR, hargs⟩ := argsOK_r10 hok hL hA hX.nn0 hX.ib0 hX.bb64 s.regs.r15.toBitVec
  have hio : ImgOK x.p x.q.img x.q.ids := hok.1
  have hds : DeclsOK (pre ++ x.p.decls) g.wi.d := hok.2.2.1
  have hlok : LOKc cap x.p g.wi := hok.2.2.2
  obtain ⟨hSA, hVacc, hIdA, hDA, hLAcc⟩ := hacc
  have hDA' : DeclAcc t.regs.r14.toBitVec g.wi.d := hDA
  have hLAcc' : LAccC cap t.regs.r14.toBitVec g.wi := hLAcc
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
  simp only [FMem, PCells, hWc, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, StoreCells2, qw]
  rw [← h14, ← h15]
  xcallHe hpind with (indX_r10 x g s.regs.r15.toBitVec ts cs rs o oc oR) (frame := F)
  case hd => omega
  case hmem =>
    simp only [PaInd.indC, PaInd.Cells, indX_r10, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hrdi]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs => exact ⟨hargs, rfl⟩
  case hacc =>
    show DeclAcc s.regs.r14.toBitVec g.wi.d ∧ RdOK x.q.ids.nm.base (4 * x.q.ids.cap) ∧
      RdOK x.q.ids.ex.base (4 * x.q.ids.cap) ∧ RdOK s.regs.rdi.toBitVec 96 ∧
      WrOK g.wi.c.IA.b (8 * g.wi.c.IA.W.length) ∧ WrOK g.wi.c.LA.b (8 * g.wi.c.LA.W.length) ∧
      WrOK g.wi.c.RA.b (8 * g.wi.c.RA.W.length) ∧ WrOK g.wi.ob (8 * g.wi.ow.length) ∧
      RdOK s.regs.r15.toBitVec (4 * x.q.img.us.length)
    rw [hrdi]
    exact ⟨hDA', RdOK.of_wr hnmA, RdOK.of_wr hexA, RdOK.of_wr (hS4096.sub 1280 96 (by omega)), hIAw, hLAw, hRAw,
      hOw, RdOK.of_wr hBws'⟩
  case hstk => exact stk_call_r10 hsp hstk
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (pg_end_r10' h14 h15 hkept hends (by xdrop_r10 hm')))
  case hret =>
    intro s1 _
    simp only [PaInd.indC]
    refine wpS_open5_r10 (fun d' IW LW RW OW hφ => ?_)
    obtain ⟨⟨dh, hdh, hds', hdb, hcap, hbb, hbcap⟩, hIWl, hLWl, hRWl, hOWl⟩ := hφ
    have hIWl' : IW.length = g.wi.c.IA.W.length := hIWl
    have hLWl' : LW.length = g.wi.c.LA.W.length := hLWl
    have hRWl' : RW.length = g.wi.c.RA.W.length := hRWl
    have hOWl' : OW.length = g.wi.ow.length := hOWl
    have hds'' : DeclsOK ((pre ++ x.p.decls).push dh) d' := hds'
    xrun hk
    xcut (.ret (qw V cap pre x (wiAfter_r10 g.wi IW LW RW OW d')) { x.p with decls := x.p.decls.push dh } g.s16 g.s24)
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hs16, ?_, ?_, ?_, Grow2.refl _, ⟨⟨hkpI.1.1, hcap.trans hkpI.1.2.1, hbcap.trans hkpI.1.2.2.1, hkpI.1.2.2.2⟩, hdb.trans hkpI.2.1, hbb.trans hkpI.2.2.1, hkpI.2.2.2⟩                                    , ConLecheX86.Prove.Twin.IdKeep.refl' _⟩
      · refine ⟨(x.fl_zero hfirst).2, ?_⟩
        rw [(x.fl_zero hfirst).1]
        refine step_ind_r10 ?_ hdh (hroom _ _)
        rw [hrec, hpl']
        rfl
      · refine ⟨⟨hio.st, hio.nm, hio.lv, hio.ex, hio.cap, hio.nmDec, hio.lvDec, hio.exDec⟩, hok.2.1, ?_,
          lok_after_r10 hlok rfl rfl hIWl' hLWl' hRWl' hOWl' hbb hbcap hdb hcap⟩
        show DeclsOK (pre ++ x.p.decls.push dh) d'
        rw [← append_push]; exact hds''
      · exact ⟨hSA, hVacc, hIdA, declAcc_after_r10 hDA hds hds'' hdb hcap hbb hbcap,
          lacc_after_r10 hLAcc' hIWl' hLWl' hRWl' hOWl'⟩
    · simp only [FMem, PCells, hWc, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, StoreCells2, qw]
      rw [xcap_after_r10]
      simp only [wiAfter_r10]
      simp only [PaInd.Cells, indX_r10] at hm
      rw [hrdi] at hm
      rw [← h14, ← h15, hIWl', hLWl', hRWl', hOWl']
      xsep hm

theorem r_aind' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (hpind : PaInd.indC.Meets dc (Kraken.Labels.label! "pa_ind"))
    (hroom : ∀ ds dh, room ds dh = true)
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.aind g) := by
  intro s hpre m hmem
  refine r_aind_core_r10' hk room dc hpind hroom x R ra t g ?_ s hpre m hmem
  obtain ⟨⟨-, ⟨hok, -⟩, hpl, -⟩, -, -, -, -⟩ := hpre
  have hlok : LOKc cap x.p g.wi := hok.2.2.2
  refine ⟨fun ts cs rs hg => ?_, hlok.nn0, hlok.ib0, hlok.bb64⟩
  rw [hg] at hpl
  obtain ⟨-, -, hL, hA⟩ := hpl
  exact ⟨hL, apartAt_of_take_r10 (fun ot oc oR h1 h2 h3 => hA ts cs rs rfl ot oc oR h1 h2 h3)⟩

end Twin

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
