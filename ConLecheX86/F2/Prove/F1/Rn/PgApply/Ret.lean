import ConLecheX86.F2.Prove.F1.Rn.PgApply.Cuts
import ConLecheX86.F2.Prove.F1.MakerTwinsA
import ConLecheX86.F2.Prove.F1.TwinMakersD
import ConLecheX86.F2.Prove.F1.TwinMakersC
import ConLecheX86.F2.Prove.F1.TwinMakersB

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

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- Region `ret`: the frame popped and the return to the contract's post. -/
theorem r_ret {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (x : ApArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (q : PImg V (W cap pre)) (p' : PState) :
    (cuts V cap pre room dc x R ra t).Region ((pgApplyCT V cap pre room).Outcome (dc + 16) x R ra t)
      (.ret q p') := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hsaved, hrL, hstk, hdc⟩, hres⟩ := hpre
  obtain ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  simp only [FMem] at hmem ⊢
  xrun hk
  xend
  refine Or.inl ⟨rfl, ⟨?_, hdf, hsaved, ?_⟩, hkept, trivial⟩
  · show s.regs.rsp.toBitVec + 16#64 = _
    rw [hsp]; bv_omega
  · apply sysv_ret_mem (by omega)
    rw [hsp, grant_frame s.regs.rsp.toBitVec dc hdc]
    simp only [pgApplyCT, MachineData.noMem]
    refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (Entails.sepExists_right p' (Entails.sepExists_right q (SepProp.pure_intro hres)))))) ?_
    refine Satisfies.mono ?_ hm
    simp only [sepConj_assoc]
    exact sepConj_mono (pointsTo64_memRegion _ _) (entails_refl _)

end ConLecheX86.F2.Prove.F1.Rn.PgApply
