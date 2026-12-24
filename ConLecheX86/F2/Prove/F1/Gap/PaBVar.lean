import ConLecheX86.F2.Prove.F1.Gap.TermBase
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.Prove.F1.PaBVar
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F1.ApplySteps2F104
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.F1.ApplyLN

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.Apply (IdImg MapImg IdCells IdAcc wpS_open2 any_absorb)
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F1.Gap

namespace ConLecheX86.F2.Prove.F1.Gap.PaBVar

/-- `pa_bvar:` up to the mask 0. -/
def b0 : Program := ⸨prog|
pa_bvar:
  movq 1072(%r14), %rax
  cmpq %rax, %rdi
  jae cl_decline
  pushq %rdi
  movq 1040(%r14), %r10
  movq (%rsp), %rcx
  cmpl $0, (%r10,%rcx,4)
  jne cl_reject
  movq %rsi, %rdi
  callq st_mk_bvar
  popq %rcx
  movq 1040(%r14), %rdx
  cmpq 4048(%r14), %rcx
  jae pa_bvar__xmask1
  movl $0, -536868800(%rdx,%rcx,4)⸩

/-- `pa_bvar__xmask1:` the handle, the counter. -/
abbrev b1 : Program := IdTail.halfExpr "pa_bvar__xmask1"

def code : Program := b0 ++ b1

variable [XHost]

abbrev paBVarG (V : Tables2) : Contract (GArgs V ExprRec) := applyG V LineRec.expr exprEntryF2 ConLecheX86.Prove.F1.PaBVar.regs

/-- The region: the whole routine. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dg : Nat)
    (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets dg (Kraken.Labels.label! "st_mk_bvar"))
    (hgap : ConLecheX86.F2.Prove.F1.IdTail.gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) (x : GArgs V ExprRec) (R : SepProp) (ra : Int64) (t : MachineData) :
    (entryCuts "pa_bvar" (paBVarG V) (dg + 16) x R ra t).Region ((paBVarG V).Outcome (dg + 16) x R ra t) () := by
  have hk1 : XInfixAt b1 (k + b0.length) := infix_right_at (A := b0) hk rfl
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hok, hvok, hdi, hrg⟩, ⟨hsa, hva, hia, hna⟩, hstk⟩ := hpre
  obtain ⟨kb, hx⟩ := ConLecheX86.Prove.F1.PaBVar.regs_bvar hrg
  have hrR : RdOK s.regs.rsp.toBitVec 8 := StackOK.ret (t := s) hstk (by lia)
  have hwP : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := StackOK.wr (t := s) hstk (by lia) (j := 8) (n := 8) (by lia) (by lia)
  have hS := hsa.state
  obtain ⟨hNm, hLv, hEx, -⟩ := id hia
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [hx] at hrg
  replace hrg : s.regs.rsi.toBitVec.toNat = kb := hrg
  have hlen := hok.ex.len
  have hcap := hok.cap
  rw [applyG_pre, ← h14, ← h15, ConLecheX86.Prove.F1.PaApp.grant_pad_call _ _ hdg]
  simp only [GCells, IdCells]
  replace hdi : s.regs.rdi.toBitVec.toNat = x.i := hdi
  xrun hk
  rotate_left 1
  have i0 := idx_lt hcap hlen (by assumption : s.regs.rdi.toBitVec.ult _ = true)
  have j0 := idx_lt hcap (Nat.le_refl _) (by assumption : s.regs.rdi.toBitVec.ult _ = true)
  xrun hk
  rotate_left 1
  have w0 := (by assumption : x.ids.ex.cells.getD ((s.regs.rdi.toBitVec * 4#64).toNat / 4) 0#32 = 0#32)
  rw [idx_word (by lia), hdi] at w0
  · xcallHe hmk with (⟨x.p.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F)
    case hd => lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hacc => exact ⟨hsa, hva, trivial⟩
    case hstk =>
      show StackAt dg (s.regs.rsp.toBitVec - 8#64 - 8)
      rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact ConLecheX86.Prove.F1.Apply.StackAt.call16 hstk (by lia)
    case hargs => exact ⟨hok.st, hvok, trivial⟩
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (termG_end (Or.inr (Or.inr hends.1)) (hends.2.2.1.trans h14) (hends.2.2.2.1.trans h15) hends.2.2.2.2.1
        (ConLecheX86.Prove.F1.Apply.Kept.trans' hkept hends.2.2.2.2.2) (any_absorb (any_absorb (any_absorb hm')))))
    case hret =>
      intro s' _
      refine ConLecheX86.Prove.F1.PaBVar.wpS_open3 (fun st' img' vi' hφ => ?_)
      obtain ⟨hmk, hok', hvok', hva', hgr, -⟩ := hφ
      simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hmk
      rw [show s.noMem.regs.rsi.toBitVec.toNat = kb from hrg] at hmk
      obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkBVar2_spec hok.st.wf hmk
      xstep 1
      show wpS (IdTail.tailLeaf "pa_bvar__xmask1") _ _ _ _
      refine wpS_conseq ?_ (term_tailA hdg (IdTail.end_leaf hgap hk1) (fun st h => Or.inl h) ?_ ?_ rfl ?_ (by rw [← hsp]; exact hal) (by rw [← hsp]; exact hstk) hok (by rw [← h14, ← h15]; exact hsa) hia (by rw [← h14]; exact hna)
        ?_ (by lia) w0 rfl ?_ hX hok' (by rw [hdec]; rfl) hvok' (by rw [← h14]; exact hva') hgr (fun k => ConLecheX86.F2.Prove.F1.Masks.covers_bvar hdec _ k))
      · intro m hm
        rw [← hsp, ← h14, ← h15, ConLecheX86.Prove.F1.PaApp.grant_pad_call _ _ hdg]
        simp only [GCells, IdCells]
        refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left (pointsTo64_memRegion _ s.regs.rdi.toBitVec)))) ?_
        xsep hm
      · exact hsp
      · exact ⟨hbx, hbp, h12, h13, h14, h15⟩
      · exact hkept
      · exact hdi
      · rw [hx]
        simp only [exprIds, exprNodeMkF2, bind, Except.bind, hmk, liftO]
  all_goals
    xend
    exact termG_end (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) h14 h15 hdf hkept
      (by first | exact ConLecheX86.Prove.F1.Apply.drop3 hm | exact any_absorb (ConLecheX86.Prove.F1.Apply.drop3 hm))

end ConLecheX86.F2.Prove.F1.Gap.PaBVar
