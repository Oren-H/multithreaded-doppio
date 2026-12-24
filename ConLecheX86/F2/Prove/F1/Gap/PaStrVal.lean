import ConLecheX86.F2.Prove.F1.Gap.LitBase
import ConLecheX86.Prove.F1.PaStrVal
import ConLecheX86.F2.Prove.F1.ApplyStepsWalk02
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F1.ApplyB
import ConLecheX86.Prove.F1.ApplyB
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Prove.F1.PaByteValCode

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.Apply (IdImg IdCells IdAcc any_absorb)
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1.PaStrVal (regs buf bufAcc)

namespace ConLecheX86.F2.Prove.F1.Gap.PaStrVal
open ConLecheX86.F2.Prove.F1.Gap ConLecheX86.F2.Prove.F1.Gap.Lit ConLecheX86.F2.Prove.F1.IdTail

def b0 : Program := ⸨prog|
pa_strval:
  movq 1072(%r14), %rax
  cmpq %rax, %rdi
  jae cl_decline
  pushq %rdi
  movq 1040(%r14), %r10
  movq (%rsp), %rcx
  cmpl $0, (%r10,%rcx,4)
  jne cl_reject
  movq %rsi, %rdi
  movq %rdx, %rsi
  callq st_intern_str
  movl %eax, %edi
  callq st_mk_strlit
  popq %rcx
  movq 1040(%r14), %rdx
  cmpq 4048(%r14), %rcx
  jae pa_strval__xmask1
  movl $0, -536868800(%rdx,%rcx,4)⸩

/-- The handle and the counter. -/
abbrev b1 : Program := halfExpr "pa_strval__xmask1"

abbrev code : Program := b0 ++ b1

variable [XHost]

/-- **The contract of `pa_strval`** with the word `lr` at `S_LIT_RES`: the bytes at `rsi`, their number in `rdx`. -/
abbrev litGB (V : Tables2) (lr : BitVec 64) : Contract (GArgs V ExprRec) := applyGB V LineRec.expr exprEntryF2 regs (buf lr) bufAcc (fun p => LitResOK p.st lr)

inductive Cut | entry

def cuts (V : Tables2) (lr : BitVec 64) (dg : Nat) (x : GArgs V ExprRec) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pa_strval"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (litGB V lr).args x s.noMem ∧ (litGB V lr).acc x s.noMem ∧
        StackAt (dg + 16) s.regs.rsp.toBitVec
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗ ((litGB V lr).pre x s.noMem ∗ R))
  meas
    | .entry => fun _ => 0

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (V : Tables2) (lr : BitVec 64) (dg : Nat) (hdg : dg + 16 < 2 ^ 64) (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap"))
    (hin : ∀ b : String, (ConLecheX86.F2.Prove.Store.internStrVC V b).Meets dg (Kraken.Labels.label! "st_intern_str"))
    (hmk : (ConLecheX86.F2.Prove.Store.mkStrLitVC V lr).Meets dg (Kraken.Labels.label! "st_mk_strlit")) (x : GArgs V ExprRec) {xs : String} (hx : x.r = .strVal xs)
    (R : SepProp) (ra : Int64) (t : MachineData) : (cuts V lr dg x R ra t).Region ((litGB V lr).Outcome (dg + 16) x R ra t) .entry := by
  have hk1 : XInfixAt b1 (k + b0.length) := infix_right_at (A := b0) hk rfl
  xenter hk
  obtain ⟨hreg, hdf, hkept, hal, ⟨hG, hvok, hdi, hrg, hinv⟩, ⟨hsa, hva, hia, hna, hba⟩, hstk⟩ := hpre
  have hrR : RdOK s.regs.rsp.toBitVec 8 := StackOK.ret (t := s) hstk (by lia)
  have hS := hsa.state
  obtain ⟨hNm, hLv, hEx, -⟩ := id hia
  rw [hx] at hrg hba
  replace hrg : s.regs.rdx.toBitVec.toNat = ((utf8Bytes xs).map UInt8.toBitVec).length := hrg
  replace hba : RdOK s.regs.rsi.toBitVec ((utf8Bytes xs).map UInt8.toBitVec).length := hba
  have hbuf : buf lr x.r s.noMem = ((s.regs.rsi.toBitVec ↦ᵣ ((utf8Bytes xs).map UInt8.toBitVec)) ∗ LitCell s.regs.r14.toBitVec lr) := by rw [hx]; rfl
  have hbt : buf lr x.r t.noMem = ((t.regs.rsi.toBitVec ↦ᵣ ((utf8Bytes xs).map UInt8.toBitVec)) ∗ LitCell t.regs.r14.toBitVec lr) := by rw [hx]; rfl
  have hlen := hG.ex.len
  have hcap := hG.cap
  have h14 : s.regs.r14 = t.regs.r14 := by rw [hreg]
  have h15 : s.regs.r15 = t.regs.r15 := by rw [hreg]
  have hpw := push_wr hdg hstk
  have hpw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hpw.within (by rw [BitVec.sub_self]; decide)
  have hpr8 : RdOK (s.regs.rsp.toBitVec - 8#64) 8 := RdOK.of_wr hpw8
  rw [gb_pre, hbuf, ConLecheX86.Prove.F1.PaBVar.grant_pad_call _ _ hdg]
  unfold GCells IdCells
  xstep 4
  · xend
    exact gb_end (by first | exact GiveUp.decline | exact GiveUp.reject) h14 h15 hdf hkept (by first | exact ConLecheX86.Prove.F1.Apply.drop3 hm | exact drop4 hm)
  rename_i c0
  have hi := idx_lt hcap c0
  have i0 := idx_word (r := s.regs.rdi.toBitVec) (by lia)
  have l0 : (s.regs.rdi.toBitVec * 4#64).toNat / 4 < x.ids.ex.cells.length := by lia
  xstep 5
  · xend
    exact gb_end (by first | exact GiveUp.decline | exact GiveUp.reject) h14 h15 hdf hkept (by first | exact ConLecheX86.Prove.F1.Apply.drop3 hm | exact drop4 hm)
  rename_i w0
  rw [i0] at w0
  xstep 2
  xcallHe (hin xs) with (⟨x.p.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F)
  case hd => lia
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.internStrVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hacc => exact ⟨hsa, hva, hba⟩
  case hstk =>
    show StackAt dg (s.regs.rsp.toBitVec - 8#64 - 8)
    rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact ConLecheX86.Prove.F1.Apply.StackAt.call16 hstk (by lia)
  case hargs => exact ⟨hG.st, hvok, hrg⟩
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (gb_end (by rw [hends.1]; exact GiveUp.exhausted) (hends.2.2.1.trans h14) (hends.2.2.2.1.trans h15) hends.2.2.2.2.1
      (ConLecheX86.Prove.F1.Apply.Kept.trans' hkept hends.2.2.2.2.2) (by first | exact any_absorb (any_absorb (any_absorb hm')) | exact any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
  case hret =>
    intro s1 _
    refine ConLecheX86.Prove.F1.PaBVar.wpS_open3 (fun st1 img1 vi1 hφ => ?_)
    obtain ⟨hmk1, hok1, hvok1, hva1, hgr1, -⟩ := hφ
    simp only [afterCall] at hmk1
    obtain ⟨-, hX1, hdecS⟩ := ConLecheX86.Link.internSC2_spec hG.st.wf hmk1
    have hdecS' : (st1.decodeS s1.regs.rax.toBitVec.toNat).isSome := by rw [hdecS]; rfl
    have hs32 := ConLecheX86.F2.Prove.F1.Apply.lt32_of_decodeS hok1 hdecS'
    have hr1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = s1.regs.rax.toBitVec.toNat := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hs32, Nat.mod_eq_of_lt (by lia)]
    have hinv1 : LitResOK st1 lr := ConLecheX86.F2.Prove.F1.Apply.LitResOK.internC2 (v := .s xs) hinv hmk1
    xstep 1
    xcallHe hmk with (⟨st1, img1, vi1⟩ : MkArgs2 V) (frame := F2)
    case hd => lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkStrLitVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => rfl
    case hacc => exact ⟨StoreAcc2.of_grow hsa hgr1, hva1, trivial⟩
    case hstk =>
      show StackAt dg (s.regs.rsp.toBitVec - 8#64 - 8)
      rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact ConLecheX86.Prove.F1.Apply.StackAt.call16 hstk (by lia)
    case hargs =>
      refine ⟨hok1, hvok1, hinv1, ?_⟩
      simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64]
      rw [hr1]; exact hdecS'
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (gb_end (by rw [hends.1]; exact GiveUp.exhausted) (hends.2.2.1.trans h14) (hends.2.2.2.1.trans h15) hends.2.2.2.2.1
        (ConLecheX86.Prove.F1.Apply.Kept.trans' hkept hends.2.2.2.2.2)
        (by first | exact any_absorb (any_absorb (any_absorb hm')) | exact any_absorb (any_absorb (any_absorb (any_absorb hm'))) | exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm')))))))
    case hret =>
      intro s' _
      refine ConLecheX86.Prove.F1.PaBVar.wpS_open3 (fun st' img' vi' hφ => ?_)
      obtain ⟨hmk2, hok', hvok', hva', hgr2, -⟩ := hφ
      simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hmk2
      rw [hr1] at hmk2
      obtain ⟨sx, hsx⟩ := Option.isSome_iff_exists.1 hdecS'
      obtain ⟨-, hX2, hdec⟩ := ConLecheX86.Link.mkStrLit2_spec hok1.wf hsx hmk2
      have hinv2 : LitResOK st' lr := ConLecheX86.F2.Prove.F1.Apply.LitResOK.intern (v := .e (.strLit _)) hinv1 hmk2
      xstep 1
      have hnode : exprNodeMkF2 x.p (exprIds x.m.names.word x.m.levels.word x.m.exprs.word (.strVal xs)) = .ok (s'.regs.rax.toBitVec.toNat, st') := by
        simp only [exprIds, exprNodeMkF2, bind, Except.bind, liftO, hmk1, hmk2]
      refine wpS_conseq (fun m hm => Satisfies.mono (gb_mem hdg (S := StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img') (C := V.cells s.regs.r14.toBitVec vi')
        (G := GCells s.regs.r14.toBitVec x.ids x.g) (B := (s.regs.rsi.toBitVec ↦ᵣ ((utf8Bytes xs).map UInt8.toBitVec)) ∗ LitCell s.regs.r14.toBitVec lr) (F := R) (a := ra.toBitVec) (v := s.regs.rdi.toBitVec)
        (r := s.regs.rsp.toBitVec) (by unfold GCells IdCells; xent)) hm) ?_
      rw [hreg, ← hbt]
      refine gb_tailA (V := V) (mk := LineRec.expr) (entry := exprEntryF2) (regs := regs) (B := buf lr) (bacc := bufAcc) (inv := fun p => LitResOK p.st lr) (t := t) (end_leaf hgap hk1) hdg (fun st h => Or.inl h)
        ?_ ?_ ?_ ?_ (hreg ▸ hal) (hreg ▸ hstk) ?_ hG hia (hreg ▸ hna) (hreg ▸ hsa) (hdi ▸ hi) (hdi ▸ w0) (hX1.trans hX2) hok' hvok' (hreg ▸ hva') (Grow2.trans hgr1 hgr2) ?_ (fun k => ConLecheX86.F2.Prove.F1.Masks.covers_lit hdec _ k) hinv2 ?_
      · rfl
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rfl
      · exact hkept
      · show t.regs.rdi.toBitVec.toNat = x.i
        rw [← hreg]; exact hdi
      · show (st'.decodeE s'.regs.rax.toBitVec.toNat).isSome = true
        rw [hdec]; rfl
      · exact fun hn hf => by rw [hx]; exact expr_step hn hf hnode

end ConLecheX86.F2.Prove.F1.Gap.PaStrVal
