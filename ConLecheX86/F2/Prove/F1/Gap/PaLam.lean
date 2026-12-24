import ConLecheX86.F2.Prove.F1.Gap.TermBase
import ConLecheX86.Prove.F1.PaLam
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

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.Apply (IdImg MapImg IdCells IdAcc wpS_open2 any_absorb)
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1.Apply (MaskCells MaskScr)
open ConLecheX86.F2.Prove.F1.Masks (lmask lmask_lo lmask_hi under_look wpS_jae_r9 covers_lam)
open ConLecheX86.F2.Prove.F1.Gap

namespace ConLecheX86.F2.Prove.F1.Gap.PaLam

/-- `pa_lam:` up to the mask of the first child. -/
def b0 : Program := ⸨prog|
pa_lam:
  movq 1072(%r14), %rax
  cmpq %rax, %rdi
  jae cl_decline
  pushq %rdi
  movq 1040(%r14), %r10
  cmpq %rax, %rcx
  jae cl_reject
  movl $-2147483648, %r9d
  cmpq 4048(%r14), %rcx
  jae pa_lam__xmask1
  movl -536868800(%r10,%rcx,4), %r9d⸩

/-- `pa_lam__xmask1:` the first child, up to the mask of the second. -/
def b1 : Program := ⸨prog|
pa_lam__xmask1:
  movl %r9d, 4032(%r14)
  movl (%r10,%rcx,4), %edi
  testl %edi, %edi
  je cl_reject
  cmpq %rax, %r8
  jae cl_reject
  movl $-2147483648, %r9d
  cmpq 4048(%r14), %r8
  jae pa_lam__xmask2
  movl -536868800(%r10,%r8,4), %r9d⸩

/-- `pa_lam__xmask2:` the second child, the maker, the made node's mask. -/
def b2 : Program := ⸨prog|
pa_lam__xmask2:
  orl %r9d, 4032(%r14)
  movl (%r10,%r8,4), %esi
  testl %esi, %esi
  je cl_reject
  movq (%rsp), %rcx
  cmpl $0, (%r10,%rcx,4)
  jne cl_reject
  callq st_mk_lam
  popq %rcx
  movq 1040(%r14), %rdx
  cmpq 4048(%r14), %rcx
  jae pa_lam__xmask3
  movl 4032(%r14), %r8d
  movl %r8d, -536868800(%rdx,%rcx,4)⸩

/-- `pa_lam__xmask3:` the made node's handle, the counter. -/
abbrev b3 : Program := IdTail.halfExpr "pa_lam__xmask3"

def code : Program := b0 ++ (b1 ++ (b2 ++ b3))

variable [XHost]

abbrev paLamG (V : Tables2) : Contract (GArgs V ExprRec) := applyG V LineRec.expr exprEntryF2 ConLecheX86.Prove.F1.PaLam.regs

set_option maxHeartbeats 2000000 in
/-- The region: the whole routine. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (V : Tables2) (hV : TablesKeep2 V) (dg : Nat)
    (hdg : dg + 16 < 2 ^ 64) (hmk : ConLecheX86.F2.Prove.Store.mkLamC.Meets dg (Kraken.Labels.label! "st_mk_lam"))
    (hgap : ConLecheX86.F2.Prove.F1.IdTail.gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) (x : GArgs V ExprRec) (R : SepProp) (ra : Int64) (t : MachineData) :
    (entryCuts "pa_lam" (paLamG V) (dg + 16) x R ra t).Region ((paLamG V).Outcome (dg + 16) x R ra t) () := by
  have hk1 : XInfixAt b1 (k + b0.length) := (infix_right_at (A := b0) hk rfl).append_left
  have hk2 : XInfixAt b2 (k + b0.length + b1.length) := (infix_right_at (A := b1) (infix_right_at (A := b0) hk rfl) rfl).append_left
  have hk3 : XInfixAt b3 (k + b0.length + b1.length + b2.length) := infix_right_at (A := b2) (infix_right_at (A := b1) (infix_right_at (A := b0) hk rfl) rfl) rfl
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hok, hvok, hdi, hrg⟩, ⟨hsa, hva, hia, hna⟩, hstk⟩ := hpre
  obtain ⟨n, bi, f, a, hx⟩ := ConLecheX86.Prove.F1.PaLam.regs_app hrg
  have hrR : RdOK s.regs.rsp.toBitVec 8 := StackOK.ret (t := s) hstk (by lia)
  have hwP : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := StackOK.wr (t := s) hstk (by lia) (j := 8) (n := 8) (by lia) (by lia)
  have hS := hsa.state
  obtain ⟨hNm, hLv, hEx, -⟩ := id hia
  have hXm : WrOK (x.ids.ex.base - 536868800#64) (4 * x.ids.xl) := hia.xm
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [hx] at hrg
  obtain ⟨hsi, hdx⟩ := hrg
  have hlen := hok.ex.len
  have hxl := hok.masks.xlen
  have hxle := hok.masks.lim
  have hxv : (BitVec.ofNat 64 x.ids.xl).toNat = x.ids.xl := by rw [BitVec.toNat_ofNat]; lia
  have hcap := hok.cap
  rw [applyG_pre, ← h14, ← h15, ConLecheX86.Prove.F1.PaApp.grant_pad_call _ _ hdg]
  simp only [GCells, IdCells, MaskCells, ConLecheX86.Prove.F1.Apply.xmB, ConLecheX86.Prove.F1.Apply.lmB, MaskScr]
  replace hdi : s.regs.rdi.toBitVec.toNat = x.i := hdi
  replace hsi : s.regs.rcx.toBitVec.toNat = f := hsi
  replace hdx : s.regs.r8.toBitVec.toNat = a := hdx
  xstep 4
  · xend
    exact termG_end (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) h14 h15 hdf hkept
      (by first | exact ConLecheX86.Prove.F1.Apply.drop3 hm | exact any_absorb (ConLecheX86.Prove.F1.Apply.drop3 hm) | exact any_absorb (any_absorb (ConLecheX86.Prove.F1.Apply.drop3 hm)))
  rename_i c0
  have i0 := idx_lt hcap hlen c0
  have j0 := idx_lt hcap (Nat.le_refl _) c0
  xstep 4
  · xend
    exact termG_end (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) h14 h15 hdf hkept
      (by first | exact ConLecheX86.Prove.F1.Apply.drop3 hm | exact any_absorb (ConLecheX86.Prove.F1.Apply.drop3 hm) | exact any_absorb (any_absorb (ConLecheX86.Prove.F1.Apply.drop3 hm)))
  rename_i c1
  have i1 := idx_lt hcap hlen c1
  have j1 := idx_lt hcap (Nat.le_refl _) c1
  xstep 2
  refine wpS_jae_r9 rfl (lmask x.ids.exm s.regs.rcx.toBitVec.toNat) (fun h => ?_) (fun h' hlt => ?_) ?_
  · have h28 : x.ids.xl ≤ s.regs.rcx.toBitVec.toNat := by simpa only [BitVec.ult, hxv, decide_eq_false_iff_not, Nat.not_lt] using h
    rw [lmask_hi hxl h28]; rfl
  · have h28 : s.regs.rcx.toBitVec.toNat < x.ids.xl := by simpa only [BitVec.ult, hxv, decide_eq_true_eq] using hlt
    rw [lmask_lo hxl h28] at h'
    refine under_look (b := x.ids.ex.base) (K := 536868800#64) (idx := s.regs.rcx.toBitVec) (vs := x.ids.exm) (n := x.ids.xl) (by xent) (by rw [hxl]; exact h28) hXm (by lia) h28 (fun hmr hok4 => ?_)
    xrun hk stops ["pa_lam__xmask1"]
    exact h'
  refine exit_goto hk1 (label_head hk1 rfl) ?_
  xstep 5
  · xend
    exact termG_end (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) h14 h15 hdf hkept
      (by first | exact ConLecheX86.Prove.F1.Apply.drop3 hm | exact any_absorb (ConLecheX86.Prove.F1.Apply.drop3 hm) | exact any_absorb (any_absorb (ConLecheX86.Prove.F1.Apply.drop3 hm)))
  rename_i w1
  xstep 2
  · xend
    exact termG_end (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) h14 h15 hdf hkept
      (by first | exact ConLecheX86.Prove.F1.Apply.drop3 hm | exact any_absorb (ConLecheX86.Prove.F1.Apply.drop3 hm) | exact any_absorb (any_absorb (ConLecheX86.Prove.F1.Apply.drop3 hm)))
  rename_i c2
  have i2 := idx_lt hcap hlen c2
  have j2 := idx_lt hcap (Nat.le_refl _) c2
  xstep 2
  refine wpS_jae_r9 rfl (lmask x.ids.exm s.regs.r8.toBitVec.toNat) (fun h => ?_) (fun h' hlt => ?_) ?_
  · have h28 : x.ids.xl ≤ s.regs.r8.toBitVec.toNat := by simpa only [BitVec.ult, hxv, decide_eq_false_iff_not, Nat.not_lt] using h
    rw [lmask_hi hxl h28]; rfl
  · have h28 : s.regs.r8.toBitVec.toNat < x.ids.xl := by simpa only [BitVec.ult, hxv, decide_eq_true_eq] using hlt
    rw [lmask_lo hxl h28] at h'
    refine under_look (b := x.ids.ex.base) (K := 536868800#64) (idx := s.regs.r8.toBitVec) (vs := x.ids.exm) (n := x.ids.xl) (by xent) (by rw [hxl]; exact h28) hXm (by lia) h28 (fun hmr hok4 => ?_)
    xrun hk stops ["pa_lam__xmask2"]
    exact h'
  refine exit_goto hk2 (label_head hk2 rfl) ?_
  xrun hk
  rotate_left 2
  have w0 := (by assumption : x.ids.ex.cells.getD ((s.regs.rdi.toBitVec * 4#64).toNat / 4) 0#32 = 0#32)
  have w1 := word_ne (by assumption : (x.ids.ex.cells.getD ((s.regs.rcx.toBitVec * 4#64).toNat / 4) 0#32 == 0#32) = false)
  have w2 := word_ne (by assumption : (x.ids.ex.cells.getD ((s.regs.r8.toBitVec * 4#64).toNat / 4) 0#32 == 0#32) = false)
  rw [idx_word (by lia), hdi] at w0
  rw [idx_word (by lia), hsi] at w1
  rw [idx_word (by lia), hdx] at w2
  rw [idx_word (r := s.regs.rcx.toBitVec) (by lia), idx_word (r := s.regs.r8.toBitVec) (by lia), hsi, hdx]
  have df := hok.exDec _ (hok.ex.look_mem w1)
  have da := hok.exDec _ (hok.ex.look_mem w2)
  · xcallHe hmk with (⟨x.p.st, x.img, (x.ids.ex.cells.getD f 0#32).toNat, (x.ids.ex.cells.getD a 0#32).toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := F)
    case hd => lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hacc => exact hsa
    case hstk =>
      show StackAt dg (s.regs.rsp.toBitVec - 8#64 - 8)
      rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact ConLecheX86.Prove.F1.Apply.StackAt.call16 hstk (by lia)
    case hargs => exact ⟨hok.st, df, da, word_reg _, word_reg _⟩
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (termG_end (Or.inr (Or.inr hends.1)) (hends.2.2.1.trans h14) (hends.2.2.2.1.trans h15) hends.2.2.2.2.1
        (ConLecheX86.Prove.F1.Apply.Kept.trans' hkept hends.2.2.2.2.2) (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    case hret =>
      intro s' _
      refine wpS_open2 (fun st' img' hφ => ?_)
      obtain ⟨hmk, hok', hgr⟩ := hφ
      simp only [afterCall] at hmk
      obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.1 df
      obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.1 da
      obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkLam2_spec hok.st.wf hef hea hmk
      xstep 1
      show wpS (IdTail.tailExpr "pa_lam__xmask3") _ _ _ _
      refine wpS_conseq ?_ (term_tail hdg (IdTail.end_expr hgap hk3) (fun st h => Or.inl h) ?_ ?_ rfl ?_ (by rw [← hsp]; exact hal) (by rw [← hsp]; exact hstk) hok (by rw [← h14, ← h15]; exact hsa) hia (by rw [← h14]; exact hna)
        ?_ (by lia) w0 rfl ?_ hX hok' (by rw [hdec]; rfl) (hV.lam hmk hok.st hok' hgr hvok) (by rw [← h14]; exact hva) hgr
        (k := lmask x.ids.exm f ||| lmask x.ids.exm a) (fun _ => covers_lam hok.st.wf df da hmk (hok.masks.ex.lmask w1) (hok.masks.ex.lmask w2)))
      · intro m hm
        rw [← hsp, ← h14, ← h15, ConLecheX86.Prove.F1.PaApp.grant_pad_call _ _ hdg]
        simp only [GCellsK, IdCells, MaskCells, ConLecheX86.Prove.F1.Apply.xmB, ConLecheX86.Prove.F1.Apply.lmB]
        refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left (pointsTo64_memRegion _ s.regs.rdi.toBitVec)))) ?_
        xsep hm
      · exact hsp
      · exact ⟨hbx, hbp, h12, h13, h14, h15⟩
      · exact hkept
      · exact hdi
      · rw [hx]
        simp only [exprIds, exprNodeMkF2, hok.ex.look w1, hok.ex.look w2, bind, Except.bind, hmk, liftO]
  all_goals
    xend
    exact termG_end (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) h14 h15 hdf hkept
      (by first | exact ConLecheX86.Prove.F1.Apply.drop3 hm | exact any_absorb (ConLecheX86.Prove.F1.Apply.drop3 hm) | exact any_absorb (any_absorb (ConLecheX86.Prove.F1.Apply.drop3 hm)))

end ConLecheX86.F2.Prove.F1.Gap.PaLam
