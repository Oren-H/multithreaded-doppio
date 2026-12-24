import ConLecheX86.F2.Prove.F1.Gap.LitBase
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.Prove.F1.PaBVar
import ConLecheX86.Prove.F1.PaLet
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.Apply (IdImg IdCells IdAcc any_absorb)
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1.Apply (MaskCells MaskScr)
open ConLecheX86.F2.Prove.F1.Masks (lmask lmask_lo lmask_hi under_look wpS_jae_r9 covers_let)
open ConLecheX86.Prove.F1.PaLet (regs)

namespace ConLecheX86.F2.Prove.F1.Gap.PaLet
open ConLecheX86.F2.Prove.F1.Gap ConLecheX86.F2.Prove.F1.Gap.Lit ConLecheX86.F2.Prove.F1.IdTail

def b0 : Program := ⸨prog|
pa_let:
  movq 1072(%r14), %rax
  cmpq %rax, %rdi
  jae cl_decline
  pushq %rdi
  movq 1040(%r14), %r10
  cmpq %rax, %rdx
  jae cl_reject
  movl $-2147483648, %r9d
  cmpq 4048(%r14), %rdx
  jae pa_let__xmask1
  movl -536868800(%r10,%rdx,4), %r9d⸩

/-- `pa_let__xmask1:` the type, up to the value's mask. -/
def b1 : Program := ⸨prog|
pa_let__xmask1:
  movl %r9d, 4032(%r14)
  movl (%r10,%rdx,4), %edi
  testl %edi, %edi
  je cl_reject
  cmpq %rax, %rcx
  jae cl_reject
  movl $-2147483648, %r9d
  cmpq 4048(%r14), %rcx
  jae pa_let__xmask2
  movl -536868800(%r10,%rcx,4), %r9d⸩

/-- `pa_let__xmask2:` the value, up to the body's mask. -/
def b2 : Program := ⸨prog|
pa_let__xmask2:
  orl %r9d, 4032(%r14)
  movl (%r10,%rcx,4), %esi
  testl %esi, %esi
  je cl_reject
  cmpq %rax, %r8
  jae cl_reject
  movl $-2147483648, %r9d
  cmpq 4048(%r14), %r8
  jae pa_let__xmask3
  movl -536868800(%r10,%r8,4), %r9d⸩

/-- `pa_let__xmask3:` the body, the maker, up to the store of the line's mask. -/
def b3 : Program := ⸨prog|
pa_let__xmask3:
  orl %r9d, 4032(%r14)
  movl (%r10,%r8,4), %edx
  testl %edx, %edx
  je cl_reject
  movq (%rsp), %rcx
  cmpl $0, (%r10,%rcx,4)
  jne cl_reject
  callq st_mk_let
  popq %rcx
  movq 1040(%r14), %rdx
  cmpq 4048(%r14), %rcx
  jae pa_let__xmask4
  movl 4032(%r14), %r8d
  movl %r8d, -536868800(%rdx,%rcx,4)⸩

/-- The handle and the counter. -/
abbrev b4 : Program := halfExpr "pa_let__xmask4"

def code : Program := b0 ++ (b1 ++ (b2 ++ (b3 ++ b4)))

variable [XHost]

/-- The contract, in the form with a buffer (none here). -/
abbrev letGB (V : Tables2) : Contract (GArgs V ExprRec) := applyGB V LineRec.expr exprEntryF2 regs (fun _ _ => emp) (fun _ _ => True) (fun _ => True)

inductive Cut | entry

def cuts (V : Tables2) (dg : Nat) (x : GArgs V ExprRec) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pa_let"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (letGB V).args x s.noMem ∧ (letGB V).acc x s.noMem ∧ StackAt (dg + 16) s.regs.rsp.toBitVec
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗ ((letGB V).pre x s.noMem ∗ R))
  meas
    | .entry => fun _ => 0

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dg : Nat) (hdg : dg + 16 < 2 ^ 64) (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap"))
    (hmk : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets dg (Kraken.Labels.label! "st_mk_let")) (x : GArgs V ExprRec) {n : Nat} {ty vl bd : Nat} {nd : Bool} (hx : x.r = .letE n ty vl bd nd)
    (R : SepProp) (ra : Int64) (t : MachineData) : (cuts V dg x R ra t).Region ((letGB V).Outcome (dg + 16) x R ra t) .entry := by
  have hk1 : XInfixAt b1 (k + b0.length) := (infix_right_at (A := b0) hk rfl).append_left
  have hk2 : XInfixAt b2 (k + b0.length + b1.length) := (infix_right_at (A := b1) (infix_right_at (A := b0) hk rfl) rfl).append_left
  have hk3 : XInfixAt b3 (k + b0.length + b1.length + b2.length) := (infix_right_at (A := b2) (infix_right_at (A := b1) (infix_right_at (A := b0) hk rfl) rfl) rfl).append_left
  have hk4 : XInfixAt b4 (k + b0.length + b1.length + b2.length + b3.length) := infix_right_at (A := b3) (infix_right_at (A := b2) (infix_right_at (A := b1) (infix_right_at (A := b0) hk rfl) rfl) rfl) rfl
  xenter hk
  obtain ⟨hreg, hdf, hkept, hal, ⟨hG, hvok, hdi, hrg, -⟩, ⟨hsa, hva, hia, hna, -⟩, hstk⟩ := hpre
  have hrR : RdOK s.regs.rsp.toBitVec 8 := StackOK.ret (t := s) hstk (by lia)
  have hS := hsa.state
  obtain ⟨hNm, hLv, hEx, -⟩ := id hia
  have hXm : WrOK (x.ids.ex.base - 536868800#64) (4 * x.ids.xl) := hia.xm
  rw [hx] at hrg
  obtain ⟨hdx, hcx, hr8⟩ := hrg
  have hlen := hG.ex.len
  have hxl := hG.masks.xlen
  have hlim := hG.masks.lim
  have hxm : x.ids.xl % 2 ^ 64 = x.ids.xl := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hlim (by decide))
  have hcap := hG.cap
  have h14 : s.regs.r14 = t.regs.r14 := by rw [hreg]
  have h15 : s.regs.r15 = t.regs.r15 := by rw [hreg]
  have hpw := push_wr hdg hstk
  have hpw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hpw.within (by rw [BitVec.sub_self]; decide)
  have hpr8 : RdOK (s.regs.rsp.toBitVec - 8#64) 8 := RdOK.of_wr hpw8
  rw [gb_pre, ConLecheX86.Prove.F1.PaBVar.grant_pad_call _ _ hdg]
  unfold GCells IdCells MaskCells ConLecheX86.Prove.F1.Apply.xmB ConLecheX86.Prove.F1.Apply.lmB MaskScr
  xstep 4
  · xend
    exact gb_end (by first | exact GiveUp.decline | exact GiveUp.reject) h14 h15 hdf hkept (by first | exact ConLecheX86.Prove.F1.Apply.drop3 hm | exact drop4 hm | exact any_absorb (drop4 hm))
  rename_i c0
  have hi := idx_lt hcap c0
  xstep 4
  · xend
    exact gb_end (by first | exact GiveUp.decline | exact GiveUp.reject) h14 h15 hdf hkept (by first | exact ConLecheX86.Prove.F1.Apply.drop3 hm | exact drop4 hm | exact any_absorb (drop4 hm))
  rename_i c1
  have h1 := idx_lt hcap c1
  have i1 := idx_word (r := s.regs.rdx.toBitVec) (by lia)
  have l1 : (s.regs.rdx.toBitVec * 4#64).toNat / 4 < x.ids.ex.cells.length := by lia
  xstep 2
  refine wpS_jae_r9 rfl (lmask x.ids.exm s.regs.rdx.toBitVec.toNat) (fun h => ?_) (fun h' hlt => ?_) ?_
  · have hge : x.ids.xl ≤ s.regs.rdx.toBitVec.toNat := by simpa only [BitVec.ult, BitVec.toNat_ofNat, hxm, decide_eq_false_iff_not, Nat.not_lt] using h
    rw [lmask_hi hxl hge]; rfl
  · have hlx : s.regs.rdx.toBitVec.toNat < x.ids.xl := by simpa only [BitVec.ult, BitVec.toNat_ofNat, hxm, decide_eq_true_eq] using hlt
    rw [lmask_lo hxl hlx] at h'
    refine under_look (b := x.ids.ex.base) (K := 536868800#64) (idx := s.regs.rdx.toBitVec) (vs := x.ids.exm) (n := x.ids.xl) (by xent) (by rw [hxl]; exact hlx) hXm (by lia) hlx (fun hmr hok4 => ?_)
    xrun hk stops ["pa_let__xmask1"]
    exact h'
  refine exit_goto hk1 (label_head hk1 rfl) ?_
  xstep 5
  · xend
    exact gb_end (by first | exact GiveUp.decline | exact GiveUp.reject) h14 h15 hdf hkept (by first | exact ConLecheX86.Prove.F1.Apply.drop3 hm | exact drop4 hm | exact any_absorb (drop4 hm))
  rename_i w1
  xstep 2
  · xend
    exact gb_end (by first | exact GiveUp.decline | exact GiveUp.reject) h14 h15 hdf hkept (by first | exact ConLecheX86.Prove.F1.Apply.drop3 hm | exact drop4 hm | exact any_absorb (drop4 hm))
  rename_i c2
  have h2 := idx_lt hcap c2
  have i2 := idx_word (r := s.regs.rcx.toBitVec) (by lia)
  have l2 : (s.regs.rcx.toBitVec * 4#64).toNat / 4 < x.ids.ex.cells.length := by lia
  xstep 2
  refine wpS_jae_r9 rfl (lmask x.ids.exm s.regs.rcx.toBitVec.toNat) (fun h => ?_) (fun h' hlt => ?_) ?_
  · have hge : x.ids.xl ≤ s.regs.rcx.toBitVec.toNat := by simpa only [BitVec.ult, BitVec.toNat_ofNat, hxm, decide_eq_false_iff_not, Nat.not_lt] using h
    rw [lmask_hi hxl hge]; rfl
  · have hlx : s.regs.rcx.toBitVec.toNat < x.ids.xl := by simpa only [BitVec.ult, BitVec.toNat_ofNat, hxm, decide_eq_true_eq] using hlt
    rw [lmask_lo hxl hlx] at h'
    refine under_look (b := x.ids.ex.base) (K := 536868800#64) (idx := s.regs.rcx.toBitVec) (vs := x.ids.exm) (n := x.ids.xl) (by xent) (by rw [hxl]; exact hlx) hXm (by lia) hlx (fun hmr hok4 => ?_)
    xrun hk stops ["pa_let__xmask2"]
    exact h'
  refine exit_goto hk2 (label_head hk2 rfl) ?_
  xstep 5
  · xend
    exact gb_end (by first | exact GiveUp.decline | exact GiveUp.reject) h14 h15 hdf hkept (by first | exact ConLecheX86.Prove.F1.Apply.drop3 hm | exact drop4 hm | exact any_absorb (drop4 hm))
  rename_i w2
  xstep 2
  · xend
    exact gb_end (by first | exact GiveUp.decline | exact GiveUp.reject) h14 h15 hdf hkept (by first | exact ConLecheX86.Prove.F1.Apply.drop3 hm | exact drop4 hm | exact any_absorb (drop4 hm))
  rename_i c3
  have h3 := idx_lt hcap c3
  have i3 := idx_word (r := s.regs.r8.toBitVec) (by lia)
  have l3 : (s.regs.r8.toBitVec * 4#64).toNat / 4 < x.ids.ex.cells.length := by lia
  xstep 2
  refine wpS_jae_r9 rfl (lmask x.ids.exm s.regs.r8.toBitVec.toNat) (fun h => ?_) (fun h' hlt => ?_) ?_
  · have hge : x.ids.xl ≤ s.regs.r8.toBitVec.toNat := by simpa only [BitVec.ult, BitVec.toNat_ofNat, hxm, decide_eq_false_iff_not, Nat.not_lt] using h
    rw [lmask_hi hxl hge]; rfl
  · have hlx : s.regs.r8.toBitVec.toNat < x.ids.xl := by simpa only [BitVec.ult, BitVec.toNat_ofNat, hxm, decide_eq_true_eq] using hlt
    rw [lmask_lo hxl hlx] at h'
    refine under_look (b := x.ids.ex.base) (K := 536868800#64) (idx := s.regs.r8.toBitVec) (vs := x.ids.exm) (n := x.ids.xl) (by xent) (by rw [hxl]; exact hlx) hXm (by lia) hlx (fun hmr hok4 => ?_)
    xrun hk stops ["pa_let__xmask3"]
    exact h'
  refine exit_goto hk3 (label_head hk3 rfl) ?_
  xstep 5
  · xend
    exact gb_end (by first | exact GiveUp.decline | exact GiveUp.reject) h14 h15 hdf hkept (by first | exact ConLecheX86.Prove.F1.Apply.drop3 hm | exact drop4 hm | exact any_absorb (drop4 hm))
  rename_i w3
  have i0 := idx_word (r := s.regs.rdi.toBitVec) (by lia)
  have l0 : (s.regs.rdi.toBitVec * 4#64).toNat / 4 < x.ids.ex.cells.length := by lia
  xstep 3
  · xend
    exact gb_end (by first | exact GiveUp.decline | exact GiveUp.reject) h14 h15 hdf hkept (by first | exact ConLecheX86.Prove.F1.Apply.drop3 hm | exact drop4 hm | exact any_absorb (drop4 hm))
  rename_i w0
  rw [i0] at w0
  rw [i1] at w1
  rw [i2] at w2
  rw [i3] at w3
  rw [i1, i2, i3]
  rw [hdx] at w1 i1
  rw [hcx] at w2 i2
  rw [hr8] at w3 i3
  rw [hdx, hcx, hr8]
  have w1' := word_ne w1
  have w2' := word_ne w2
  have w3' := word_ne w3
  have k1 := hG.ex.look w1'
  have k2 := hG.ex.look w2'
  have k3 := hG.ex.look w3'
  have d1 := hG.exDec _ (hG.ex.look_mem w1')
  have d2 := hG.exDec _ (hG.ex.look_mem w2')
  have d3 := hG.exDec _ (hG.ex.look_mem w3')
  xcallHe hmk with (⟨x.p.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F)
  case hd => lia
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hacc => exact ⟨hsa, hva, trivial⟩
  case hstk =>
    show StackAt dg (s.regs.rsp.toBitVec - 8#64 - 8)
    rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact ConLecheX86.Prove.F1.Apply.StackAt.call16 hstk (by lia)
  case hargs =>
    refine ⟨hG.st, hvok, ?_, ?_, ?_⟩
    · show (x.p.st.decodeE (BitVec.setWidth 64 _).toNat).isSome = true
      rw [word_reg]; exact d1
    · show (x.p.st.decodeE (BitVec.setWidth 64 _).toNat).isSome = true
      rw [word_reg]; exact d2
    · show (x.p.st.decodeE (BitVec.setWidth 64 _).toNat).isSome = true
      rw [word_reg]; exact d3
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (gb_end (by rw [hends.1]; exact GiveUp.exhausted) (hends.2.2.1.trans h14) (hends.2.2.2.1.trans h15) hends.2.2.2.2.1
      (ConLecheX86.Prove.F1.Apply.Kept.trans' hkept hends.2.2.2.2.2) (by first | exact any_absorb (any_absorb (any_absorb hm')) | exact any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
  case hret =>
    intro s' _
    refine ConLecheX86.Prove.F1.PaBVar.wpS_open3 (fun st' img' vi' hφ => ?_)
    obtain ⟨hmk1, hok', hvok', hva', hgr, -⟩ := hφ
    simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64, word_reg] at hmk1
    obtain ⟨e1, he1⟩ := Option.isSome_iff_exists.1 d1
    obtain ⟨e2, he2⟩ := Option.isSome_iff_exists.1 d2
    obtain ⟨e3, he3⟩ := Option.isSome_iff_exists.1 d3
    obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkLetE2_spec hG.st.wf he1 he2 he3 hmk1
    xstep 1
    have hnode : exprNodeMkF2 x.p (exprIds x.m.names.word x.m.levels.word x.m.exprs.word (.letE n ty vl bd nd)) = .ok (s'.regs.rax.toBitVec.toNat, st') := by
      simp only [exprIds, exprNodeMkF2, k1, k2, k3, bind, Except.bind, hmk1]; rfl
    refine wpS_conseq (fun m hm => Satisfies.mono (gb_mem hdg (S := StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img') (C := V.cells s.regs.r14.toBitVec vi')
      (G := GCellsK s.regs.r14.toBitVec x.ids x.g (lmask x.ids.exm ty ||| lmask x.ids.exm vl ||| lmask x.ids.exm bd)) (B := emp) (F := R) (a := ra.toBitVec) (v := s.regs.rdi.toBitVec) (r := s.regs.rsp.toBitVec) (by unfold GCellsK IdCells MaskCells ConLecheX86.Prove.F1.Apply.xmB ConLecheX86.Prove.F1.Apply.lmB; xent)) hm) ?_
    rw [hreg]
    refine gb_tail (V := V) (mk := LineRec.expr) (entry := exprEntryF2) (regs := regs) (B := fun _ _ => emp) (bacc := fun _ _ => True) (inv := fun _ => True) (t := t) (end_expr hgap hk4) hdg (fun st h => Or.inl h)
      ?_ ?_ ?_ ?_ (hreg ▸ hal) (hreg ▸ hstk) ?_ hG hia (hreg ▸ hna) (hreg ▸ hsa) (hdi ▸ hi) (hdi ▸ w0) hX hok' hvok' (hreg ▸ hva') hgr ?_
      (fun _ => covers_let hG.st.wf d1 d2 d3 hmk1 (hG.masks.ex.lmask w1') (hG.masks.ex.lmask w2') (hG.masks.ex.lmask w3')) trivial ?_
    · rfl
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rfl
    · exact hkept
    · show t.regs.rdi.toBitVec.toNat = x.i
      rw [← hreg]; exact hdi
    · show (st'.decodeE s'.regs.rax.toBitVec.toNat).isSome = true
      rw [hdec]; rfl
    · exact fun hn hf => by rw [hx]; exact expr_step hn hf hnode

end ConLecheX86.F2.Prove.F1.Gap.PaLet
