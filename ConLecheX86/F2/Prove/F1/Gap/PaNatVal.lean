import ConLecheX86.F2.Prove.F1.Gap.LitBase
import ConLecheX86.F2.Prove.F1.PaNatVal
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.Apply (IdImg IdCells IdAcc any_absorb)
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1.PaNatVal (dv DigitsOK regs buf bufAcc Bs)
open ConLecheX86.F2.Prove.F1.PaNatVal (natEntry fromDecVC litResOK_mkNatLitC2)

namespace ConLecheX86.F2.Prove.F1.Gap.PaNatVal
open ConLecheX86.F2.Prove.F1.Gap ConLecheX86.F2.Prove.F1.Gap.Lit ConLecheX86.F2.Prove.F1.IdTail

def b0 : Program := ⸨prog|
pa_natval:
  movq 1072(%r14), %rax
  cmpq %rax, %rdi
  jae cl_decline
  movq 1040(%r14), %r10
  cmpl $0, (%r10,%rdi,4)
  jne cl_reject
  pushq %rdi
  testq %rdx, %rdx
  je cl_reject
  cmpq $19, %rdx
  ja pa_natval__big
  xorl %eax, %eax
  xorl %ecx, %ecx⸩

def b_loop : Program := ⸨prog|
pa_natval__loop:
  cmpq %rdx, %rcx
  jae pa_natval__small
  movzbl (%rsi,%rcx), %r8d
  subl $48, %r8d
  cmpl $9, %r8d
  ja cl_reject
  imulq $10, %rax, %rax
  addq %r8, %rax
  addq $1, %rcx
  jmp pa_natval__loop⸩

def b_small : Program := ⸨prog|
pa_natval__small:
  movq %rax, %rdi
  callq st_mk_natlit
  jmp pa_natval__bind⸩

def b_big : Program := ⸨prog|
pa_natval__big:
  xorl %ecx, %ecx⸩

def b_chk : Program := ⸨prog|
pa_natval__chk:
  cmpq %rdx, %rcx
  jae pa_natval__dec
  movzbl (%rsi,%rcx), %r8d
  subl $48, %r8d
  cmpl $9, %r8d
  ja cl_reject
  addq $1, %rcx
  jmp pa_natval__chk⸩

def b_dec : Program := ⸨prog|
pa_natval__dec:
  movq %rsi, %rdi
  movq %rdx, %rsi
  callq nat_from_dec⸩

def b_bind : Program := ⸨prog|
pa_natval__bind:
  popq %rcx
  movq 1040(%r14), %rdx
  cmpq 4048(%r14), %rcx
  jae pa_natval__xmask1
  movl $0, -536868800(%rdx,%rcx,4)⸩

/-- The handle and the counter. -/
abbrev b_end : Program := halfExpr "pa_natval__xmask1"

def code : Program := b0 ++ b_loop ++ b_small ++ b_big ++ b_chk ++ b_dec ++ b_bind ++ b_end

/-- The model's step on the renumbered line. -/
theorem nat_step {p : PState} {m : RenMap} {i : Nat} {ds : List UInt8} {h : Handle} {st' : Store} (hD : DigitsOK ds) (hn : nextId p.exprs m.exprs.next = .ok ()) (hf : m.exprs.free i = true)
    (hmk : p.st.mkNatLitC2 (dv ds) = some (h, st')) :
    ∃ j r', renLine m (natRec i ds) = some (natRec j r', { m with exprs := m.exprs.bind i }) ∧ natEntry p j r' = .ok { p with st := st', exprs := p.exprs.push h } := by
  refine ⟨m.exprs.next, ds, ?_, ?_⟩
  · unfold natRec renLine; dsimp only; rw [ite_eq_left hf]; rfl
  · unfold natEntry exprEntryF2
    rw [ite_eq_left hD, hn]
    simp only [exprNodeMkF2, liftO, bind, Except.bind, hmk]
    rfl

variable [XHost]

/-- **The contract of `pa_natval`** with the word `lr` at `S_LIT_RES`: the digit text at `rsi`, its length in `rdx`. -/
noncomputable abbrev natGB (V : Tables2) (lr : BitVec 64) : Contract (GArgs V (List UInt8)) := applyGB V natRec natEntry regs (buf lr) bufAcc (fun p => LitResOK p.st lr)

/-- What the entry checked and the call's facts, kept through the loops. -/
structure Fix (V : Tables2) (lr : BitVec 64) (dg : Nat) (x : GArgs V (List UInt8)) (t : MachineData) : Prop where
  ok : GapOK x.p x.m x.img x.ids x.g
  vok : V.ok x.p.st x.img x.vi
  inv : LitResOK x.p.st lr
  sa : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img
  va : V.acc t.regs.r14.toBitVec x.vi
  ia : IdAcc x.ids
  na : ConLecheX86.Prove.F1.Apply.NamAcc t.regs.r14.toBitVec
  ba : RdOK t.regs.rsi.toBitVec x.r.length
  dx : t.regs.rdx.toBitVec.toNat = x.r.length
  di : t.regs.rdi.toBitVec.toNat = x.i
  icap : x.i < x.ids.cap
  zero : x.ids.ex.cells.getD x.i 0#32 = 0#32
  ne : x.r ≠ []
  stk : StackAt (dg + 16) t.regs.rsp.toBitVec
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  dg : dg + 16 < 2 ^ 64

/-- The registers at a loop's head: `i` bytes read, all digits. -/
structure Lr (x : List UInt8) (t : MachineData) (i : Nat) (s : MachineData) : Prop where
  sp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64
  df : s.df = false
  kept : Kept t s
  sv : Kraken.X64.SysV.SavedRegs t s
  si : s.regs.rsi.toBitVec = t.regs.rsi.toBitVec
  dx : s.regs.rdx.toBitVec = t.regs.rdx.toBitVec
  cx : s.regs.rcx.toBitVec = BitVec.ofNat 64 i
  le : i ≤ x.length
  dig : ∀ d ∈ x.take i, 48 ≤ d.toNat ∧ d.toNat ≤ 57

/-- The memory from the loops on: the id is on the stack, the store is `img`. -/
def LMem (V : Tables2) (lr : BitVec 64) (dg : Nat) (x : GArgs V (List UInt8)) (img : StoreImg2) (vi : V.Img) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    (memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 dg) dg) ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img ∗ (V.cells t.regs.r14.toBitVec vi ∗ (GCells t.regs.r14.toBitVec x.ids x.g ∗
      ((t.regs.rsi.toBitVec ↦ᵣ Bs x.r) ∗ LitCell t.regs.r14.toBitVec lr)))) ∗ R

inductive Cut (V : Tables2)
  | entry
  | loop (i : Nat)
  | chk (i : Nat)
  /-- the literal is made -/
  | bind (st' : Store) (img' : StoreImg2) (vi' : V.Img)

noncomputable def cuts (V : Tables2) (lr : BitVec 64) (dg : Nat) (x : GArgs V (List UInt8)) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab | .entry => "pa_natval" | .loop _ => "pa_natval__loop" | .chk _ => "pa_natval__chk" | .bind .. => "pa_natval__bind"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (natGB V lr).args x s.noMem ∧ (natGB V lr).acc x s.noMem ∧
        StackAt (dg + 16) s.regs.rsp.toBitVec
    | .loop i => fun s => Lr x.r t i s ∧ x.r.length ≤ 19 ∧ s.regs.rax.toBitVec.toNat = dv (x.r.take i) ∧ Fix V lr dg x t
    | .chk i => fun s => Lr x.r t i s ∧ Fix V lr dg x t
    | .bind st' img' vi' => fun s => (s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64 ∧ s.df = false ∧ Kept t s ∧ Kraken.X64.SysV.SavedRegs t s) ∧ Fix V lr dg x t ∧ DigitsOK x.r ∧
        x.p.st.mkNatLitC2 (dv x.r) = some (s.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img'
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗ ((natGB V lr).pre x s.noMem ∗ R))
    | .loop _ => fun _ => Satisfies (LMem V lr dg x x.img x.vi R ra t)
    | .chk _ => fun _ => Satisfies (LMem V lr dg x x.img x.vi R ra t)
    | .bind _ img' vi' => fun _ => Satisfies (LMem V lr dg x img' vi' R ra t)
  meas
    | .entry => fun _ => 2 ^ 64 + 2
    | .loop i => fun _ => x.r.length - i + 1
    | .chk i => fun _ => x.r.length - i + 1
    | .bind .. => fun _ => 0

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (V : Tables2) (lr : BitVec 64) (dg : Nat) (hdg : dg + 16 < 2 ^ 64) (x : GArgs V (List UInt8)) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V lr dg x R ra t).Region ((natGB V lr).Outcome (dg + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hreg, hdf, hkept, hal, ⟨hG, hvok, hdi, hrg, hinv⟩, ⟨hsa, hva, hia, hna, hba⟩, hstk⟩ := hpre
  have hrR : RdOK s.regs.rsp.toBitVec 8 := StackOK.ret (t := s) hstk (by lia)
  have hS := hsa.state
  obtain ⟨hNm, hLv, hEx, -⟩ := id hia
  replace hrg : s.regs.rdx.toBitVec.toNat = x.r.length := hrg
  replace hba : RdOK s.regs.rsi.toBitVec x.r.length := hba
  have hbuf : buf lr x.r s.noMem = ((s.regs.rsi.toBitVec ↦ᵣ Bs x.r) ∗ LitCell s.regs.r14.toBitVec lr) := rfl
  have hlen := hG.ex.len
  have hcap := hG.cap
  have h14 : s.regs.r14 = t.regs.r14 := by rw [hreg]
  have h15 : s.regs.r15 = t.regs.r15 := by rw [hreg]
  have hpw := push_wr hdg hstk
  have hpw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hpw.within (by rw [BitVec.sub_self]; decide)
  rw [gb_pre, hbuf, ConLecheX86.Prove.F1.PaBVar.grant_pad_call _ _ hdg]
  unfold GCells IdCells
  xstep 4
  · xend
    exact gb_end (by first | exact GiveUp.decline | exact GiveUp.reject) h14 h15 hdf hkept (by first | exact ConLecheX86.Prove.F1.Apply.drop3 hm | exact drop4 hm)
  rename_i c0
  have hi := idx_lt hcap c0
  have i0 := idx_word (r := s.regs.rdi.toBitVec) (by lia)
  have l0 : (s.regs.rdi.toBitVec * 4#64).toNat / 4 < x.ids.ex.cells.length := by lia
  xstep 3
  · xend
    exact gb_end (by first | exact GiveUp.decline | exact GiveUp.reject) h14 h15 hdf hkept (by first | exact ConLecheX86.Prove.F1.Apply.drop3 hm | exact drop4 hm)
  rename_i w0
  rw [i0] at w0
  xstep 3
  · xend
    exact gb_end (by first | exact GiveUp.decline | exact GiveUp.reject) h14 h15 hdf hkept (by first | exact ConLecheX86.Prove.F1.Apply.drop3 hm | exact drop4 hm)
  rename_i z0
  have hne : x.r ≠ [] := by
    intro h0
    rw [h0, List.length_nil] at hrg
    have : s.regs.rdx.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hrg]; rfl)
    simp [this] at z0
  have hF : Fix V lr dg x t := ⟨hG, hvok, hinv, hreg ▸ hsa, hreg ▸ hva, hia, hreg ▸ hna, hreg ▸ hba, hreg ▸ hrg, hreg ▸ hdi, hdi ▸ hi, hdi ▸ w0, hne, hreg ▸ hstk, hreg ▸ hal, hdg⟩
  xrun hk
  · have hle : x.r.length ≤ 19 := by
      have h19 := ‹(19#64).ult s.regs.rdx.toBitVec = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, hrg, BitVec.toNat_ofNat] at h19; lia
    xcut (.loop 0)
    · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hreg], hdf, hkept, ⟨by rw [← hreg], by rw [← hreg], by rw [← hreg], by rw [← hreg], by rw [← hreg], by rw [← hreg]⟩, by rw [← hreg],
        by rw [← hreg], rfl, Nat.zero_le _, by simp⟩, hle, rfl, hF⟩
    · show m ⊨ LMem V lr dg x x.img x.vi R ra t
      unfold LMem GCells IdCells
      rw [← hreg]; xsep hm
    · show x.r.length - 0 + 1 < 2 ^ 64 + 2
      lia
  · xcut (.chk 0)
    · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hreg], hdf, hkept, ⟨by rw [← hreg], by rw [← hreg], by rw [← hreg], by rw [← hreg], by rw [← hreg], by rw [← hreg]⟩, by rw [← hreg],
        by rw [← hreg], rfl, Nat.zero_le _, by simp⟩, hF⟩
    · show m ⊨ LMem V lr dg x x.img x.vi R ra t
      unfold LMem GCells IdCells
      rw [← hreg]; xsep hm
    · show x.r.length - 0 + 1 < 2 ^ 64 + 2
      have := s.regs.rdx.toBitVec.isLt; lia

set_option maxHeartbeats 4000000 in
/-- A digit is read into the value; behind the last one `st_mk_natlit` makes the literal. -/
theorem r_loop {k : Nat} (hk : XInfixAt code k) (V : Tables2) (lr : BitVec 64) (dg : Nat) (hmk : (ConLecheX86.F2.Prove.Store.mkNatLitVC V lr).Meets dg (Kraken.Labels.label! "st_mk_natlit"))
    (x : GArgs V (List UInt8)) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) : (cuts V lr dg x R ra t).Region ((natGB V lr).Outcome (dg + 16) x R ra t) (.loop i) := by
  xenter hk
  obtain ⟨hL, hle, hax, hF⟩ := hpre
  have hdf := hL.df
  have hkept := hL.kept
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hL.sv
  have hlen64 : x.r.length < 2 ^ 64 := by rw [← hF.dx]; exact BitVec.isLt _
  have hdg := hF.dg
  have hstk := hF.stk
  have hal := hF.al
  have hle0 := hL.le
  have hdxn := hF.dx
  have hs1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec := hL.sp.symm
  unfold LMem
  xrun hk
  ·
    have hlt' : i < x.r.length := by
      have hult := ‹s.regs.rcx.toBitVec.ult s.regs.rdx.toBitVec = true›
      rw [hL.cx, hL.dx] at hult
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq, hdxn] at hult
      rw [Nat.mod_eq_of_lt (by lia)] at hult
      lia
    have haddr : s.regs.rsi.toBitVec + s.regs.rcx.toBitVec = t.regs.rsi.toBitVec + BitVec.ofNat 64 i := by rw [hL.si, hL.cx]
    have hacc0 : RdOK (s.regs.rsi.toBitVec + s.regs.rcx.toBitVec) 1 := by
      rw [haddr]
      exact hF.ba.within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]; lia)
    refine ConLecheX86.Prove.F1.PaNatVal.wpS_rd (ConLecheX86.Prove.F1.rd_at i .W8 (by xent) (by simp; lia) haddr) (fun r0 => ?_)
    xrun hk
    ·
      xend
      exact gb_end (by first | exact GiveUp.decline | exact GiveUp.reject) h14 h15 hdf hkept (by first | exact ConLecheX86.Prove.F1.Apply.drop3 hm | exact drop4 hm)
    · have hnd := ‹(9#32).ult (BitVec.setWidth 32 (wordOfBytes .W8 (((Bs x.r).drop i).take 1)) - 48#32) = false›
      have hb := ConLecheX86.Prove.F1.PaNatVal.byte_at hlt'
      have hdig := ConLecheX86.Prove.F1.PaNatVal.digit_of_ult (by rw [hb]; exact x.r[i].toNat_lt) hnd
      rw [hb] at hdig
      have hlt18 : dv (x.r.take i) < 10 ^ 18 := by
        have := ConLecheX86.Prove.F1.PaNatVal.dv_lt (x.r.take i) hL.dig
        rw [List.length_take, Nat.min_eq_left (by lia)] at this
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by lia) (by lia))
      xcut (.loop (i + 1))
      · refine ⟨⟨hL.sp, hdf, hkept, hL.sv, hL.si, hL.dx, ?_, by lia, ConLecheX86.Prove.F1.PaNatVal.take_succ_digits hlt' hL.dig hdig⟩, hle, ?_, hF⟩
        · show s.regs.rcx.toBitVec + 1#64 = BitVec.ofNat 64 (i + 1)
          rw [hL.cx, BitVec.ofNat_add]
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 (wordOfBytes .W8 (((Bs x.r).drop i).take 1)) - 48#32) + s.regs.rax.toBitVec * 10#64).toNat = dv (x.r.take (i + 1))
          rw [ConLecheX86.Prove.F1.PaNatVal.acc_step (by rw [hb]; exact hdig.1) (by rw [hb]; exact hdig.2) (by rw [hax]; exact hlt18), hax, hb, ConLecheX86.Prove.F1.PaNatVal.dv_take_succ hlt']
      · show m ⊨ LMem V lr dg x x.img x.vi R ra t
        unfold LMem; exact hm
      · show x.r.length - (i + 1) + 1 < x.r.length - i + 1
        lia
  ·
    have hic : i = x.r.length := by
      have hge := ‹s.regs.rcx.toBitVec.ult s.regs.rdx.toBitVec = false›
      rw [hL.cx, hL.dx] at hge
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, hdxn] at hge
      rw [Nat.mod_eq_of_lt (by lia)] at hge
      have := hL.le
      lia
    subst hic
    have hdg0 := hL.dig
    rw [List.take_length] at hdg0
    have hD : DigitsOK x.r := ⟨hF.ne, hdg0⟩
    rw [List.take_length] at hax
    have hsa' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img := by rw [h14, h15]; exact hF.sa
    have hva' : V.acc s.regs.r14.toBitVec x.vi := by rw [h14]; exact hF.va
    xcallHe hmk with (⟨x.p.st, x.img, x.vi⟩ : MkArgs2 V) (frame := Fs)
    case hd => lia
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hL.sp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hstk =>
      show StackAt dg (s.regs.rsp.toBitVec - 8)
      rw [hL.sp, show t.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact ConLecheX86.Prove.F1.Apply.StackAt.call16 hstk (by lia)
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkNatLitVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hL.sp, h14, h15, show t.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xent
    case hacc => exact ⟨hsa', hva', trivial⟩
    case hargs => exact ⟨hF.ok.st, hF.vok, hF.inv⟩
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (gb_end (by rw [hends.1]; exact GiveUp.exhausted) (hends.2.2.1.trans h14) (hends.2.2.2.1.trans h15) hends.2.2.2.2.1
        (ConLecheX86.Prove.F1.Apply.Kept.trans' hkept hends.2.2.2.2.2) (by first | exact any_absorb (any_absorb (any_absorb hm')) | exact any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    case hret =>
      intro s' _
      refine ConLecheX86.Prove.F1.PaBVar.wpS_open3 (fun st' img' vi' hφ => ?_)
      obtain ⟨hmk2, hok', hvok', hva2, hgr, -⟩ := hφ
      simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hmk2
      rw [hax] at hmk2
      xrun hk
      xcut (.bind st' img' vi')
      · exact ⟨⟨hL.sp, rfl, hkept, ⟨hbx, hbp, h12, h13, h14, h15⟩⟩, hF, hD, hmk2, hok', hvok', h14 ▸ hva2, hgr⟩
      · show m ⊨ LMem V lr dg x img' vi' R ra t
        unfold LMem
        simp only [h14, h15, hL.sp] at hm
        rw [show t.regs.rsp.toBitVec - 8#64 - 8#64 = t.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hm
        xsep hm
      · show 0 < x.r.length - x.r.length + 1
        lia

set_option maxHeartbeats 4000000 in
/-- A digit is checked; behind the last one `nat_from_dec` makes the literal. -/
theorem r_chk {k : Nat} (hk : XInfixAt code k) (V : Tables2) (lr : BitVec 64) (dg : Nat) (hfd : ∀ ds, (fromDecVC V lr ds).Meets dg (Kraken.Labels.label! "nat_from_dec"))
    (x : GArgs V (List UInt8)) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) : (cuts V lr dg x R ra t).Region ((natGB V lr).Outcome (dg + 16) x R ra t) (.chk i) := by
  xenter hk
  obtain ⟨hL, hF⟩ := hpre
  have hdf := hL.df
  have hkept := hL.kept
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hL.sv
  have hlen64 : x.r.length < 2 ^ 64 := by rw [← hF.dx]; exact BitVec.isLt _
  have hdg := hF.dg
  have hstk := hF.stk
  have hal := hF.al
  have hle0 := hL.le
  have hdxn := hF.dx
  have hs1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec := hL.sp.symm
  unfold LMem
  xrun hk
  ·
    have hlt' : i < x.r.length := by
      have hult := ‹s.regs.rcx.toBitVec.ult s.regs.rdx.toBitVec = true›
      rw [hL.cx, hL.dx] at hult
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq, hdxn] at hult
      rw [Nat.mod_eq_of_lt (by lia)] at hult
      lia
    have haddr : s.regs.rsi.toBitVec + s.regs.rcx.toBitVec = t.regs.rsi.toBitVec + BitVec.ofNat 64 i := by rw [hL.si, hL.cx]
    have hacc0 : RdOK (s.regs.rsi.toBitVec + s.regs.rcx.toBitVec) 1 := by
      rw [haddr]
      exact hF.ba.within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]; lia)
    refine ConLecheX86.Prove.F1.PaNatVal.wpS_rd (ConLecheX86.Prove.F1.rd_at i .W8 (by xent) (by simp; lia) haddr) (fun r0 => ?_)
    xrun hk
    ·
      xend
      exact gb_end (by first | exact GiveUp.decline | exact GiveUp.reject) h14 h15 hdf hkept (by first | exact ConLecheX86.Prove.F1.Apply.drop3 hm | exact drop4 hm)
    · have hnd := ‹(9#32).ult (BitVec.setWidth 32 (wordOfBytes .W8 (((Bs x.r).drop i).take 1)) - 48#32) = false›
      have hb := ConLecheX86.Prove.F1.PaNatVal.byte_at hlt'
      have hdig := ConLecheX86.Prove.F1.PaNatVal.digit_of_ult (by rw [hb]; exact x.r[i].toNat_lt) hnd
      rw [hb] at hdig
      xcut (.chk (i + 1))
      · refine ⟨⟨hL.sp, hdf, hkept, hL.sv, hL.si, hL.dx, ?_, by lia, ConLecheX86.Prove.F1.PaNatVal.take_succ_digits hlt' hL.dig hdig⟩, hF⟩
        show s.regs.rcx.toBitVec + 1#64 = BitVec.ofNat 64 (i + 1)
        rw [hL.cx, BitVec.ofNat_add]
      · show m ⊨ LMem V lr dg x x.img x.vi R ra t
        unfold LMem; exact hm
      · show x.r.length - (i + 1) + 1 < x.r.length - i + 1
        lia
  ·
    have hic : i = x.r.length := by
      have hge := ‹s.regs.rcx.toBitVec.ult s.regs.rdx.toBitVec = false›
      rw [hL.cx, hL.dx] at hge
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, hdxn] at hge
      rw [Nat.mod_eq_of_lt (by lia)] at hge
      have := hL.le
      lia
    subst hic
    have hdg0 := hL.dig
    rw [List.take_length] at hdg0
    have hD : DigitsOK x.r := ⟨hF.ne, hdg0⟩
    have hsa' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img := by rw [h14, h15]; exact hF.sa
    have hva' : V.acc s.regs.r14.toBitVec x.vi := by rw [h14]; exact hF.va
    xcallHe (hfd x.r) with (⟨x.p.st, x.img, x.vi⟩ : MkArgs2 V) (frame := Fs)
    case hd => lia
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hL.sp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hstk =>
      show StackAt dg (s.regs.rsp.toBitVec - 8)
      rw [hL.sp, show t.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact ConLecheX86.Prove.F1.Apply.StackAt.call16 hstk (by lia)
    case hmem =>
      simp only [fromDecVC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hL.sp, h14, h15, show t.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hL.si]
      xent
    case hacc =>
      refine ⟨hsa', hva', ?_⟩
      show RdOK s.regs.rsi.toBitVec x.r.length
      rw [hL.si]; exact hF.ba
    case hargs =>
      refine ⟨hF.ok.st, hF.vok, hF.inv, hD, ?_⟩
      show s.regs.rdx.toBitVec.toNat = x.r.length
      rw [hL.dx]; exact hF.dx
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (gb_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15) hends.2.2.2.1 (ConLecheX86.Prove.F1.Apply.Kept.trans' hkept hends.2.2.2.2)
        (by first | exact any_absorb (any_absorb (any_absorb hm')) | exact any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    case hret =>
      intro s' _
      refine ConLecheX86.Prove.F1.PaBVar.wpS_open3 (fun st' img' vi' hφ => ?_)
      obtain ⟨hmk2, hok', hvok', hva2, hgr, -⟩ := hφ
      simp only [afterCall] at hmk2
      xrun hk
      xcut (.bind st' img' vi')
      · exact ⟨⟨hL.sp, rfl, hkept, ⟨hbx, hbp, h12, h13, h14, h15⟩⟩, hF, hD, hmk2, hok', hvok', h14 ▸ hva2, hgr⟩
      · show m ⊨ LMem V lr dg x img' vi' R ra t
        unfold LMem
        have e1 : t.regs.rsp.toBitVec - 8#64 - 8#64 = t.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have e2 : t.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15, hL.sp, hL.si, e1, e2] at hm
        xsep hm
      · show 0 < x.r.length - x.r.length + 1
        lia

set_option maxHeartbeats 4000000 in
/-- The id comes back from the stack; the common end. -/
theorem r_bind {k : Nat} (hk : XInfixAt code k) (V : Tables2) (lr : BitVec 64) (dg : Nat) (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) (x : GArgs V (List UInt8)) (R : SepProp) (ra : Int64)
    (t : MachineData) (st' : Store) (img' : StoreImg2) (vi' : V.Img) : (cuts V lr dg x R ra t).Region ((natGB V lr).Outcome (dg + 16) x R ra t) (.bind st' img' vi') := by
  have hk1 : XInfixAt b_end (k + (b0 ++ b_loop ++ b_small ++ b_big ++ b_chk ++ b_dec ++ b_bind).length) := infix_right_at (A := b0 ++ b_loop ++ b_small ++ b_big ++ b_chk ++ b_dec ++ b_bind) hk rfl
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, hsv⟩, hF, hD, hmk2, hok', hvok', hva2, hgr⟩ := hpre
  have hdg := hF.dg
  have hpw := push_wr hdg hF.stk
  have hpr8 : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact RdOK.of_wr (hpw.within (by rw [BitVec.sub_self]; decide))
  obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkNatLitC2_spec hF.ok.st.wf hmk2
  have hinv2 : LitResOK st' lr := litResOK_mkNatLitC2 hF.inv hmk2
  unfold LMem
  rw [← hsp]
  xstep 2
  have hrs : s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h14 : s.regs.r14 = t.regs.r14 := hsv.2.2.2.2.1
  refine wpS_conseq (M' := Satisfies (((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ GCells s.regs.r14.toBitVec x.ids x.g ∗
    (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗ StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗ buf lr x.r t.noMem ∗ R)))
    (fun m hm => ?_) ?_
  · rw [hrs, h14]
    refine Satisfies.mono (gb_mem hdg (v := t.regs.rdi.toBitVec) ?_) hm
    rw [← hsp]
    show _ ⊢ _ ∗ (_ ∗ (_ ∗ (_ ∗ (_ ∗ (_ ∗ (_ ∗ (((t.regs.rsi.toBitVec ↦ᵣ Bs x.r) ∗ LitCell t.regs.r14.toBitVec lr) ∗ R)))))))
    xent
  refine gb_tailA (V := V) (mk := natRec) (entry := natEntry) (regs := regs) (B := buf lr) (bacc := bufAcc) (inv := fun p => LitResOK p.st lr) (t := t) (end_leaf hgap hk1) hdg (fun st h => Or.inl h)
    ?_ ?_ ?_ ?_ hF.al hF.stk ?_ hF.ok hF.ia hF.na hF.sa hF.icap hF.zero hX hok' hvok' hva2 hgr ?_ (fun k => ConLecheX86.F2.Prove.F1.Masks.covers_lit hdec _ k) hinv2 ?_
  · exact hrs
  · exact hsv
  · exact hdf
  · exact hkept
  · exact hF.di
  · show (st'.decodeE s.regs.rax.toBitVec.toNat).isSome = true
    rw [hdec]; rfl
  · exact fun hn hf => nat_step hD hn hf hmk2

end ConLecheX86.F2.Prove.F1.Gap.PaNatVal
