import ConLecheX86.Prove.F1.PaDeclC
import ConLecheX86.Prove.F1.GivenStep
import ConLecheX86.F2.Prove.F1.MaskMode
import X86WP.Rules.AddrArith

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.Prove.Exit ConLeche.Frontend
open ConLecheX86.Prove.F1 (end_mem bytesU Bnd Look below_of bnd_of cell_word)
open ConLecheX86.Model.Renum
open ConLecheX86.F2.Prove.F1.Masks (MasksOK OwnW OwnAtW Own Covers NamesOf OwnNames pageBits lmask under_look page_names)

namespace ConLecheX86.Prove.F1.PaDecl

open ConLecheX86.Prove.F1.Apply

/-- `pa_decl:` (25 instructions). -/
def b_entry : Program := ⸨prog|
pa_decl:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %rbx
  movq 16(%rbx), %rax
  cmpq 1072(%r14), %rax
  jae cl_reject
  movq 1024(%r14), %rcx
  movl (%rcx,%rax,4), %r12d
  testl %r12d, %r12d
  je cl_reject
  movq 24(%rbx), %rdi
  movq 32(%rbx), %rsi
  callq pa_lps
  movq %rax, %r13
  movq 40(%rbx), %rax
  cmpq 1072(%r14), %rax
  jae cl_reject
  movq 1040(%r14), %rcx
  movl $-2147483648, %edx
  cmpq 4048(%r14), %rax
  jae pa_decl__xmask1
  movl -536868800(%rcx,%rax,4), %edx⸩

/-- `pa_decl__xmask1:` (16 instructions). -/
def b_x1 : Program := ⸨prog|
pa_decl__xmask1:
  movl %edx, 4032(%r14)
  movl (%rcx,%rax,4), %ebp
  testl %ebp, %ebp
  je cl_reject
  movq 0(%rbx), %rax
  cmpq $19, %rax
  je pa_decl__thm
  cmpq $18, %rax
  je pa_decl__def
  cmpq $17, %rax
  je pa_decl__ax
  cmpq $20, %rax
  je pa_decl__opq
  cmpq $21, %rax
  je pa_decl__quot
  jmp cl_exhausted⸩

/-- `pa_decl__thm:` (8 instructions). -/
def b_thm : Program := ⸨prog|
pa_decl__thm:
  movq 48(%rbx), %rax
  cmpq 1072(%r14), %rax
  jae cl_reject
  movq 1040(%r14), %rcx
  movl $-2147483648, %edx
  cmpq 4048(%r14), %rax
  jae pa_decl__xmask2
  movl -536868800(%rcx,%rax,4), %edx⸩

/-- `pa_decl__xmask2:` (9 instructions). -/
def b_x2 : Program := ⸨prog|
pa_decl__xmask2:
  orl %edx, 4032(%r14)
  movl (%rcx,%rax,4), %edx
  testl %edx, %edx
  je cl_reject
  shlq $32, %rdx
  orq %rbp, %rdx
  movl $3, %edi
  xorl %ecx, %ecx
  jmp pa_decl__names⸩

/-- `pa_decl__def:` (13 instructions). -/
def b_def : Program := ⸨prog|
pa_decl__def:
  cmpq $4, 80(%rbx)
  jne cl_decline
  movq 72(%rbx), %rax
  cmpl $1701208435, (%rax)
  jne cl_decline
  movq 48(%rbx), %rax
  cmpq 1072(%r14), %rax
  jae cl_reject
  movq 1040(%r14), %rcx
  movl $-2147483648, %edx
  cmpq 4048(%r14), %rax
  jae pa_decl__xmask3
  movl -536868800(%rcx,%rax,4), %edx⸩

/-- `pa_decl__xmask3:` (11 instructions). -/
def b_x3 : Program := ⸨prog|
pa_decl__xmask3:
  orl %edx, 4032(%r14)
  movl (%rcx,%rax,4), %edx
  testl %edx, %edx
  je cl_reject
  shlq $32, %rdx
  orq %rbp, %rdx
  movq 56(%rbx), %rax
  xorl %ecx, %ecx
  cmpq $2, %rax
  jne pa_decl__defw0
  movq 64(%rbx), %rcx⸩

/-- `pa_decl__defw0:` (4 instructions). -/
def b_defw0 : Program := ⸨prog|
pa_decl__defw0:
  shlq $8, %rax
  orq $2, %rax
  movq %rax, %rdi
  jmp pa_decl__names⸩

/-- `pa_decl__ax:` (6 instructions). -/
def b_ax : Program := ⸨prog|
pa_decl__ax:
  cmpq $0, 48(%rbx)
  jne cl_decline
  movl $1, %edi
  movq %rbp, %rdx
  xorl %ecx, %ecx
  jmp pa_decl__push⸩

/-- `pa_decl__opq:` (10 instructions). -/
def b_opq : Program := ⸨prog|
pa_decl__opq:
  cmpq $0, 56(%rbx)
  jne cl_decline
  movq 48(%rbx), %rax
  cmpq 1072(%r14), %rax
  jae cl_reject
  movq 1040(%r14), %rcx
  movl $-2147483648, %edx
  cmpq 4048(%r14), %rax
  jae pa_decl__xmask4
  movl -536868800(%rcx,%rax,4), %edx⸩

/-- `pa_decl__xmask4:` (9 instructions). -/
def b_x4 : Program := ⸨prog|
pa_decl__xmask4:
  orl %edx, 4032(%r14)
  movl (%rcx,%rax,4), %edx
  testl %edx, %edx
  je cl_reject
  shlq $32, %rdx
  orq %rbp, %rdx
  movl $4, %edi
  xorl %ecx, %ecx
  jmp pa_decl__names⸩

/-- `pa_decl__quot:` (13 instructions). -/
def b_quot : Program := ⸨prog|
pa_decl__quot:
  movq 48(%rbx), %rcx
  movq 56(%rbx), %rax
  cmpq $4, %rax
  je pa_decl__q4
  cmpq $3, %rax
  jne cl_reject
  movzwl (%rcx), %eax
  cmpl $28265, %eax
  jne cl_reject
  cmpb $100, 2(%rcx)
  jne cl_reject
  movl $3, %eax
  jmp pa_decl__q⸩

/-- `pa_decl__q4:` (10 instructions). -/
def b_q4 : Program := ⸨prog|
pa_decl__q4:
  movl (%rcx), %ecx
  xorl %eax, %eax
  cmpl $1701869940, %ecx
  je pa_decl__q
  movl $1, %eax
  cmpl $1919906915, %ecx
  je pa_decl__q
  movl $2, %eax
  cmpl $1952868716, %ecx
  jne cl_reject⸩

/-- `pa_decl__q:` (6 instructions). -/
def b_q : Program := ⸨prog|
pa_decl__q:
  shlq $8, %rax
  orq $5, %rax
  movq %rax, %rdi
  movq %rbp, %rdx
  xorl %ecx, %ecx
  jmp pa_decl__push⸩

/-- `pa_decl__names:` (12 instructions). -/
def b_names : Program := ⸨prog|
pa_decl__names:
  movl 4040(%r14), %eax
  andl $2147483647, %eax
  movl %eax, %r8d
  andl $8355840, %r8d
  leal -1(%r8), %r9d
  testl %r9d, %r8d
  jne pa_decl__push
  notl %eax
  testl %eax, 4032(%r14)
  jne pa_decl__push
  movabsq $4611686018427387904, %rax
  orq %rax, %rdi⸩

/-- `pa_decl__push:` (10 instructions). -/
def b_push : Program := ⸨prog|
pa_decl__push:
  movq %r13, %rsi
  shlq $32, %rsi
  orq %r12, %rsi
  callq pa_push
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b_entry ++ b_x1 ++ b_thm ++ b_x2 ++ b_def ++ b_x3 ++ b_defw0 ++ b_ax ++ b_opq ++ b_x4 ++ b_quot ++ b_q4 ++ b_q ++ b_names ++ b_push

variable [XHost]

omit [XHost] in
/-- An end's memory: everything but the caller's frame `R` (the last part) dropped into `anyHeap`. -/
theorem end_left {m : DataMem} {A R : SepProp} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

omit [XHost] in
theorem sat_pure {A B F C : SepProp} {φ : Prop} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F)) : φ ∧ m ⊨ A ∗ B ∗ (C ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

/-- A callee's post with a pure fact first, under a WP judgement: the stepping goes on with the fact. -/
theorem wpS_pure {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F C : SepProp} {φ : Prop}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (C ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F))) :=
  fun m hm => let ⟨hφ, hm'⟩ := sat_pure hm; h hφ m hm'

/-- The same with the ghost value of the post. -/
theorem wpS_pure1 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → wpS p Q E s (Satisfies (A ∗ B ∗ (C a ∗ F)))) : wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F))) := by
  intro m hm
  obtain ⟨h1, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  obtain ⟨hφ, hm'⟩ := sat_pure (m := m) ⟨h1, hh, hk⟩
  exact h a hφ m hm'

omit [XHost] in
/-- The words of the line in three pieces. -/
theorem scr_split (S : BitVec 64) : MaskScr S = (memRegion (S + 4032#64) 4 ∗ memRegion (S + 4040#64) 4 ∗ memRegion (S + 4044#64) 4) := by
  unfold MaskScr
  rw [show (8 : Nat) = 4 + 4 from rfl, memRegion_split (S + 4040#64) 4 4 (by lia), show S + 4040#64 + BitVec.ofNat 64 4 = S + 4044#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

omit [XHost] in
theorem pts32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

omit [XHost] in
/-- The two words of the line forgotten. -/
theorem words_out {P F : SepProp} {S : BitVec 64} {a o : BitVec 32} (h : P ⊢ ((S + 4032#64) ↦₃₂ a) ∗ ((S + 4040#64) ↦₃₂ o) ∗ F) :
    P ⊢ memRegion (S + 4032#64) 4 ∗ memRegion (S + 4040#64) 4 ∗ F :=
  entails_trans h (sepConj_mono (pts32_region _ _) (sepConj_mono_left (pts32_region _ _)))

omit [XHost] in
theorem kept_trans {t s : MachineData} (h1 h2 : Kept t s) (c : MachineData := t) : Kept t s :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

omit [XHost] in
/-- The pad word and the callee's return cell below the four saved registers. -/
theorem pad_split (r : BitVec 64) :
    memRegion (r - 48#64) 16 = memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 8 := by
  show memRegion _ (8 + 8) = _
  rw [memRegion_split (r - 48#64) 8 8 (by lia), show r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-- The callee's stack at a call made 48 bytes below the entry (four pushes, `subq $8`, `callq`). -/
theorem stk48 {r : BitVec 64} (h : StackAt 48 r) : StackAt 0 (r - 48#64) := by
  have e : r - 48#64 - BitVec.ofNat 64 0 = r - BitVec.ofNat 64 48 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine ⟨?_, ?_⟩ <;> rw [e]
  · exact h.1.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; lia)
  · exact h.2.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; lia)

inductive Cut | entry | names (a o : BitVec 32) | push (a o : BitVec 32)

/-- The registers behind the arms: at `pa_decl__names` and at `pa_decl__push`. -/
def CoreRegs (x : Args) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.regs.rbx = t.regs.rdi ∧ s.regs.r14 = t.regs.r14 ∧
    s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧ StackAt 48 t.regs.rsp.toBitVec ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ DeclAcc t.regs.r14.toBitVec (PaLps.lpsD (lx x)) ∧
    DeclsOK x.ds (PaLps.lpsD (lx x)) ∧
    s.regs.r12.toBitVec.toNat < 2 ^ 32 ∧ s.regs.r13.toBitVec.toNat = x.d.top ∧ x.d.top < 2 ^ 32 ∧
    x.d.top + PaLps.wN (lx x) ≤ x.d.bcap ∧ x.d.bw.length = x.d.bcap ∧ MaskRd x

def RecAtR (x : Args) (s : MachineData) (dh : DeclH) : Prop :=
  declOfH x.p (recG x) = .ok dh ∧ ∀ w1 : BitVec 64, w1.toNat % 2 ^ 32 = s.regs.r12.toBitVec.toNat → w1.toNat / 2 ^ 32 = s.regs.r13.toBitVec.toNat →
    DeclAt (PaLps.lpsOut (lx x)) (x.d.top + PaLps.wN (lx x)) s.regs.rdi.toBitVec w1 s.regs.rdx.toBitVec s.regs.rcx.toBitVec dh

def NamesRegs (x : Args) (t s : MachineData) (a o : BitVec 32) : Prop :=
  CoreRegs x t s ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 62 ∧ Own x.m.tab o (PaLps.hsOf (lx x)) ∧ (∃ dh, HasVal dh ∧ RecAtR x s dh) ∧
    LpsAt (PaLps.lpsOut (lx x)) (x.d.top + PaLps.wN (lx x)) x.d.top (PaLps.hsOf (lx x)) ∧
    ∃ ty v m1 m2, s.regs.rdx.toBitVec.toNat % 2 ^ 32 = ty ∧ s.regs.rdx.toBitVec.toNat / 2 ^ 32 = v ∧ a = m1 ||| m2 ∧ (x.p.st.decodeE ty).isSome ∧ (x.p.st.decodeE v).isSome ∧
      Covers x.m.tab m1 (NamesOf x.p.st ty) ∧ Covers x.m.tab m2 (NamesOf x.p.st v)

def PushRegs (x : Args) (t s : MachineData) : Prop :=
  CoreRegs x t s ∧ (∃ dh, RecAtR x s dh) ∧ ∀ w1 : BitVec 64, w1.toNat % 2 ^ 32 = s.regs.r12.toBitVec.toNat → w1.toNat / 2 ^ 32 = s.regs.r13.toBitVec.toNat →
    OwnAtW x.p.st (PaLps.lpsOut (lx x)) (x.d.top + PaLps.wN (lx x)) s.regs.rdi.toBitVec w1 s.regs.rdx.toBitVec

/-- An arm of a record with a value ends at `pa_decl__names`. -/
theorem names_regs {x : Args} {t s : MachineData} {o : BitVec 32} {i j : Nat} (hc : CoreRegs x t s) (h62 : s.regs.rdi.toBitVec.toNat < 2 ^ 62) (ho : Own x.m.tab o (PaLps.hsOf (lx x)))
    (hr : ∃ dh, HasVal dh ∧ RecAtR x s dh) (hl : LpsAt (PaLps.lpsOut (lx x)) (x.d.top + PaLps.wN (lx x)) x.d.top (PaLps.hsOf (lx x)))
    (hex : Look x.p.exprs x.ren.exprs.word x.m.ex.cells x.m.cap) (hi : Bnd x.m.ex.cells x.m.cap i) (hj : Bnd x.m.ex.cells x.m.cap j)
    (hty : s.regs.rdx.toBitVec.toNat % 2 ^ 32 = (x.m.ex.cells.getD i 0#32).toNat) (hv : s.regs.rdx.toBitVec.toNat / 2 ^ 32 = (x.m.ex.cells.getD j 0#32).toNat) :
    NamesRegs x t s (lmask x.m.exm i ||| lmask x.m.exm j) o :=
  have hmk : MaskRd x := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  ⟨hc, h62, ho, hr, hl, _, _, _, _, hty, hv, rfl, hmk.dec_at hex hi, hmk.dec_at hex hj, hmk.masks.ex.lmask hi.2, hmk.masks.ex.lmask hj.2⟩

/-- The memory behind the arms. -/
def PushMem (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (a o : BitVec 32) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 8 ∗
    memRegion (t.regs.rsp.toBitVec - 48#64) 8 ∗ ((t.regs.r14.toBitVec + 4032#64) ↦₃₂ a) ∗ ((t.regs.r14.toBitVec + 4040#64) ↦₃₂ o) ∗ memRegion (t.regs.r14.toBitVec + 4044#64) 4 ∗
    ((IdCells t.regs.r14.toBitVec x.m ∗ DeclCells t.regs.r14.toBitVec (PaLps.lpsD (lx x)) ∗
      (t.regs.rdi.toBitVec ↦₆₄* x.lw) ∗ (x.lw.getD 3 0#64 ↦₆₄* x.lps) ∗ (strPtr x.lw x.r ↦ᵣ x.sb)) ∗ R)

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pa_decl" | .names _ _ => "pa_decl__names" | .push _ _ => "pa_decl__push"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ s.regs.rdi = t.regs.rdi ∧ declC.args x s ∧ declC.acc x s ∧
        StackAt 48 s.regs.rsp.toBitVec
    | .names a o => fun s => NamesRegs x t s a o
    | .push _ _ => fun s => PushRegs x t s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 48) 48 ∗ (declC.pre x t.noMem ∗ R))
    | .names a o => fun _ => SepProp.Satisfies (PushMem x R ra t a o)
    | .push a o => fun _ => SepProp.Satisfies (PushMem x R ra t a o)
  meas
    | .entry => fun _ => 2 ^ 64
    | .names _ _ => fun _ => 1
    | .push _ _ => fun _ => 0

set_option hygiene false in
/-- An end at an exit of the code, the frame `R` kept. -/
macro "xgive" g:term : tactic => `(tactic| focus
  xend
  simp only [← SepProp.sepConj_assoc] at hm
  exact Or.inr ⟨⟨$g, h14, h15, (by first | exact hdf | rfl), hkept⟩, end_left hm⟩)

set_option hygiene false in
/-- The memory behind the arms. -/
macro "xpmem" : tactic => `(tactic| focus
  simp only [PushMem, IdCells, MaskCells, DeclCells, PaLps.lpsD, lx]
  rw [hsp, hbx, hbp, h12, h13, h14, hdi] at hm
  xsep hm)

/-- The block `b_x1` in the code. -/
theorem at_x1 {k : Nat} (hk : XInfixAt code k) : XInfixAt b_x1 (k + List.length b_entry) := by
  unfold code at hk
  iterate 13 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by first | simp only [List.length_append, Nat.add_assoc] | rfl)

/-- The block `b_thm` in the code. -/
theorem at_thm {k : Nat} (hk : XInfixAt code k) : XInfixAt b_thm (k + List.length b_entry + List.length b_x1) := by
  unfold code at hk
  iterate 12 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by first | simp only [List.length_append, Nat.add_assoc] | rfl)

/-- The block `b_x2` in the code. -/
theorem at_x2 {k : Nat} (hk : XInfixAt code k) : XInfixAt b_x2 (k + List.length b_entry + List.length b_x1 + List.length b_thm) := by
  unfold code at hk
  iterate 11 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by first | simp only [List.length_append, Nat.add_assoc] | rfl)

/-- The block `b_def` in the code. -/
theorem at_def {k : Nat} (hk : XInfixAt code k) : XInfixAt b_def (k + List.length b_entry + List.length b_x1 + List.length b_thm + List.length b_x2) := by
  unfold code at hk
  iterate 10 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by first | simp only [List.length_append, Nat.add_assoc] | rfl)

/-- The block `b_x3` in the code. -/
theorem at_x3 {k : Nat} (hk : XInfixAt code k) : XInfixAt b_x3 (k + List.length b_entry + List.length b_x1 + List.length b_thm + List.length b_x2 + List.length b_def) := by
  unfold code at hk
  iterate 9 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by first | simp only [List.length_append, Nat.add_assoc] | rfl)

/-- The block `b_ax` in the code. -/
theorem at_ax {k : Nat} (hk : XInfixAt code k) : XInfixAt b_ax (k + List.length b_entry + List.length b_x1 + List.length b_thm + List.length b_x2 + List.length b_def + List.length b_x3 + List.length b_defw0) := by
  unfold code at hk
  iterate 7 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by first | simp only [List.length_append, Nat.add_assoc] | rfl)

/-- The block `b_opq` in the code. -/
theorem at_opq {k : Nat} (hk : XInfixAt code k) : XInfixAt b_opq (k + List.length b_entry + List.length b_x1 + List.length b_thm + List.length b_x2 + List.length b_def + List.length b_x3 + List.length b_defw0 + List.length b_ax) := by
  unfold code at hk
  iterate 6 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by first | simp only [List.length_append, Nat.add_assoc] | rfl)

/-- The block `b_x4` in the code. -/
theorem at_x4 {k : Nat} (hk : XInfixAt code k) : XInfixAt b_x4 (k + List.length b_entry + List.length b_x1 + List.length b_thm + List.length b_x2 + List.length b_def + List.length b_x3 + List.length b_defw0 + List.length b_ax + List.length b_opq) := by
  unfold code at hk
  iterate 5 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by first | simp only [List.length_append, Nat.add_assoc] | rfl)

/-- The block `b_quot` in the code. -/
theorem at_quot {k : Nat} (hk : XInfixAt code k) : XInfixAt b_quot (k + List.length b_entry + List.length b_x1 + List.length b_thm + List.length b_x2 + List.length b_def + List.length b_x3 + List.length b_defw0 + List.length b_ax + List.length b_opq + List.length b_x4) := by
  unfold code at hk
  iterate 4 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by first | simp only [List.length_append, Nat.add_assoc] | rfl)

/-- The block `b_q4` in the code. -/
theorem at_q4 {k : Nat} (hk : XInfixAt code k) : XInfixAt b_q4 (k + List.length b_entry + List.length b_x1 + List.length b_thm + List.length b_x2 + List.length b_def + List.length b_x3 + List.length b_defw0 + List.length b_ax + List.length b_opq + List.length b_x4 + List.length b_quot) := by
  unfold code at hk
  iterate 3 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by first | simp only [List.length_append, Nat.add_assoc] | rfl)

/-- The look-up of an operand's mask: the four instructions in front of the label `l`, the id in `rax`, the expressions' map in `rcx`: the masks stand right below it. An id from the limit on (the word `S_XMLIM` at `S + 4048`) has no mask: "beyond". -/
def look (l : String) : Program := ⸨prog|
  movl $-2147483648, %edx
  cmpq 4048(%r14), %rax
  jae ❰l❱
  movl -536868800(%rcx,%rax,4), %edx⸩

/-- **The look-up of an operand's mask**: both ways come to the label with the mask in `edx`. -/
theorem look_runs {T : MachineState → Prop} {s : MachineData} {S idx eb : BitVec 64} (h14 : s.regs.r14.toBitVec = S) (hax : s.regs.rax.toBitVec = idx) (hcx : s.regs.rcx.toBitVec = eb) {P F F' : SepProp} {xm : List (BitVec 32)} {xl : Nat}
    (hP : P ⊢ ConLecheX86.Prove.Store.pointsToWords32 (ConLecheX86.Prove.F1.Apply.xmB eb) xm ∗ F) (hL : P ⊢ ((S + 4048#64) ↦₆₄ BitVec.ofNat 64 xl) ∗ F')
    (hxl : xm.length = xl) (hlim : xl ≤ 2 ^ 28) (hrL : RdOK (S + 4048#64) 8) (ha : WrOK (ConLecheX86.Prove.F1.Apply.xmB eb) (4 * xl)) {l : String} {B : Program} {k2 e : Nat} (hB : XInfixAt B k2)
    (hl : Kraken.Labels.label! l = Host.addrOf k2) (he : k2 + B.length = e)
    (h : ∀ f, wpS B (fun s' => Runs (Host.addrOf e) s' T) (fun a s' => Runs a s' T)
      { s with regs := { s.regs with rdx := ⟨BitVec.setWidth 64 (lmask xm idx.toNat)⟩ }, status := f } (Satisfies P)) :
    wpS (look l) (fun s' => Runs (Host.addrOf k2) s' T) (fun a s' => Runs a s' T) s (Satisfies P) := by
  subst h14 hax hcx
  have h28 : xl ≤ 2 ^ 32 := Nat.le_trans hlim (by decide)
  unfold look
  refine Given.wpS_rd (X86WP.Heap.MemRd.of_pts64 (a := s.regs.r14.toBitVec + 4048#64) (v := BitVec.ofNat 64 xl) hL) fun _ => ?_
  xstep 3
  · have hge : ¬ s.regs.rax.toBitVec.toNat < xm.length := by
      have h := ‹s.regs.rax.toBitVec.ult (BitVec.ofNat 64 xl) = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h
      lia
    have e1 : lmask xm s.regs.rax.toBitVec.toNat = 2147483648#32 := by unfold lmask; rw [ite_eq_right hge]; rfl
    rw [e1] at h
    exact X86WP.Loop.exit_goto_at hB hl he (h _)
  · have hlt' : s.regs.rax.toBitVec.toNat < xm.length := by
      have h := ‹s.regs.rax.toBitVec.ult (BitVec.ofNat 64 xl) = true›
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h
      lia
    have hlt : s.regs.rax.toBitVec.toNat < xl := by lia
    have e1 : lmask xm s.regs.rax.toBitVec.toNat = xm.getD s.regs.rax.toBitVec.toNat 0#32 := by unfold lmask; rw [ite_eq_left hlt']
    rw [e1] at h
    refine under_look (n := xl) (b := s.regs.rcx.toBitVec) (K := 536868800#64) (idx := s.regs.rax.toBitVec) (vs := xm) hP hlt' ha h28 hlt fun hm hr => ?_
    xstep 1
    exact X86WP.Loop.nil_goto_at hB he (h _)

set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (hlps : PaLps.lpsC.Meets 0 (Kraken.Labels.label! "pa_lps"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (declC.Outcome 48 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hal, hdi, ⟨hrec, hnm, hex, hcap, hds, hmk⟩,
    ⟨⟨hS, hDB, hBB⟩, hNM, hEX, hLR, hLP, hSB, hNA, hXA⟩, hstk⟩ := hpre
  have hrec0 := hrec
  obtain ⟨hl12, hname, hcnt, hlpsv, htype, hkind⟩ := hrec
  have hstk' := hstk
  obtain ⟨hsr, hsw⟩ := hstk'
  have hcl := hnm.len
  have hcle := hex.len
  have hxl := hmk.masks.xlen
  simp only [declC, IdCells, DeclCells, wd] at *
  rw [← h14, ← hdi]
  have hxr : RdOK (s.regs.r14.toBitVec + 4048#64) 8 := RdOK.of_wr (hS.sub 4048 8 (by decide))
  xstep 11
  · xend
    simp only [← SepProp.sepConj_assoc] at hm
    exact Or.inr ⟨⟨by first | exact ConLecheX86.Prove.Exit.GiveUp.reject | exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩, end_left hm⟩
  · have hn1 : (x.lw.getD 2 0#64).toNat < x.m.cap := below_of hcap (by assumption)
    have hi4 : (x.lw.getD 2 0#64 * 4#64).toNat = 4 * (x.lw.getD 2 0#64).toNat := PaLps.mul4_toNat (by lia)
    xrun hk
    · xend
      simp only [← SepProp.sepConj_assoc] at hm
      exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, hdf, hkept⟩, end_left hm⟩
    have hb2 := bnd_of hi4 hn1 (by assumption)
    rw [pad_split, scr_split]
    xcallHe hlps with (lx x) (frame := F)
    case hd => lia
    case hmem =>
      simp only [PaLps.lpsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, lx, IdCells, DeclCells]
      rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      simp only [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs => exact ⟨hcnt, hcl, hds.blen, hds.tle, hds.bcap32, hcap, hmk.masks.tab⟩
    case hacc => exact ⟨⟨hS, hDB, hBB⟩, hNM, hLP, hNA⟩
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
      rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact stk48 hstk
    case hend =>
      intro ra' a' s' hends hm'
      simp only [← SepProp.sepConj_assoc] at hm'
      exact Runs.done (Or.inl (Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1,
        kept_trans hkept hends.2.2.2.2⟩, end_left hm'⟩))
    case hret =>
      intro s' _
      simp only [PaLps.lpsC]
      refine wpS_pure1 (fun o hφ => ?_)
      obtain ⟨hown, hrax, hk32, hroom, hids⟩ := hφ
      replace hown : Own x.m.tab o (PaLps.hsOf (lx x)) := by
        have h := hown
        rw [show PaLps.Ps (lx x) (lx x).ids.length = (PaLps.vals (lx x) (lx x).ids.length).map BitVec.toNat from rfl, PaLps.vals_full, List.map_map] at h
        exact h
      simp only [afterCall, lx] at hrax
      simp only [lx] at hk32 hroom hids
      simp only [lx, IdCells, MaskCells, DeclCells, PaLps.lpsD]
      xstep 5
      · first | xgive GiveUp.reject | xgive GiveUp.exhausted
      · have hn5 : (x.lw.getD 5 0#64).toNat < x.m.cap := below_of hcap (by assumption)
        have hi5 : (x.lw.getD 5 0#64 * 4#64).toNat = 4 * (x.lw.getD 5 0#64).toNat :=
          PaLps.mul4_toNat (by lia)
        replace hroom : x.d.top + PaLps.wN (lx x) ≤ x.d.bcap := hroom
        have hroom' : x.d.top + PaLps.wN (lx x) ≤ x.d.bw.length := by rw [hds.blen]; exact hroom
        have hwN1 : 1 ≤ PaLps.wN (lx x) := by simp only [PaLps.wN, lpsWords]; lia
        have htop32 : x.d.top < 2 ^ 32 := by have := hds.bcap32; lia
        have hDS := PaLps.DeclsOK.lps (lx x) hds hroom
        have hBB' : WrOK x.d.bb (8 * (PaLps.lpsD (lx x)).bw.length) := by
          rw [hDS.blen]; show WrOK x.d.bb (8 * x.d.bcap); rw [← hds.blen]; exact hBB
        have hc12 := cell_word (cells := x.m.nm.cells) hi4
        have hc5 := cell_word (cells := x.m.ex.cells) hi5
        have core : ∀ s2 : MachineData, s2.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64 → s2.regs.rbx = s.regs.rdi → s2.regs.r14 = s.regs.r14 → s2.regs.r15 = s.regs.r15 →
            s2.df = false → Kept t s2 → s2.regs.r12.toBitVec.toNat < 2 ^ 32 → s2.regs.r13.toBitVec.toNat = x.d.top → CoreRegs x t s2 := by
          intro s2 a1 a2 a3 a4 a5 a6 a7 a8
          exact ⟨by rw [a1, hsp], a2.trans hdi, a3.trans h14, a4.trans h15, a5, a6, hsp ▸ hstk, hsp ▸ hal, by rw [← h14]; exact ⟨hS, hDB, hBB'⟩, hDS, a7, a8, htop32, hroom, hds.blen, hmk⟩
        refine look_runs (by rfl) (by rfl) (by rfl) (by xent) (by xent) hxl hmk.masks.lim hxr hXA (at_x1 hk) (X86WP.Loop.label_head (at_x1 hk) rfl) rfl fun f1 => ?_
        xstep 2
        have hlw : ∀ j : Nat, j < 12 → j < x.lw.length := fun j hj => by rw [hl12]; exact hj
        have acc48 : RdOK (s.regs.rdi.toBitVec + 48#64) 8 := hLR.sub 48 8 (by decide)
        refine Given.wpS_rd (Given.rd_word (a := s.regs.rdi.toBitVec) (ws := x.lw) 48 6 (by xent) rfl (hlw 6 (by decide)) (by decide))
          (fun g48 => ?_)
        have acc56 : RdOK (s.regs.rdi.toBitVec + 56#64) 8 := hLR.sub 56 8 (by decide)
        refine Given.wpS_rd (Given.rd_word (a := s.regs.rdi.toBitVec) (ws := x.lw) 56 7 (by xent) rfl (hlw 7 (by decide)) (by decide))
          (fun g56 => ?_)
        have acc64 : RdOK (s.regs.rdi.toBitVec + 64#64) 8 := hLR.sub 64 8 (by decide)
        refine Given.wpS_rd (Given.rd_word (a := s.regs.rdi.toBitVec) (ws := x.lw) 64 8 (by xent) rfl (hlw 8 (by decide)) (by decide))
          (fun g64 => ?_)
        have acc72 : RdOK (s.regs.rdi.toBitVec + 72#64) 8 := hLR.sub 72 8 (by decide)
        refine Given.wpS_rd (Given.rd_word (a := s.regs.rdi.toBitVec) (ws := x.lw) 72 9 (by xent) rfl (hlw 9 (by decide)) (by decide))
          (fun g72 => ?_)
        have acc80 : RdOK (s.regs.rdi.toBitVec + 80#64) 8 := hLR.sub 80 8 (by decide)
        refine Given.wpS_rd (Given.rd_word (a := s.regs.rdi.toBitVec) (ws := x.lw) 80 10 (by xent) rfl (hlw 10 (by decide)) (by decide))
          (fun g80 => ?_)
        have acc1040 : RdOK (s.regs.r14.toBitVec + 1040#64) 8 := RdOK.of_wr (hS.sub 1040 8 (by decide))
        have acc1072 : RdOK (s.regs.r14.toBitVec + 1072#64) 8 := RdOK.of_wr (hS.sub 1072 8 (by decide))
        refine Given.wpS_rd (X86WP.Heap.MemRd.of_pts64 (a := s.regs.r14.toBitVec + 1040#64) (v := x.m.ex.base) (by xent)) (fun g1040 => ?_)
        refine Given.wpS_rd (X86WP.Heap.MemRd.of_pts64 (a := s.regs.r14.toBitVec + 1072#64) (v := BitVec.ofNat 64 x.m.cap) (by xent))
          (fun g1072 => ?_)
        xstep 15
        all_goals first | xgive GiveUp.reject | xgive GiveUp.exhausted | xgive GiveUp.decline | skip
        all_goals have hB5 : Bnd x.m.ex.cells x.m.cap (x.lw.getD 5 0#64).toNat := bnd_of hi5 hn5 (by assumption)
        all_goals have hcv := cv_ok x hnm hex hrec0 hb2 hB5 hids
        all_goals have hlist : LpsAt (PaLps.lpsOut (lx x)) (x.d.top + PaLps.wN (lx x)) x.d.top (PaLps.hsOf (lx x)) := PaLps.lpsOut_at (lx x) hroom' hk32
        ·
          refine X86WP.Loop.exit_goto_at (at_thm hk) (X86WP.Loop.label_head (at_thm hk) rfl) rfl ?_
          have a48 := acc48
          have b48 := g48
          xstep 2
          have a1072 := acc1072
          have b1072 := g1072
          xstep 2
          all_goals first | xgive GiveUp.reject | xgive GiveUp.decline | skip
          have a1040 := acc1040
          have b1040 := g1040
          xstep 1
          have h0 : x.lw.getD 0 0#64 = 19#64 := by assumption
          obtain ⟨cvr, v, hr, hv, -⟩ := kind_thm hkind h0
          have hn6 : (x.lw.getD 6 0#64).toNat < x.m.cap := below_of hcap (by assumption)
          have hi6 : (x.lw.getD 6 0#64 * 4#64).toNat = 4 * (x.lw.getD 6 0#64).toNat := PaLps.mul4_toNat (by lia)
          have hc6 := cell_word (cells := x.m.ex.cells) hi6
          have hc : cvH x.p (cvIds x.ren.names.word x.ren.exprs.word cvr) = .ok (cvOf x) := by have h := hcv; rw [hr] at h; exact h
          have hb5 : (x.m.ex.cells.getD (x.lw.getD 5 0#64).toNat 0#32).toNat < 2 ^ 32 := (x.m.ex.cells.getD (x.lw.getD 5 0#64).toNat 0#32).isLt
          refine look_runs (by rfl) (by rfl) (by rfl) (by xent) (by xent) hxl hmk.masks.lim hxr hXA (at_x2 hk) (X86WP.Loop.label_head (at_x2 hk) rfl) rfl fun f2 => ?_
          xrun hk
          all_goals first | xgive GiveUp.reject | skip
          all_goals have hB6 : Bnd x.m.ex.cells x.m.cap (x.lw.getD 6 0#64).toNat := bnd_of hi6 hn6 (by assumption)
          all_goals have hdecl : declOfH x.p (recG x) = .ok (.thmDecl (cvOf x) (x.m.ex.cells.getD v 0#32).toNat) := declG_thm hr hc hex (hv ▸ hB6)
          xcut (.names (lmask x.m.exm (x.lw.getD 5 0#64).toNat ||| lmask x.m.exm (x.lw.getD 6 0#64).toNat) o)
          · refine names_regs (core _ rfl rfl rfl rfl rfl hkept cell_lt hrax) (by dsimp only; decide) hown ⟨.thmDecl (cvOf x) _, trivial, hdecl, fun w1 hw1 hw2 => ⟨.plain rfl (by decide), ?_, ?_, rfl⟩⟩ hlist hex hB5 hB6 ?_ ?_
            · refine cv_at x hroom' hk32 (by rw [hw1, ← hname]; exact hc12) (by rw [hw2]; exact hrax) ?_
              rw [or_shl_toNat cell_lt cell_lt, hc5, ← htype, pack_mod hb5]
            · rw [or_shl_toNat cell_lt cell_lt, hc6, hc5, pack_div hb5, hv]
            · rw [or_shl_toNat cell_lt cell_lt, hc5, pack_mod hb5]
            · rw [or_shl_toNat cell_lt cell_lt, hc6, hc5, pack_div hb5]
          · xpmem
        ·
          refine X86WP.Loop.exit_goto_at (at_def hk) (X86WP.Loop.label_head (at_def hk) rfl) rfl ?_
          have a80 := acc80
          have b80 := g80
          xstep 3
          all_goals first | xgive GiveUp.reject | xgive GiveUp.decline | skip
          have a72 := acc72
          have b72 := g72
          xstep 1
          have h0 : x.lw.getD 0 0#64 = 18#64 := by assumption
          have h10 : x.lw.getD 10 0#64 = 4#64 := by assumption
          obtain ⟨cvr, v, hs, sf, hr, hv, hh7, hh8, hlen, hbytes⟩ := kind_def hkind h0
          have hsb4 : x.sb.length = 4 := by rw [← hlen, h10]; rfl
          have hsp9 : strPtr x.lw x.r = x.lw.getD 9 0#64 := by rw [hr]; rfl
          rw [hsp9]
          rw [hsp9] at hSB g48 g56 g64 g1040 g1072
          xstep 2
          all_goals first | xgive GiveUp.reject | xgive GiveUp.decline | skip
          have a48 := acc48
          have b48 := g48
          xstep 1
          have a1072 := acc1072
          have b1072 := g1072
          xstep 2
          all_goals first | xgive GiveUp.reject | xgive GiveUp.decline | skip
          have a1040 := acc1040
          have b1040 := g1040
          xstep 1
          have hw : wordOfBytes .W32 (List.take 4 x.sb) = 1701208435#32 := by assumption
          have hsf := str_safe hbytes hsb4 hw
          subst hsf
          have hn6 : (x.lw.getD 6 0#64).toNat < x.m.cap := below_of hcap (by assumption)
          have hi6 : (x.lw.getD 6 0#64 * 4#64).toNat = 4 * (x.lw.getD 6 0#64).toNat := PaLps.mul4_toNat (by lia)
          have hc6 := cell_word (cells := x.m.ex.cells) hi6
          have hc : cvH x.p (cvIds x.ren.names.word x.ren.exprs.word cvr) = .ok (cvOf x) := by have h := hcv; rw [hr] at h; exact h
          have hb5 : (x.m.ex.cells.getD (x.lw.getD 5 0#64).toNat 0#32).toNat < 2 ^ 32 := (x.m.ex.cells.getD (x.lw.getD 5 0#64).toNat 0#32).isLt
          have a64 := acc64
          have b64 := g64
          have a56 := acc56
          have b56 := g56
          refine look_runs (by rfl) (by rfl) (by rfl) (by xent) (by xent) hxl hmk.masks.lim hxr hXA (at_x3 hk) (X86WP.Loop.label_head (at_x3 hk) rfl) rfl fun f2 => ?_
          xrun hk
          all_goals first | xgive GiveUp.reject | skip
          all_goals have hB6 : Bnd x.m.ex.cells x.m.cap (x.lw.getD 6 0#64).toNat := bnd_of hi6 hn6 (by assumption)
          all_goals have hdecl : declOfH x.p (recG x) = .ok (.defnDecl (cvOf x) (x.m.ex.cells.getD v 0#32).toNat (hintOf hs)) := declG_def hr hc hex (hv ▸ hB6)
          ·
            have h2 : (x.lw.getD 7 0#64 == 2#64) = false := by assumption
            xcut (.names (lmask x.m.exm (x.lw.getD 5 0#64).toNat ||| lmask x.m.exm (x.lw.getD 6 0#64).toNat) o)
            · refine names_regs (core _ rfl rfl rfl rfl rfl hkept cell_lt hrax) (hint_lt hh7) hown ⟨.defnDecl (cvOf x) _ _, trivial, hdecl, fun w1 hw1 hw2 => ⟨hint_w0 hh7, ?_, ?_, hint_nreg hh7 h2⟩⟩ hlist hex hB5 hB6 ?_ ?_
              · refine cv_at x hroom' hk32 (by rw [hw1, ← hname]; exact hc12) (by rw [hw2]; exact hrax) ?_
                rw [or_shl_toNat cell_lt cell_lt, hc5, ← htype, pack_mod hb5]
              · rw [or_shl_toNat cell_lt cell_lt, hc6, hc5, pack_div hb5, hv]
              · rw [or_shl_toNat cell_lt cell_lt, hc5, pack_mod hb5]
              · rw [or_shl_toNat cell_lt cell_lt, hc6, hc5, pack_div hb5]
            · rw [← hsp9] at hm
              xpmem
          ·
            have h2 : x.lw.getD 7 0#64 = 2#64 := by assumption
            xcut (.names (lmask x.m.exm (x.lw.getD 5 0#64).toNat ||| lmask x.m.exm (x.lw.getD 6 0#64).toNat) o)
            · refine names_regs (core _ rfl rfl rfl rfl rfl hkept cell_lt hrax) (hint_lt hh7) hown ⟨.defnDecl (cvOf x) _ _, trivial, hdecl, fun w1 hw1 hw2 => ⟨hint_w0 hh7, ?_, ?_, hint_reg hh7 h2 hh8⟩⟩ hlist hex hB5 hB6 ?_ ?_
              · refine cv_at x hroom' hk32 (by rw [hw1, ← hname]; exact hc12) (by rw [hw2]; exact hrax) ?_
                rw [or_shl_toNat cell_lt cell_lt, hc5, ← htype, pack_mod hb5]
              · rw [or_shl_toNat cell_lt cell_lt, hc6, hc5, pack_div hb5, hv]
              · rw [or_shl_toNat cell_lt cell_lt, hc5, pack_mod hb5]
              · rw [or_shl_toNat cell_lt cell_lt, hc6, hc5, pack_div hb5]
            · rw [← hsp9] at hm
              xpmem
        ·
          refine X86WP.Loop.exit_goto_at (at_ax hk) (X86WP.Loop.label_head (at_ax hk) rfl) rfl ?_
          have a48 := acc48
          have b48 := g48
          xrun hk
          all_goals first | xgive GiveUp.reject | xgive GiveUp.exhausted | xgive GiveUp.decline | skip
          have h0 : x.lw.getD 0 0#64 = 17#64 := by assumption
          have h6 : x.lw.getD 6 0#64 = 0#64 := by assumption
          obtain ⟨cvr, u, hr, hu, -⟩ := kind_ax hkind h0
          have hu' := hu h6
          subst hu'
          have hc : cvH x.p (cvIds x.ren.names.word x.ren.exprs.word cvr) = .ok (cvOf x) := by have h := hcv; rw [hr] at h; exact h
          have hdecl : declOfH x.p (recG x) = .ok (.axiomDecl (cvOf x)) := declG_ax hr hc
          xcut (.push (lmask x.m.exm (x.lw.getD 5 0#64).toNat) o)
          · refine ⟨core _ rfl rfl rfl rfl rfl hkept cell_lt hrax, ⟨_, hdecl, fun w1 hw1 hw2 => ⟨rfl, ?_, rfl⟩⟩, fun _ _ _ => .none (by dsimp only; decide)⟩
            exact cv_at x hroom' hk32 (by rw [hw1, ← hname]; exact hc12) (by rw [hw2]; exact hrax)
              (by rw [hc5, ← htype])
          · xpmem
        ·
          refine X86WP.Loop.exit_goto_at (at_opq hk) (X86WP.Loop.label_head (at_opq hk) rfl) rfl ?_
          have a56 := acc56
          have b56 := g56
          xstep 3
          all_goals first | xgive GiveUp.reject | xgive GiveUp.decline | skip
          have a48 := acc48
          have b48 := g48
          xstep 1
          have a1072 := acc1072
          have b1072 := g1072
          xstep 2
          all_goals first | xgive GiveUp.reject | xgive GiveUp.decline | skip
          have a1040 := acc1040
          have b1040 := g1040
          xstep 1
          have h0 : x.lw.getD 0 0#64 = 20#64 := by assumption
          have h7 : x.lw.getD 7 0#64 = 0#64 := by assumption
          obtain ⟨cvr, v, u, hr, hv, hu, -⟩ := kind_opq hkind h0
          have hu' := hu h7
          subst hu'
          have hn6 : (x.lw.getD 6 0#64).toNat < x.m.cap := below_of hcap (by assumption)
          have hi6 : (x.lw.getD 6 0#64 * 4#64).toNat = 4 * (x.lw.getD 6 0#64).toNat := PaLps.mul4_toNat (by lia)
          have hc6 := cell_word (cells := x.m.ex.cells) hi6
          have hc : cvH x.p (cvIds x.ren.names.word x.ren.exprs.word cvr) = .ok (cvOf x) := by have h := hcv; rw [hr] at h; exact h
          have hb5 : (x.m.ex.cells.getD (x.lw.getD 5 0#64).toNat 0#32).toNat < 2 ^ 32 := (x.m.ex.cells.getD (x.lw.getD 5 0#64).toNat 0#32).isLt
          refine look_runs (by rfl) (by rfl) (by rfl) (by xent) (by xent) hxl hmk.masks.lim hxr hXA (at_x4 hk) (X86WP.Loop.label_head (at_x4 hk) rfl) rfl fun f2 => ?_
          xrun hk
          all_goals first | xgive GiveUp.reject | skip
          all_goals have hB6 : Bnd x.m.ex.cells x.m.cap (x.lw.getD 6 0#64).toNat := bnd_of hi6 hn6 (by assumption)
          all_goals have hdecl : declOfH x.p (recG x) = .ok (.opaqueDecl (cvOf x) (x.m.ex.cells.getD v 0#32).toNat) := declG_opq hr hc hex (hv ▸ hB6)
          xcut (.names (lmask x.m.exm (x.lw.getD 5 0#64).toNat ||| lmask x.m.exm (x.lw.getD 6 0#64).toNat) o)
          · refine names_regs (core _ rfl rfl rfl rfl rfl hkept cell_lt hrax) (by dsimp only; decide) hown ⟨.opaqueDecl (cvOf x) _, trivial, hdecl, fun w1 hw1 hw2 => ⟨.plain rfl (by decide), ?_, ?_, rfl⟩⟩ hlist hex hB5 hB6 ?_ ?_
            · refine cv_at x hroom' hk32 (by rw [hw1, ← hname]; exact hc12) (by rw [hw2]; exact hrax) ?_
              rw [or_shl_toNat cell_lt cell_lt, hc5, ← htype, pack_mod hb5]
            · rw [or_shl_toNat cell_lt cell_lt, hc6, hc5, pack_div hb5, hv]
            · rw [or_shl_toNat cell_lt cell_lt, hc5, pack_mod hb5]
            · rw [or_shl_toNat cell_lt cell_lt, hc6, hc5, pack_div hb5]
          · xpmem
        ·
          refine X86WP.Loop.exit_goto_at (at_quot hk) (X86WP.Loop.label_head (at_quot hk) rfl) rfl ?_
          have a48 := acc48
          have b48 := g48
          xstep 2
          have a56 := acc56
          have b56 := g56
          xstep 5
          all_goals first | xgive GiveUp.reject | xgive GiveUp.exhausted | xgive GiveUp.decline | skip
          rotate_left
          ·
            have h0 : x.lw.getD 0 0#64 = 21#64 := by assumption
            obtain ⟨cvr, k, hr, hlen, hbytes⟩ := kind_quot hkind h0
            have hsp6 : strPtr x.lw x.r = x.lw.getD 6 0#64 := by rw [hr]; rfl
            rw [hsp6]
            rw [hsp6] at hSB
            have h7 : x.lw.getD 7 0#64 = 3#64 := by assumption
            have hsb3 : x.sb.length = 3 := by rw [← hlen, h7]; rfl
            xrun hk
            all_goals first | xgive GiveUp.reject | xgive GiveUp.exhausted | xgive GiveUp.decline | skip
            have hq1 : BitVec.setWidth 32 (wordOfBytes .W16 (List.take 2 x.sb)) = 28265#32 := by assumption
            have hq2 : wordOfBytes .W8 (List.take 1 (List.drop 2 x.sb)) = 100#8 := by assumption
            have hk := str_ind hbytes hsb3 hq1 hq2
            have hc : cvH x.p (cvIds x.ren.names.word x.ren.exprs.word cvr) = .ok (cvOf x) := by have h := hcv; rw [hr] at h; exact h
            have hdecl : declOfH x.p (recG x) = .ok (.quotDecl .ind (cvOf x)) := declG_quot hr hc (Or.inr (Or.inr (Or.inr ⟨hk, rfl⟩)))
            xcut (.push (lmask x.m.exm (x.lw.getD 5 0#64).toNat) o)
            · refine ⟨core _ rfl rfl rfl rfl rfl hkept cell_lt hrax, ⟨_, hdecl, fun w1 hw1 hw2 => ⟨rfl, ?_, rfl⟩⟩, fun _ _ _ => .none (by dsimp only; decide)⟩
              exact cv_at x hroom' hk32 (by rw [hw1, ← hname]; exact hc12) (by rw [hw2]; exact hrax)
                (by rw [hc5, ← htype])
            · rw [← hsp6] at hm
              xpmem
          ·
            refine X86WP.Loop.exit_goto_at (at_q4 hk) (X86WP.Loop.label_head (at_q4 hk) rfl) rfl ?_
            xstep 1
            have h0 : x.lw.getD 0 0#64 = 21#64 := by assumption
            obtain ⟨cvr, k, hr, hlen, hbytes⟩ := kind_quot hkind h0
            have hsp6 : strPtr x.lw x.r = x.lw.getD 6 0#64 := by rw [hr]; rfl
            rw [hsp6]
            rw [hsp6] at hSB
            have h7 : x.lw.getD 7 0#64 = 4#64 := by assumption
            have hsb4 : x.sb.length = 4 := by rw [← hlen, h7]; rfl
            have hc : cvH x.p (cvIds x.ren.names.word x.ren.exprs.word cvr) = .ok (cvOf x) := by have h := hcv; rw [hr] at h; exact h
            xrun hk
            all_goals first | xgive GiveUp.reject | xgive GiveUp.exhausted | xgive GiveUp.decline | skip
            · have hq : wordOfBytes .W32 (List.take 4 x.sb) = 1701869940#32 := by assumption
              have hk := str_type hbytes hsb4 hq
              have hdecl : declOfH x.p (recG x) = .ok (.quotDecl .type (cvOf x)) := declG_quot hr hc (Or.inl ⟨hk, rfl⟩)
              xcut (.push (lmask x.m.exm (x.lw.getD 5 0#64).toNat) o)
              · refine ⟨core _ rfl rfl rfl rfl rfl hkept cell_lt hrax, ⟨_, hdecl, fun w1 hw1 hw2 => ⟨rfl, ?_, rfl⟩⟩, fun _ _ _ => .none (by dsimp only; decide)⟩
                exact cv_at x hroom' hk32 (by rw [hw1, ← hname]; exact hc12) (by rw [hw2]; exact hrax)
                  (by rw [hc5, ← htype])
              · rw [← hsp6] at hm
                xpmem
            · have hq : wordOfBytes .W32 (List.take 4 x.sb) = 1919906915#32 := by assumption
              have hk := str_ctor hbytes hsb4 hq
              have hdecl : declOfH x.p (recG x) = .ok (.quotDecl .ctor (cvOf x)) := declG_quot hr hc (Or.inr (Or.inl ⟨hk, rfl⟩))
              xcut (.push (lmask x.m.exm (x.lw.getD 5 0#64).toNat) o)
              · refine ⟨core _ rfl rfl rfl rfl rfl hkept cell_lt hrax, ⟨_, hdecl, fun w1 hw1 hw2 => ⟨rfl, ?_, rfl⟩⟩, fun _ _ _ => .none (by dsimp only; decide)⟩
                exact cv_at x hroom' hk32 (by rw [hw1, ← hname]; exact hc12) (by rw [hw2]; exact hrax)
                  (by rw [hc5, ← htype])
              · rw [← hsp6] at hm
                xpmem
            · have hq : wordOfBytes .W32 (List.take 4 x.sb) = 1952868716#32 := by assumption
              have hk := str_lift hbytes hsb4 hq
              have hdecl : declOfH x.p (recG x) = .ok (.quotDecl .lift (cvOf x)) := declG_quot hr hc (Or.inr (Or.inr (Or.inl ⟨hk, rfl⟩)))
              xcut (.push (lmask x.m.exm (x.lw.getD 5 0#64).toNat) o)
              · refine ⟨core _ rfl rfl rfl rfl rfl hkept cell_lt hrax, ⟨_, hdecl, fun w1 hw1 hw2 => ⟨rfl, ?_, rfl⟩⟩, fun _ _ _ => .none (by dsimp only; decide)⟩
                exact cv_at x hroom' hk32 (by rw [hw1, ← hname]; exact hc12) (by rw [hw2]; exact hrax)
                  (by rw [hc5, ← htype])
              · rw [← hsp6] at hm
                xpmem

omit [XHost] in
/-- `leal -1(r), r'`. -/
theorem leal_pred (g : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 g - 1#64) = g - 1#32 := by
  apply BitVec.eq_of_toNat_eq
  have := g.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

theorem r_names {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (a o : BitVec 32) :
    (cuts x R ra t).Region (declC.Outcome 48 x R ra t) (.names a o) := by
  xenter hk
  obtain ⟨hcore, h62, hown, ⟨dh, hval, hdecl, hdat⟩, hlist, ty, v, m1, m2, hty, hv, ha, dty, dv, c1, c2⟩ := hpre
  have hc := hcore
  obtain ⟨hsp, hbx, h14, h15, hdf, hkept, hstk, hal, hacc, hDS, h12, h13, htop32, hroom, hbl, hmk⟩ := hc
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1
  simp only [PushMem, IdCells, MaskCells]
  rw [← h14]
  have plain : ∀ s2 : MachineData, s2.regs.rsp = s.regs.rsp → s2.regs.rbx = s.regs.rbx → s2.regs.r12 = s.regs.r12 → s2.regs.r13 = s.regs.r13 → s2.regs.r14 = s.regs.r14 →
      s2.regs.r15 = s.regs.r15 → s2.regs.rdi = s.regs.rdi → s2.regs.rdx = s.regs.rdx → s2.regs.rcx = s.regs.rcx → s2.df = false → Kept t s2 → PushRegs x t s2 := by
    intro s2 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    refine ⟨⟨by rw [a1]; exact hsp, a2.trans hbx, a5.trans h14, a6.trans h15, a10, a11, hstk, hal, hacc, hDS, by rw [a3]; exact h12, by rw [a4]; exact h13, htop32, hroom, hbl, hmk⟩,
      ⟨dh, hdecl, fun w1 h1 h2 => ?_⟩, fun w1 _ _ => .none (by rw [a7]; exact ownBit_plain h62)⟩
    rw [a7, a8, a9]; exact hdat w1 (by rw [← a3]; exact h1) (by rw [← a4]; exact h2)
  xrun hk
  iterate 2
    xcut (.push a o)
    · exact plain _ rfl rfl rfl rfl rfl rfl rfl rfl rfl hdf hkept
    · simp only [PushMem, IdCells, MaskCells]
      rw [← h14]
      xsep hm
  have hb : a &&& ~~~(o &&& 2147483647#32) = 0#32 := by assumption
  have hpg : (o &&& 2147483647#32 &&& pageBits) &&& ((o &&& 2147483647#32 &&& pageBits) - 1#32) = 0#32 := by
    show (o &&& 2147483647#32 &&& 8355840#32) &&& ((o &&& 2147483647#32 &&& 8355840#32) - 1#32) = 0#32
    rw [← leal_pred]; assumption
  obtain ⟨n1, n2⟩ := page_names hmk.masks.tab hown rfl hpg (ha ▸ hb) c1 c2
  xcut (.push a o)
  · refine ⟨⟨hsp, hbx, h14, h15, hdf, hkept, hstk, hal, hacc, hDS, h12, h13, htop32, hroom, hbl, hmk⟩, ⟨dh, hdecl, fun w1 h1 h2 => declAt_bit (hdat w1 h1 h2) hval h62⟩, fun w1 _ h2 _ _ => ?_⟩
    refine ⟨PaLps.hsOf (lx x), ?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [h2]; show LpsAt _ _ s.regs.r13.toBitVec.toNat _; rw [h13]; exact hlist
    · show (x.p.st.decodeE (s.regs.rdx.toBitVec.toNat % 2 ^ 32)).isSome; rw [hty]; exact dty
    · show OwnNames _ _ (s.regs.rdx.toBitVec.toNat % 2 ^ 32); rw [hty]; exact n1
    · show (x.p.st.decodeE (s.regs.rdx.toBitVec.toNat / 2 ^ 32)).isSome; rw [hv]; exact dv
    · show OwnNames _ _ (s.regs.rdx.toBitVec.toNat / 2 ^ 32); rw [hv]; exact n2
  · simp only [PushMem, IdCells, MaskCells]
    rw [← h14]
    xsep hm

omit [XHost] in
/-- The six pieces below the return cell at the return (the callee's return cell, the pad, the four saved words)
are the reservation of 48 bytes. -/
theorem frame48 (r a b c d : BitVec 64) :
    (memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 8 ∗ ((r - 32#64) ↦₆₄ a) ∗ ((r - 24#64) ↦₆₄ b) ∗
      ((r - 16#64) ↦₆₄ c) ∗ ((r - 8#64) ↦₆₄ d)) ⊢ memRegion (r - 48#64) 48 := by
  have e0 := memRegion_split (r - 48#64) 8 40 (by decide)
  have e1 := memRegion_split (r - 40#64) 8 32 (by decide)
  have e2 := memRegion_split (r - 32#64) 8 24 (by decide)
  have e3 := memRegion_split (r - 24#64) 8 16 (by decide)
  have e4 := memRegion_split (r - 16#64) 8 8 (by decide)
  rw [show r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e0
  rw [show r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e1
  rw [show r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e2
  rw [show r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e3
  rw [show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e4
  rw [show (48 : Nat) = 8 + 40 from rfl, e0, show (40 : Nat) = 8 + 32 from rfl, e1, show (32 : Nat) = 8 + 24 from rfl,
    e2, show (24 : Nat) = 8 + 16 from rfl, e3, show (16 : Nat) = 8 + 8 from rfl, e4]
  exact SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
      (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _)))))

/-- A return of `pa_decl`: what the contract's outcome asks, from the step and the memory. -/
theorem decl_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {d' : DeclImg}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hstep : DeclStep x d')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 48#64) 48 ∗
      ((IdCells t.regs.r14.toBitVec x.m ∗ MaskScr t.regs.r14.toBitVec ∗ DeclCells t.regs.r14.toBitVec d' ∗ (t.regs.rdi.toBitVec ↦₆₄* x.lw) ∗
        (x.lw.getD 3 0#64 ↦₆₄* x.lps) ∗ (strPtr x.lw x.r ↦ᵣ x.sb)) ∗ R)) :
    declC.Outcome 48 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left ?_))) hm
  simp only [declC, MachineData.noMem]
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro d')
  exact SepProp.pure_intro hstep

set_option maxHeartbeats 4000000 in
theorem r_push {k : Nat} (hk : XInfixAt code k) (hpush : PaPush.pushC.Meets 0 (Kraken.Labels.label! "pa_push"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (a o : BitVec 32) :
    (cuts x R ra t).Region (declC.Outcome 48 x R ra t) (.push a o) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, h14, h15, hdf, hkept, hstk, hal, hacc, hDS, h12, h13, htop32, hroom, hbl, hmk⟩, ⟨dh, hdecl, hdat⟩, hown⟩ := hpre
  have hstk' := hstk
  obtain ⟨hsr, hsw⟩ := hstk'
  simp only [PushMem]
  xrun hk
  xcallHe hpush with (⟨PaLps.lpsD (lx x)⟩ : PaPush.Args) (frame := F)
  case hd => lia
  case hmem =>
    simp only [PaPush.pushC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h14]
    simp only [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => show (s.regs.rsp.toBitVec).toNat % 16 = 0; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs => exact ⟨hDS.dlen, hDS.nle, hDS.cap58⟩
  case hacc =>
    show DeclAcc s.regs.r14.toBitVec (PaLps.lpsD (lx x))
    rw [h14]
    exact hacc
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8)
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact stk48 hstk
  case hend =>
    intro ra' a' s' hends hm'
    simp only [← SepProp.sepConj_assoc] at hm'
    exact Runs.done (Or.inl (Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1,
      kept_trans hkept hends.2.2.2.2⟩, end_left hm'⟩))
  case hret =>
    intro s' _
    simp only [PaPush.pushC]
    refine wpS_pure (fun hφ => ?_)
    obtain ⟨hrax, hn⟩ := hφ
    xstep 1
    rw [hsp]
    xrun hk
    xend
    have h4 : s.regs.r13.toBitVec.toNat < 2 ^ 32 := by lia
    have hw1 : (s.regs.r13.toBitVec <<< 32 ||| s.regs.r12.toBitVec).toNat % 2 ^ 32 = s.regs.r12.toBitVec.toNat := by
      rw [or_shl_toNat h4 h12, pack_mod h12]
    have hw2 : (s.regs.r13.toBitVec <<< 32 ||| s.regs.r12.toBitVec).toNat / 2 ^ 32 = s.regs.r13.toBitVec.toNat := by
      rw [or_shl_toNat h4 h12, pack_div h12]
    have hdlen : 4 * x.d.n + 3 < x.d.dw.length := by
      have h1 : x.d.dw.length = 4 * x.d.cap := hDS.dlen
      have h2 : x.d.n < x.d.cap := hn
      lia
    have hblen : x.d.top + PaLps.wN (lx x) ≤ x.d.bw.length := by rw [hbl]; exact hroom
    refine decl_ret (d' := PaPush.pushed (PaLps.lpsD (lx x)) s.regs.rdi.toBitVec
      (s.regs.r13.toBitVec <<< 32 ||| s.regs.r12.toBitVec) s.regs.rdx.toBitVec s.regs.rcx.toBitVec) rfl rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨dh, hdecl, DeclsOK.push hDS hn (BlkKeep.refl _ _) (Nat.le_refl _) hroom (hdat _ hw1 hw2), rfl, rfl, rfl, rfl,
        hmk.own.push hdlen (PaLps.lpsOut_keep (lx x) hblen) (Nat.le_add_right _ _) (hown _ hw1 hw2)⟩ ?_
    rw [h14] at hm
    rw [scr_split]
    refine SepProp.Satisfies.mono (SepProp.entails_trans ?_ (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left
      (frame48 t.regs.rsp.toBitVec t.regs.r13.toBitVec t.regs.r12.toBitVec t.regs.rbp.toBitVec
        t.regs.rbx.toBitVec)))) (SepProp.Satisfies.mono (words_out (S := t.regs.r14.toBitVec) (a := a) (o := o) (by xent)) hm)
    xent

theorem pa_decl_meets_code {k : Nat} (hk : XInfixAt code k)
    (hlps : PaLps.lpsC.Meets 0 (Kraken.Labels.label! "pa_lps"))
    (hpush : PaPush.pushC.Meets 0 (Kraken.Labels.label! "pa_push")) :
    declC.Meets 48 (Kraken.Labels.label! "pa_decl") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk hlps x R ra t | .names a o => r_names hk x R ra t a o | .push a o => r_push hk hpush x R ra t a o)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, rfl, hargs, hacc, hstk⟩ hmem

end ConLecheX86.Prove.F1.PaDecl
