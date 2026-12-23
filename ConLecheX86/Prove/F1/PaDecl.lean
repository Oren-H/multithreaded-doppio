import ConLecheX86Text.Version14
import ConLecheX86.Prove.F1.PaDeclFacts
import X86WP.Rules.AddrArith

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.Prove.Exit ConLeche.Frontend
open ConLecheX86.Prove.F1 (end_mem bytesU)

namespace ConLecheX86.Prove.F1.PaDecl

open ConLecheX86.Prove.F1.Apply

/-- `pa_decl:` (32 instructions). -/
def b_entry : Program := ⸨prog|
pa_decl:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %rbx
  movq 16(%rbx), %rax
  cmpq 1048(%r14), %rax
  jae cl_reject
  movq 1024(%r14), %rcx
  movl (%rcx,%rax,4), %r12d
  movq 24(%rbx), %rdi
  movq 32(%rbx), %rsi
  callq pa_lps
  movq %rax, %r13
  movq 40(%rbx), %rax
  cmpq 1064(%r14), %rax
  jae cl_reject
  movq 1040(%r14), %rcx
  movl (%rcx,%rax,4), %ebp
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

/-- `pa_decl__thm:` (10 instructions). -/
def b_thm : Program := ⸨prog|
pa_decl__thm:
  movq 48(%rbx), %rax
  cmpq 1064(%r14), %rax
  jae cl_reject
  movq 1040(%r14), %rcx
  movl (%rcx,%rax,4), %edx
  shlq $32, %rdx
  orq %rbp, %rdx
  movl $3, %edi
  xorl %ecx, %ecx
  jmp pa_decl__push⸩

/-- `pa_decl__def:` (17 instructions). -/
def b_def : Program := ⸨prog|
pa_decl__def:
  cmpq $4, 80(%rbx)
  jne cl_decline
  movq 72(%rbx), %rax
  cmpl $1701208435, (%rax)
  jne cl_decline
  movq 48(%rbx), %rax
  cmpq 1064(%r14), %rax
  jae cl_reject
  movq 1040(%r14), %rcx
  movl (%rcx,%rax,4), %edx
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
  jmp pa_decl__push⸩

/-- `pa_decl__ax:` (6 instructions). -/
def b_ax : Program := ⸨prog|
pa_decl__ax:
  cmpq $0, 48(%rbx)
  jne cl_decline
  movl $1, %edi
  movq %rbp, %rdx
  xorl %ecx, %ecx
  jmp pa_decl__push⸩

/-- `pa_decl__opq:` (12 instructions). -/
def b_opq : Program := ⸨prog|
pa_decl__opq:
  cmpq $0, 56(%rbx)
  jne cl_decline
  movq 48(%rbx), %rax
  cmpq 1064(%r14), %rax
  jae cl_reject
  movq 1040(%r14), %rcx
  movl (%rcx,%rax,4), %edx
  shlq $32, %rdx
  orq %rbp, %rdx
  movl $4, %edi
  xorl %ecx, %ecx
  jmp pa_decl__push⸩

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

/-- `pa_decl__q:` (5 instructions). -/
def b_q : Program := ⸨prog|
pa_decl__q:
  shlq $8, %rax
  orq $5, %rax
  movq %rax, %rdi
  movq %rbp, %rdx
  xorl %ecx, %ecx⸩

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

def code : Program := b_entry ++ b_thm ++ b_def ++ b_defw0 ++ b_ax ++ b_opq ++ b_quot ++ b_q4 ++ b_q ++ b_push

variable [XHost]

/-- **The contract of `pa_decl`.** -/
def declC : Contract Args where
  pre x t := IdCells t.regs.r14.toBitVec x.m ∗ DeclCells t.regs.r14.toBitVec x.d ∗
    (t.regs.rdi.toBitVec ↦₆₄* x.lw) ∗ (wd x.lw 3 ↦₆₄* x.lps) ∗ (strPtr x.lw x.r ↦ᵣ x.sb)
  args x _ := LRecOK x ∧ MapOK x.p.names x.m.nm x.m.nn x.m.cap ∧ MapOK x.p.exprs x.m.ex x.m.ne x.m.cap ∧
    x.m.cap ≤ 2 ^ 32 ∧ DeclsOK x.ds x.d
  post x t _ := ∃∗ d' : DeclImg, ⌜DeclStep x d'⌝ ∗
    (IdCells t.regs.r14.toBitVec x.m ∗ DeclCells t.regs.r14.toBitVec d' ∗
      (t.regs.rdi.toBitVec ↦₆₄* x.lw) ∗ (wd x.lw 3 ↦₆₄* x.lps) ∗ (strPtr x.lw x.r ↦ᵣ x.sb))
  ends _ t a s := GiveUpAt t a s
  acc x t := DeclAcc t.regs.r14.toBitVec x.d ∧ RdOK x.m.nm.base (4 * x.m.cap) ∧
    RdOK x.m.ex.base (4 * x.m.cap) ∧ RdOK t.regs.rdi.toBitVec 96 ∧ RdOK (wd x.lw 3) (8 * x.lps.length) ∧
    RdOK (strPtr x.lw x.r) x.sb.length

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

omit [XHost] in
theorem kept_trans {t s : MachineData} (h1 h2 : Kept t s) (c : MachineData := t) : Kept t s :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

omit [XHost] in
/-- The pad word and the callee's return cell below the four saved registers. -/
theorem pad_split (r : BitVec 64) :
    memRegion (r - 48#64) 16 = memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 8 := by
  show memRegion _ (8 + 8) = _
  rw [memRegion_split (r - 48#64) 8 8 (by omega), show r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 by bv_omega]

/-- The callee's stack at a call made 48 bytes below the entry (four pushes, `subq $8`, `callq`). -/
theorem stk48 {r : BitVec 64} (h : StackAt 48 r) : StackAt 0 (r - 48#64) := by
  have e : r - 48#64 - BitVec.ofNat 64 0 = r - BitVec.ofNat 64 48 := by bv_omega
  refine ⟨?_, ?_⟩ <;> rw [e]
  · exact h.1.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; omega)
  · exact h.2.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; omega)

inductive Cut | entry | push

/-- The registers at `pa_decl__push`. -/
def PushRegs (x : Args) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.regs.rbx = t.regs.rdi ∧ s.regs.r14 = t.regs.r14 ∧
    s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧ StackAt 48 t.regs.rsp.toBitVec ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ DeclAcc t.regs.r14.toBitVec (PaLps.lpsD (lx x)) ∧
    DeclsOK x.ds (PaLps.lpsD (lx x)) ∧
    s.regs.r12.toBitVec.toNat < 2 ^ 32 ∧ s.regs.r13.toBitVec.toNat = x.d.top ∧ x.d.top < 2 ^ 32 ∧
    x.d.top + PaLps.wN (lx x) ≤ x.d.bcap ∧
    ∃ dh, declOfH x.p x.r = .ok dh ∧ ∀ w1 : BitVec 64, w1.toNat % 2 ^ 32 = s.regs.r12.toBitVec.toNat →
      w1.toNat / 2 ^ 32 = s.regs.r13.toBitVec.toNat →
      DeclAt (PaLps.lpsOut (lx x)) (x.d.top + PaLps.wN (lx x)) s.regs.rdi.toBitVec w1 s.regs.rdx.toBitVec
        s.regs.rcx.toBitVec dh

/-- The memory at `pa_decl__push`. -/
def PushMem (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 8 ∗
    memRegion (t.regs.rsp.toBitVec - 48#64) 8 ∗
    ((IdCells t.regs.r14.toBitVec x.m ∗ DeclCells t.regs.r14.toBitVec (PaLps.lpsD (lx x)) ∗
      (t.regs.rdi.toBitVec ↦₆₄* x.lw) ∗ (x.lw.getD 3 0#64 ↦₆₄* x.lps) ∗ (strPtr x.lw x.r ↦ᵣ x.sb)) ∗ R)

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pa_decl" | .push => "pa_decl__push"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ s.regs.rdi = t.regs.rdi ∧ declC.args x s ∧ declC.acc x s ∧
        StackAt 48 s.regs.rsp.toBitVec
    | .push => fun s => PushRegs x t s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 48) 48 ∗ (declC.pre x t.noMem ∗ R))
    | .push => fun _ => SepProp.Satisfies (PushMem x R ra t)
  meas
    | .entry => fun _ => 2 ^ 64
    | .push => fun _ => 0

set_option hygiene false in
/-- An end at an exit of the code, the frame `R` kept. -/
macro "xgive" g:term : tactic => `(tactic| focus
  xend
  simp only [← SepProp.sepConj_assoc] at hm
  exact Or.inr ⟨⟨$g, h14, h15, (by first | exact hdf | rfl), hkept⟩, end_left hm⟩)

set_option hygiene false in
macro "xpregs" h:term : tactic => `(tactic| refine ⟨by show s.regs.rsp.toBitVec - 40#64 = _; rw [hsp], hdi, h14, h15,
  rfl, hkept, hsp ▸ hstk, hsp ▸ hal, by rw [← h14]; exact ⟨hS, hDB, hBB'⟩, hDS, cell_lt, hrax, htop32, hroom, _, $h, ?_⟩)

set_option hygiene false in
/-- The memory at `pa_decl__push`. -/
macro "xpmem" : tactic => `(tactic| focus
  simp only [PushMem, IdCells, DeclCells, PaLps.lpsD, lx]
  rw [hsp, hbx, hbp, h12, h13, h14, hdi] at hm
  xsep hm)

set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (hlps : PaLps.lpsC.Meets 0 (Kraken.Labels.label! "pa_lps"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (declC.Outcome 48 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hal, hdi, ⟨hrec, hnm, hex, hcap, hds⟩,
    ⟨⟨hS, hDB, hBB⟩, hNM, hEX, hLR, hLP, hSB⟩, hstk⟩ := hpre
  have hrec0 := hrec
  obtain ⟨hl12, hname, hcnt, hlpsv, htype, hkind⟩ := hrec
  have hstk' := hstk
  obtain ⟨hsr, hsw⟩ := hstk'
  have hcl := hnm.len
  have hnn := hnm.le
  have hcle := hex.len
  have hnne := hex.le
  simp only [declC, IdCells, DeclCells, wd] at *
  rw [← h14, ← hdi]
  xrun hk
  · xend
    simp only [← SepProp.sepConj_assoc] at hm
    exact Or.inr ⟨⟨by first | exact ConLecheX86.Prove.Exit.GiveUp.reject | exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩, end_left hm⟩
  · have hn1 : (x.lw.getD 2 0#64).toNat < x.m.nn := by
      have h : (x.lw.getD 2 0#64).ult (BitVec.ofNat 64 x.m.nn) = true := by assumption
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h; omega
    have hi4 : (x.lw.getD 2 0#64 * 4#64).toNat = 4 * (x.lw.getD 2 0#64).toNat := PaLps.mul4_toNat (by omega)
    xrun hk
    rw [pad_split]
    xcallHe hlps with (lx x) (frame := F)
    case hd => omega
    case hmem =>
      simp only [PaLps.lpsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, lx, IdCells, DeclCells]
      rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by bv_omega]
      simp only [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; bv_omega
    case hdf => exact hdf
    case hargs => exact ⟨hcnt, hnm, hds.blen, hds.tle, hds.bcap32, hcap⟩
    case hacc => exact ⟨⟨hS, hDB, hBB⟩, hNM, hLP⟩
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
      rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by bv_omega]
      exact stk48 hstk
    case hend =>
      intro ra' a' s' hends hm'
      simp only [← SepProp.sepConj_assoc] at hm'
      exact Runs.done (Or.inl (Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1,
        kept_trans hkept hends.2.2.2.2⟩, end_left hm'⟩))
    case hret =>
      intro s' _
      simp only [PaLps.lpsC]
      refine wpS_pure (fun hφ => ?_)
      obtain ⟨hrax, hk32, hroom, hids⟩ := hφ
      simp only [afterCall, lx] at hrax
      simp only [lx] at hk32 hroom hids
      simp only [lx, IdCells, DeclCells, PaLps.lpsD]
      xrun hk
      · first | xgive GiveUp.reject | xgive GiveUp.exhausted
      · have hn5 : (x.lw.getD 5 0#64).toNat < x.m.ne := by
          have h : (x.lw.getD 5 0#64).ult (BitVec.ofNat 64 x.m.ne) = true := by assumption
          simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h; omega
        have hi5 : (x.lw.getD 5 0#64 * 4#64).toNat = 4 * (x.lw.getD 5 0#64).toNat :=
          PaLps.mul4_toNat (by omega)
        have hcv := cv_ok' x hnm hex hrec0 hn1 hn5 hids
        replace hroom : x.d.top + PaLps.wN (lx x) ≤ x.d.bcap := hroom
        have hroom' : x.d.top + PaLps.wN (lx x) ≤ x.d.bw.length := by rw [hds.blen]; exact hroom
        have hwN1 : 1 ≤ PaLps.wN (lx x) := by simp only [PaLps.wN, lpsWords]; omega
        have htop32 : x.d.top < 2 ^ 32 := by have := hds.bcap32; omega
        have hDS := PaLps.DeclsOK.lps (lx x) hds hroom
        have hBB' : WrOK x.d.bb (8 * (PaLps.lpsD (lx x)).bw.length) := by
          rw [hDS.blen]; show WrOK x.d.bb (8 * x.d.bcap); rw [← hds.blen]; exact hBB
        have hc12 := cell_toNat hnm hn1 hi4
        have hc5 := cell_toNat hex hn5 hi5
        xrun hk
        all_goals first | xgive GiveUp.reject | xgive GiveUp.exhausted | xgive GiveUp.decline | skip
        ·
          have h0 : x.lw.getD 0 0#64 = 19#64 := by assumption
          obtain ⟨cvr, v, hr, hv, -⟩ := kind_thm hkind h0
          have hn6 : (x.lw.getD 6 0#64).toNat < x.m.ne := by
            have h : (x.lw.getD 6 0#64).ult (BitVec.ofNat 64 x.m.ne) = true := by assumption
            simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h; omega
          have hi6 : (x.lw.getD 6 0#64 * 4#64).toNat = 4 * (x.lw.getD 6 0#64).toNat := PaLps.mul4_toNat (by omega)
          have hc6 := cell_toNat hex hn6 hi6
          have hc : cvH x.p cvr = .ok (cvOf x) := by have h := hcv; rw [hr] at h; exact h
          have hvs : v < x.p.exprs.size := by have := hex.size; omega
          have hdecl : declOfH x.p x.r = .ok (.thmDecl (cvOf x) (x.p.exprs.getD v 0)) := by
            rw [hr]; exact decl_thm hc hvs
          have hb5 : x.p.exprs.getD (x.lw.getD 5 0#64).toNat 0 < 2 ^ 32 := hc5 ▸ cell_lt
          xrun hk
          xcut .push
          · refine ⟨by show s.regs.rsp.toBitVec - 40#64 = _; rw [hsp], hdi, h14, h15, rfl, hkept,
              hsp ▸ hstk, hsp ▸ hal, by rw [← h14]; exact ⟨hS, hDB, hBB'⟩, hDS, cell_lt, hrax, htop32, hroom,
              _, hdecl, fun w1 hw1 hw2 => ⟨rfl, ?_, ?_, rfl⟩⟩
            · refine cv_at x hroom' hk32 (by rw [hw1, ← hname]; exact hc12) (by rw [hw2]; exact hrax) ?_
              rw [or_shl_toNat cell_lt cell_lt, hc5, ← htype, pack_mod hb5]
            · rw [or_shl_toNat cell_lt cell_lt, hc6, hc5, pack_div hb5, hv]
          · simp only [PushMem, IdCells, DeclCells, PaLps.lpsD, lx]
            rw [hsp, hbx, hbp, h12, h13, h14, hdi] at hm
            xsep hm
        ·
          have h0 : x.lw.getD 0 0#64 = 18#64 := by assumption
          have h10 : x.lw.getD 10 0#64 = 4#64 := by assumption
          obtain ⟨cvr, v, hs, sf, hr, hv, hh7, hh8, hlen, hbytes⟩ := kind_def hkind h0
          have hsb4 : x.sb.length = 4 := by rw [← hlen, h10]; rfl
          have hsp9 : strPtr x.lw x.r = x.lw.getD 9 0#64 := by rw [hr]; rfl
          rw [hsp9]
          rw [hsp9] at hSB
          xrun hk
          all_goals first | xgive GiveUp.reject | xgive GiveUp.exhausted | xgive GiveUp.decline | skip
          have hw : wordOfBytes .W32 (List.take 4 x.sb) = 1701208435#32 := by assumption
          have hsf := str_safe hbytes hsb4 hw
          subst hsf
          have hn6 : (x.lw.getD 6 0#64).toNat < x.m.ne := by
            have h : (x.lw.getD 6 0#64).ult (BitVec.ofNat 64 x.m.ne) = true := by assumption
            simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h; omega
          have hi6 : (x.lw.getD 6 0#64 * 4#64).toNat = 4 * (x.lw.getD 6 0#64).toNat := PaLps.mul4_toNat (by omega)
          have hc6 := cell_toNat hex hn6 hi6
          have hc : cvH x.p cvr = .ok (cvOf x) := by have h := hcv; rw [hr] at h; exact h
          have hvs : v < x.p.exprs.size := by have := hex.size; omega
          have hdecl : declOfH x.p x.r = .ok (.defnDecl (cvOf x) (x.p.exprs.getD v 0) (hintOf hs)) := by
            rw [hr]; exact decl_def hc hvs
          have hb5 : x.p.exprs.getD (x.lw.getD 5 0#64).toNat 0 < 2 ^ 32 := hc5 ▸ cell_lt
          xrun hk
          ·
            have h2 : (x.lw.getD 7 0#64 == 2#64) = false := by assumption
            xcut .push
            · xpregs hdecl
              intro w1 hw1 hw2
              refine ⟨hint_w0 hh7, ?_, ?_, hint_nreg hh7 h2⟩
              · refine cv_at x hroom' hk32 (by rw [hw1, ← hname]; exact hc12) (by rw [hw2]; exact hrax) ?_
                rw [or_shl_toNat cell_lt cell_lt, hc5, ← htype, pack_mod hb5]
              · rw [or_shl_toNat cell_lt cell_lt, hc6, hc5, pack_div hb5, hv]
            · rw [← hsp9] at hm
              xpmem
          ·
            have h2 : x.lw.getD 7 0#64 = 2#64 := by assumption
            xcut .push
            · xpregs hdecl
              intro w1 hw1 hw2
              refine ⟨hint_w0 hh7, ?_, ?_, hint_reg hh7 h2 hh8⟩
              · refine cv_at x hroom' hk32 (by rw [hw1, ← hname]; exact hc12) (by rw [hw2]; exact hrax) ?_
                rw [or_shl_toNat cell_lt cell_lt, hc5, ← htype, pack_mod hb5]
              · rw [or_shl_toNat cell_lt cell_lt, hc6, hc5, pack_div hb5, hv]
            · rw [← hsp9] at hm
              xpmem
        ·
          have h0 : x.lw.getD 0 0#64 = 17#64 := by assumption
          have h6 : x.lw.getD 6 0#64 = 0#64 := by assumption
          obtain ⟨cvr, u, hr, hu, -⟩ := kind_ax hkind h0
          have hu' := hu h6
          subst hu'
          have hc : cvH x.p cvr = .ok (cvOf x) := by have h := hcv; rw [hr] at h; exact h
          have hdecl : declOfH x.p x.r = .ok (.axiomDecl (cvOf x)) := by rw [hr]; exact decl_ax hc
          xcut .push
          · refine ⟨by show s.regs.rsp.toBitVec - 40#64 = _; rw [hsp], hdi, h14, h15, rfl, hkept,
              hsp ▸ hstk, hsp ▸ hal, by rw [← h14]; exact ⟨hS, hDB, hBB'⟩, hDS, cell_lt, hrax, htop32, hroom,
              _, hdecl, fun w1 hw1 hw2 => ⟨rfl, ?_, rfl⟩⟩
            exact cv_at x hroom' hk32 (by rw [hw1, ← hname]; exact hc12) (by rw [hw2]; exact hrax)
              (by rw [hc5, ← htype])
          · simp only [PushMem, IdCells, DeclCells, PaLps.lpsD, lx]
            rw [hsp, hbx, hbp, h12, h13, h14, hdi] at hm
            xsep hm
        ·
          have h0 : x.lw.getD 0 0#64 = 20#64 := by assumption
          have h7 : x.lw.getD 7 0#64 = 0#64 := by assumption
          obtain ⟨cvr, v, u, hr, hv, hu, -⟩ := kind_opq hkind h0
          have hu' := hu h7
          subst hu'
          have hn6 : (x.lw.getD 6 0#64).toNat < x.m.ne := by
            have h : (x.lw.getD 6 0#64).ult (BitVec.ofNat 64 x.m.ne) = true := by assumption
            simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h; omega
          have hi6 : (x.lw.getD 6 0#64 * 4#64).toNat = 4 * (x.lw.getD 6 0#64).toNat := PaLps.mul4_toNat (by omega)
          have hc6 := cell_toNat hex hn6 hi6
          have hc : cvH x.p cvr = .ok (cvOf x) := by have h := hcv; rw [hr] at h; exact h
          have hvs : v < x.p.exprs.size := by have := hex.size; omega
          have hdecl : declOfH x.p x.r = .ok (.opaqueDecl (cvOf x) (x.p.exprs.getD v 0)) := by
            rw [hr]; exact decl_opq hc hvs
          have hb5 : x.p.exprs.getD (x.lw.getD 5 0#64).toNat 0 < 2 ^ 32 := hc5 ▸ cell_lt
          xrun hk
          xcut .push
          · refine ⟨by show s.regs.rsp.toBitVec - 40#64 = _; rw [hsp], hdi, h14, h15, rfl, hkept,
              hsp ▸ hstk, hsp ▸ hal, by rw [← h14]; exact ⟨hS, hDB, hBB'⟩, hDS, cell_lt, hrax, htop32, hroom,
              _, hdecl, fun w1 hw1 hw2 => ⟨rfl, ?_, ?_, rfl⟩⟩
            · refine cv_at x hroom' hk32 (by rw [hw1, ← hname]; exact hc12) (by rw [hw2]; exact hrax) ?_
              rw [or_shl_toNat cell_lt cell_lt, hc5, ← htype, pack_mod hb5]
            · rw [or_shl_toNat cell_lt cell_lt, hc6, hc5, pack_div hb5, hv]
          · simp only [PushMem, IdCells, DeclCells, PaLps.lpsD, lx]
            rw [hsp, hbx, hbp, h12, h13, h14, hdi] at hm
            xsep hm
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
          have hc : cvH x.p cvr = .ok (cvOf x) := by have h := hcv; rw [hr] at h; exact h
          have hdecl : declOfH x.p x.r = .ok (.quotDecl .ind (cvOf x)) := by
            rw [hr]; exact decl_quot hc (Or.inr (Or.inr (Or.inr ⟨hk, rfl⟩)))
          xcut .push
          · xpregs hdecl
            intro w1 hw1 hw2
            refine ⟨rfl, ?_, rfl⟩
            exact cv_at x hroom' hk32 (by rw [hw1, ← hname]; exact hc12) (by rw [hw2]; exact hrax)
              (by rw [hc5, ← htype])
          · rw [← hsp6] at hm
            xpmem
        ·
          have h0 : x.lw.getD 0 0#64 = 21#64 := by assumption
          obtain ⟨cvr, k, hr, hlen, hbytes⟩ := kind_quot hkind h0
          have hsp6 : strPtr x.lw x.r = x.lw.getD 6 0#64 := by rw [hr]; rfl
          rw [hsp6]
          rw [hsp6] at hSB
          have h7 : x.lw.getD 7 0#64 = 4#64 := by assumption
          have hsb4 : x.sb.length = 4 := by rw [← hlen, h7]; rfl
          have hc : cvH x.p cvr = .ok (cvOf x) := by have h := hcv; rw [hr] at h; exact h
          xrun hk
          all_goals first | xgive GiveUp.reject | xgive GiveUp.exhausted | xgive GiveUp.decline | skip
          · have hq : wordOfBytes .W32 (List.take 4 x.sb) = 1701869940#32 := by assumption
            have hk := str_type hbytes hsb4 hq
            have hdecl : declOfH x.p x.r = .ok (.quotDecl .type (cvOf x)) := by
              rw [hr]; exact decl_quot hc (Or.inl ⟨hk, rfl⟩)
            xcut .push
            · xpregs hdecl
              intro w1 hw1 hw2
              refine ⟨rfl, ?_, rfl⟩
              exact cv_at x hroom' hk32 (by rw [hw1, ← hname]; exact hc12) (by rw [hw2]; exact hrax)
                (by rw [hc5, ← htype])
            · rw [← hsp6] at hm
              xpmem
          · have hq : wordOfBytes .W32 (List.take 4 x.sb) = 1919906915#32 := by assumption
            have hk := str_ctor hbytes hsb4 hq
            have hdecl : declOfH x.p x.r = .ok (.quotDecl .ctor (cvOf x)) := by
              rw [hr]; exact decl_quot hc (Or.inr (Or.inl ⟨hk, rfl⟩))
            xcut .push
            · xpregs hdecl
              intro w1 hw1 hw2
              refine ⟨rfl, ?_, rfl⟩
              exact cv_at x hroom' hk32 (by rw [hw1, ← hname]; exact hc12) (by rw [hw2]; exact hrax)
                (by rw [hc5, ← htype])
            · rw [← hsp6] at hm
              xpmem
          · have hq : wordOfBytes .W32 (List.take 4 x.sb) = 1952868716#32 := by assumption
            have hk := str_lift hbytes hsb4 hq
            have hdecl : declOfH x.p x.r = .ok (.quotDecl .lift (cvOf x)) := by
              rw [hr]; exact decl_quot hc (Or.inr (Or.inr (Or.inl ⟨hk, rfl⟩)))
            xcut .push
            · xpregs hdecl
              intro w1 hw1 hw2
              refine ⟨rfl, ?_, rfl⟩
              exact cv_at x hroom' hk32 (by rw [hw1, ← hname]; exact hc12) (by rw [hw2]; exact hrax)
                (by rw [hc5, ← htype])
            · rw [← hsp6] at hm
              xpmem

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
  rw [show r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 by bv_omega] at e0
  rw [show r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 by bv_omega] at e1
  rw [show r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 by bv_omega] at e2
  rw [show r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 by bv_omega] at e3
  rw [show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by bv_omega] at e4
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
      ((IdCells t.regs.r14.toBitVec x.m ∗ DeclCells t.regs.r14.toBitVec d' ∗ (t.regs.rdi.toBitVec ↦₆₄* x.lw) ∗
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
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (declC.Outcome 48 x R ra t) .push := by
  xenter hk
  obtain ⟨hsp, hbx, h14, h15, hdf, hkept, hstk, hal, hacc, hDS, h12, h13, htop32, hroom, dh, hdecl, hdat⟩ := hpre
  have hstk' := hstk
  obtain ⟨hsr, hsw⟩ := hstk'
  simp only [PushMem]
  xrun hk
  xcallHe hpush with (⟨PaLps.lpsD (lx x)⟩ : PaPush.Args) (frame := F)
  case hd => omega
  case hmem =>
    simp only [PaPush.pushC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 by rw [hsp]; bv_omega, h14]
    simp only [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => show (s.regs.rsp.toBitVec).toNat % 16 = 0; rw [hsp]; bv_omega
  case hdf => exact hdf
  case hargs => exact ⟨hDS.dlen, hDS.nle, hDS.cap58⟩
  case hacc =>
    show DeclAcc s.regs.r14.toBitVec (PaLps.lpsD (lx x))
    rw [h14]
    exact hacc
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8)
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 by rw [hsp]; bv_omega]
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
    xrun hk
    rw [hsp]
    xrun hk
    xend
    have h4 : s.regs.r13.toBitVec.toNat < 2 ^ 32 := by omega
    have hw1 : (s.regs.r13.toBitVec <<< 32 ||| s.regs.r12.toBitVec).toNat % 2 ^ 32 = s.regs.r12.toBitVec.toNat := by
      rw [or_shl_toNat h4 h12, pack_mod h12]
    have hw2 : (s.regs.r13.toBitVec <<< 32 ||| s.regs.r12.toBitVec).toNat / 2 ^ 32 = s.regs.r13.toBitVec.toNat := by
      rw [or_shl_toNat h4 h12, pack_div h12]
    refine decl_ret (d' := PaPush.pushed (PaLps.lpsD (lx x)) s.regs.rdi.toBitVec
      (s.regs.r13.toBitVec <<< 32 ||| s.regs.r12.toBitVec) s.regs.rdx.toBitVec s.regs.rcx.toBitVec) rfl rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨dh, hdecl, DeclsOK.push hDS hn (BlkKeep.refl _ _) (Nat.le_refl _) hroom (hdat _ hw1 hw2), rfl, rfl, rfl, rfl⟩ ?_
    rw [h14] at hm
    refine SepProp.Satisfies.mono (SepProp.entails_trans ?_ (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left
      (frame48 t.regs.rsp.toBitVec t.regs.r13.toBitVec t.regs.r12.toBitVec t.regs.rbp.toBitVec
        t.regs.rbx.toBitVec)))) hm
    xent

omit [XHost] in
/-- The blocks above are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.pa_decl := by rfl

theorem pa_decl_meets_code {k : Nat} (hk : XInfixAt code k)
    (hlps : PaLps.lpsC.Meets 0 (Kraken.Labels.label! "pa_lps"))
    (hpush : PaPush.pushC.Meets 0 (Kraken.Labels.label! "pa_push")) :
    declC.Meets 48 (Kraken.Labels.label! "pa_decl") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk hlps x R ra t | .push => r_push hk hpush x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, rfl, hargs, hacc, hstk⟩ hmem

/-- **`pa_decl`, the pinned text.** The code the reader reads from the pinned text of `pa_decl`,
placed anywhere in any host program, meets `declC`, when `pa_lps` and `pa_push` meet theirs. -/
theorem pa_decl_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_decl k)
    (hlps : PaLps.lpsC.Meets 0 (Kraken.Labels.label! "pa_lps"))
    (hpush : PaPush.pushC.Meets 0 (Kraken.Labels.label! "pa_push")) :
    declC.Meets 48 (Kraken.Labels.label! "pa_decl") :=
  pa_decl_meets_code (code_eq_text ▸ hk) hlps hpush

end ConLecheX86.Prove.F1.PaDecl
