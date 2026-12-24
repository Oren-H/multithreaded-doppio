import ConLecheX86.F2.Prove.F9.Sg.Reads
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclRd DeclCells DeclImg)
open ConLecheX86.Model.StrGate

namespace ConLecheX86.F2.Prove.F9.Sg

/-! ## The code -/

namespace Cert

def s0 : Program := ⸨prog|
sg_subst:
  testl %edi, %edi
  jne subst_const0
  movl %edx, %eax
  retq⸩

/-- `sg_subst`. -/
def codeSubst : Program := s0

def g0 : Program := ⸨prog|
sg_cert_guard:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rsi, %rbx
  movl %edx, %ebp
  movl %ecx, %r13d
  callq pin_term_guard
  testl %eax, %eax
  je sg_cert_guard__no
  xorl %r12d, %r12d⸩

def g1 : Program := ⸨prog|
sg_cert_guard__ty:
  cmpl 0(%rbx), %r12d
  jae sg_cert_guard__concl
  movl %ebp, %edi
  movl %r13d, %esi
  movl 16(%rbx,%r12,4), %edx
  callq sg_subst
  movl %eax, %edi
  callq consts_resolve
  testl %eax, %eax
  je sg_cert_guard__no
  addl $1, %r12d
  jmp sg_cert_guard__ty⸩

def g2 : Program := ⸨prog|
sg_cert_guard__concl:
  movl %ebp, %edi
  movl %r13d, %esi
  movl 8(%rbx), %edx
  callq sg_subst
  movl %eax, %edi
  callq consts_resolve
  jmp sg_cert_guard__out⸩

def g3 : Program := ⸨prog|
sg_cert_guard__no:
  xorl %eax, %eax⸩

def g4 : Program := ⸨prog|
sg_cert_guard__out:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `sg_cert_guard`. -/
def codeGuard : Program := g0 ++ g1 ++ g2 ++ g3 ++ g4

def c0 : Program := ⸨prog|
sg_cert_check:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rsi, %rbx
  movl %edx, %ebp
  movl %ecx, %r13d
  movl %edi, (%rsp)
  xorl %r12d, %r12d⸩

def c1 : Program := ⸨prog|
sg_cert_check__app:
  cmpl 0(%rbx), %r12d
  jae sg_cert_check__infer
  movl %ebp, %edi
  movl %r13d, %esi
  movl 16(%rbx,%r12,4), %edx
  callq sg_subst
  movl %r12d, %edi
  movl %eax, %esi
  callq st_mk_fvar
  movl (%rsp), %edi
  movl %eax, %esi
  callq st_mk_app
  movl %eax, (%rsp)
  addl $1, %r12d
  jmp sg_cert_check__app⸩

def c2 : Program := ⸨prog|
sg_cert_check__infer:
  movl (%rsp), %edi
  xorl %esi, %esi
  movl 4(%rbx), %edx
  callq infer
  movl %eax, (%rsp)
  movl %ebp, %edi
  movl %r13d, %esi
  movl 8(%rbx), %edx
  callq sg_subst
  movl (%rsp), %edi
  movl %eax, %esi
  movl 4(%rbx), %edx
  callq defeq
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `sg_cert_check`. -/
def codeCheck : Program := c0 ++ c1 ++ c2

/-- The whole file: `sg_subst`, `sg_cert_guard`, `sg_cert_check`. -/
def code : Program := codeSubst ++ codeGuard ++ codeCheck

variable [XHost]

/-- `sg_subst` in the file. -/
theorem at_subst {k : Nat} (h : XInfixAt code k) : XInfixAt codeSubst k :=
  infix_append_left (infix_append_left h)

/-- `sg_cert_guard` in the file. -/
theorem at_guard {k : Nat} (h : XInfixAt code k) : XInfixAt codeGuard (k + codeSubst.length) :=
  infix_append_right (infix_append_left h)

/-- `sg_cert_check` in the file. -/
theorem at_check {k : Nat} (h : XInfixAt code k) : XInfixAt codeCheck (k + (codeSubst ++ codeGuard).length) :=
  infix_append_right h

end Cert

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

variable [XHost] (A : ArmsIR)

/-! ## `sg_subst` -/

namespace Subst

inductive Cut | entry

def cuts (x : AArgsR A (Sb × Handle)) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "sg_subst"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((sgSubstA A).pre x t.noMem ∗ R))
  meas | .entry => fun _ => 0

end Subst

omit [XHost] in
/-- Below `2 ^ 32` a register survives `movl`. -/
theorem zext_nat {w : BitVec 64} {h : Nat} (hw : w.toNat = h) (hh : h < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = h := by
  simp only [BitVec.toNat_setWidth]; lia

omit [XHost] in
/-- A u32 word loaded into a register. -/
theorem zext_w (w : BitVec 32) : (BitVec.setWidth 64 w).toNat = w.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := w.isLt; lia)

omit [XHost] in
/-- An entry state from the cells at the call: the return cell and an assertion. -/
theorem call0_of {P : SepProp} {ra : Int64} {s : MachineData} (hal : s.regs.rsp.toBitVec.toNat % 16 = 8)
    (hdf : s.df = false) (hm : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ P) :
    Kraken.X64.SysV.Call 0 (Satisfies P) ra s := by
  refine ⟨hal, hdf, ?_⟩
  refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m' hm' => ?_) (sat_split_retCell hm)
  have h0 : m' ⊨ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ P := by
    rw [memRegion_zero, emp_sepConj]; exact hm'
  exact sat_split_region (by decide) h0

/-- No substitution: the first register is 0. -/
theorem sb_none {σ : DS A.C} {r1 r2 : BitVec 64} (h : SbRegs A σ none r1 r2) : r1 = 0#64 := h

/-- An outcome of `subst_const0` from the tail jump is an outcome of `sg_subst`. -/
theorem subst_out {S B : BitVec 64} {d : DeclImg} {σ : DS A.C} {g : A.G} {lo : BitVec 64} {cv : Handle × Handle}
    {e : Handle} {R : SepProp} {ra : Int64} {t s : MachineData} {st : MachineState} (hr : s.regs = t.regs)
    (h : (substA A).Outcome 0 ⟨S, B, d, σ, g, lo, ⟨cv.1, cv.2, e⟩⟩ R ra s st) :
    (sgSubstA A).Outcome 0 ⟨S, B, d, σ, g, lo, (some cv, e)⟩ R ra t st := by
  rcases h with ⟨hpc, ⟨hrsp, hdf, hsv, hm⟩, hk, -⟩ | ⟨⟨hg, h14, h15, hdf', hk'⟩, hm⟩
  · refine Or.inl ⟨hpc, ⟨hr ▸ hrsp, hdf, ?_, ?_⟩, hk, trivial⟩
    · unfold Kraken.X64.SysV.SavedRegs at hsv ⊢; rw [← hr]; exact hsv
    · simp only [substA, sgSubstA, amCR, MachineData.noMem] at hm ⊢
      rw [← hr]; exact hm
  · refine Or.inr ⟨⟨hg, ?_, ?_, hdf', hk'⟩, hm⟩
    · dsimp only at h14 ⊢; rw [← hr]; exact h14
    · dsimp only at h15 ⊢; rw [← hr]; exact h15

/-- `sg_subst` from its entry: a tail jump to `subst_const0`, or the term itself. -/
theorem subst_region {k : Nat} (hk : XInfixAt Cert.codeSubst k)
    (hsub : (substA A).Meets 0 (Kraken.Labels.label! "subst_const0"))
    (x : AArgsR A (Sb × Handle)) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (sgSubstA A).args x t.noMem) (hacc : (sgSubstA A).acc x t.noMem)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackOK 0 t) :
    (Subst.cuts A x R ra t).Region ((sgSubstA A).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hregs, hdf⟩ := hpre
  obtain ⟨S, B, d, σ, g, lo, s0, e⟩ := x
  obtain ⟨h14, h15, ⟨hsb, hdx, hle⟩, hlo, hneed⟩ := hargs
  dsimp only at h14 h15 hsb hdx hneed
  have he32 : e < 2 ^ 32 := A.live_lt hle.1
  have hrd : RdOK s.regs.rsp.toBitVec 8 := by
    have h := hstk.1
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 0 = t.regs.rsp.toBitVec from BitVec.sub_zero _] at h
    rw [hregs]; exact h
  xrun hk
  · rename_i hne
    cases s0 with
    | none =>
      exfalso
      have h0 : s.regs.rdi.toBitVec = 0#64 := by rw [hregs]; exact sb_none A hsb
      rw [h0] at hne
      exact absurd hne (by decide)
    | some cv =>
      obtain ⟨hdi, hsi, -, hln, hlr⟩ := hsb
      refine exit_runs (fun m hm => ?_)
      refine Contract.Meets.use hsub (x := ⟨S, B, d, σ, g, lo, ⟨cv.1, cv.2, e⟩⟩) (R := R) (ra := ra) ?_ ?_ ?_ ?_ ?_
      · refine call0_of ?_ hdf ?_
        · dsimp only; rw [hregs]; exact hal
        · simp only [sgSubstA, substA, amCR, MachineData.noMem] at hm ⊢
          rw [hregs] at hm ⊢
          exact hm
      · simp only [substA, amCR, MachineData.noMem]
        rw [hregs]
        exact ⟨h14, h15, ⟨hdi, hsi, hdx, hln, hlr, hle⟩, hlo, hneed⟩
      · simp only [sgSubstA, substA, amCR, MachineData.noMem] at hacc ⊢
        rw [hregs]; exact hacc
      · unfold StackOK at hstk ⊢
        dsimp only; rw [hregs]; exact hstk
      · intro st hst
        exact Eventually.done _ (Or.inl (subst_out A (by dsimp only; exact hregs) hst))
  · rename_i hz
    cases s0 with
    | some cv =>
      exfalso
      obtain ⟨hdi, -, h0, hln, -⟩ := hsb
      have h1 : (BitVec.setWidth 32 s.regs.rdi.toBitVec).toNat = 0 := by rw [hz]; rfl
      have h32 := A.live_lt hln.1
      rw [hregs, BitVec.toNat_setWidth, hdi, Nat.mod_eq_of_lt h32] at h1
      exact h0 h1
    | none =>
      xend
      refine amC_retR A (v := e) (σ' := σ) (g' := g) ?_ hdf ?_ ⟨rfl, rfl, rfl, rfl⟩ rfl ?_ (A.grows_refl _ _) ?_
      · dsimp only; rw [hregs]
      · dsimp only [Kraken.X64.SysV.SavedRegs]; rw [hregs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · refine ⟨?_, hle⟩
        dsimp only [MachineData.noMem]
        rw [hregs]; exact zext_nat hdx he32
      · simp only [sgSubstA, amCR, MachineData.noMem] at hm ⊢
        rw [hregs] at hm; exact hm

/-- **`sg_subst` meets its contract**, given that `subst_const0` meets its own. -/
theorem sg_subst_meets {k : Nat} (hk : XInfixAt Cert.codeSubst k)
    (hsub : (substA A).Meets 0 (Kraken.Labels.label! "subst_const0")) :
    (sgSubstA A).Meets 0 (Kraken.Labels.label! "sg_subst") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (Subst.cuts A x R ra t).runs_label (fun | .entry => subst_region A hk hsub x R ra t hargs hacc hal hstk)
    .entry rfl ⟨rfl, hdf⟩ hmem

/-! ## The frame of `sg_cert_guard` and `sg_cert_check` -/

/-- The cells of the frame above its 8 free bytes, at `sp = rsp`: the four saved registers and the return cell. -/
def CertFr (ra : Int64) (t : MachineData) (sp : BitVec 64) : SepProp :=
  ((sp + 40#64) ↦₆₄ ra.toBitVec) ∗ ((sp + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((sp + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((sp + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((sp + 8#64) ↦₆₄ t.regs.r13.toBitVec)

omit [XHost] in
/-- The stack area of the entry: the area below the frame, the 8 free bytes, the four pushes. -/
theorem cert_split (lo r : BitVec 64) (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion lo ((r - 40#64).toNat - lo.toNat) ∗ memRegion (r - 40#64) 8 ∗ memRegion (r - 32#64) 8 ∗
        memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  have hr := r.isLt
  rw [ConLecheX86.F2.Prove.F9.Arms.stack_split lo r 40 h]
  congr 1
  rw [memRegion_split _ 8 32 (by lia), memRegion_split _ 8 24 (by lia), memRegion_split _ 8 16 (by lia),
    memRegion_split _ 8 8 (by lia)]
  have e1 : r - BitVec.ofNat 64 40 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4]

omit [XHost] in
/-- The frame as the four pushes leave it. -/
theorem cert_fr {ra : Int64} {t s : MachineData} (hr : s.regs = t.regs) :
    CertFr ra t (s.regs.rsp.toBitVec - 40#64) =
      ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) := by
  unfold CertFr
  rw [hr]
  have e1 : t.regs.rsp.toBitVec - 40#64 + 40#64 = t.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 40#64 + 32#64 = t.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : t.regs.rsp.toBitVec - 40#64 + 24#64 = t.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : t.regs.rsp.toBitVec - 40#64 + 16#64 = t.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : t.regs.rsp.toBitVec - 40#64 + 8#64 = t.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5]
  ac_rfl

/-- **What the entry's stack area gives below the prologue.** -/
structure CertStk (lo : BitVec 64) (t : MachineData) (sp : BitVec 64) : Prop where
  nat : sp.toNat = t.regs.rsp.toBitVec.toNat - 40
  top : lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat
  room : lo.toNat + 216 ≤ sp.toNat
  al : sp.toNat % 16 = 0
  area : StackArea lo sp
  rd : RdOK sp 48
  wr : WrOK sp 48

theorem cert_stk {lo sp : BitVec 64} {t : MachineData} (hsp : sp + 40#64 = t.regs.rsp.toBitVec)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hsa : StackArea lo t.regs.rsp.toBitVec)
    (hneed : lo.toNat + 256 ≤ t.regs.rsp.toBitVec.toNat) : CertStk lo t sp := by
  have hrt := t.regs.rsp.toBitVec.isLt
  have e : sp = t.regs.rsp.toBitVec - BitVec.ofNat 64 40 := by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hn : sp.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [e]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hg := hsa.guard (slack := 40) (by lia)
  refine ⟨hn, by lia, by lia, by lia, ?_, ?_, ?_⟩
  · rw [e]; exact hsa.below (n := 40) (by lia)
  · rw [e]; exact hg.1
  · rw [e]; exact hg.2

structure CertAt (x : AArgsR A CertA) (t : MachineData) (σ : DS A.C) (g : A.G) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec + 40#64 = t.regs.rsp.toBitVec
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  df : s.df = false
  rbx : s.regs.rbx.toBitVec = slotAddr x.S x.a.i
  sb : SbRegs A σ x.a.s s.regs.rbp.toBitVec s.regs.r13.toBitVec
  core : σ = { x.σ with core := σ.core }
  grows : A.Grows x.σ x.g σ g
  lo : A.LoOK g x.lo
  fv : A.fv σ g = fvxR A x

variable {A}

/-- `CertAt` at another state of the same frame, after a call that changed only the core. -/
theorem CertAt.step (hFL : DmCertCheck.FvLiftR A) {x : AArgsR A CertA} {t : MachineData} {σ : DS A.C} {g : A.G}
    {s s' : MachineData} (h : CertAt A x t σ g s) {σ' : DS A.C} {g' : A.G} (hs : σ' = { σ with core := σ'.core })
    (hg : A.Grows σ g σ' g') (hrsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = false) (hbx : s'.regs.rbx = s.regs.rbx)
    (hbp : s'.regs.rbp = s.regs.rbp) (h13 : s'.regs.r13 = s.regs.r13) : CertAt A x t σ' g' s' := by
  refine ⟨by rw [hrsp]; exact h.rsp, h14.trans h.r14, h15.trans h.r15, hdf, by rw [hbx]; exact h.rbx, ?_, ?_,
    A.grows_trans h.grows hg, A.lo_grows _ _ _ _ _ hg h.lo, (core_fv hFL hs hg).trans h.fv⟩
  · rw [hbp, h13]; exact h.sb.grows hg
  · exact ConLecheX86.Prove.F9.PinsC.C16.DmCertCheck.core_trans h.core hs

/-- The substitution's registers after `movl`. -/
theorem SbRegs.zext {σ : DS A.C} {s : Sb} {r1 r2 : BitVec 64} (h : SbRegs A σ s r1 r2) :
    SbRegs A σ s (BitVec.setWidth 64 (BitVec.setWidth 32 r1)) (BitVec.setWidth 64 (BitVec.setWidth 32 r2)) := by
  cases s with
  | none =>
    rw [sb_none A h]
    exact @id (0#64 = 0#64) rfl
  | some cv =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨zext_nat h1 (A.live_lt h4.1), zext_nat h2 (A.live_lt h5.1), h3, h4, h5⟩

/-- `CertAt` after the prologue, at the entry's state. -/
theorem CertAt.entry {x : AArgsR A CertA} {t s s' : MachineData} (hr : s.regs = t.regs) (hdf : s'.df = false)
    (hsi : t.regs.rsi.toBitVec = slotAddr x.S x.a.i)
    (hsb : SbRegs A x.σ x.a.s t.regs.rdx.toBitVec t.regs.rcx.toBitVec) (hlo : A.LoOK x.g x.lo)
    (hrsp : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hbx : s'.regs.rbx = s.regs.rsi)
    (hbp : s'.regs.rbp.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec))
    (h13 : s'.regs.r13.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)) :
    CertAt A x t x.σ x.g s' := by
  refine ⟨?_, by rw [h14, hr], by rw [h15, hr], hdf, by rw [hbx, hr]; exact hsi, ?_, rfl, A.grows_refl _ _, hlo, rfl⟩
  · rw [hrsp, hr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · rw [hbp, h13, hr]; exact hsb.zext

/-- **A call from the frame**: `wpS_callA` with the entry's give-ups. -/
theorem cert_call {α β α' β' : Type} {ι : Type} {C : Cuts ι} {n : Nat} {sig0 : ASigR A α' β'}
    {m0 : AArgsR A α' → Except Exit (β' × DS A.C)} {x : AArgsR A α'} {R : SepProp} {ra0 : Int64} {t : MachineData}
    {sig : ASigR A α β} {m : AArgsR A α → Except Exit (β × DS A.C)} {e : Int64}
    (hc : (amCR A sig m).Meets 0 e) {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {s : MachineData} {P : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    (a : α) {σ : DS A.C} {g : A.G} (F : SepProp)
    (hmem : P ⊢ ACellsR A x.S x.B x.d σ g ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ (F ∗ R))
    (hst : CertStk x.lo t s.regs.rsp.toBitVec) (hdf : s.df = false)
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (h14t : t.regs.r14.toBitVec = x.S) (h15t : t.regs.r15.toBitVec = x.B)
    (hregs : sig.regs ⟨x.S, x.B, x.d, σ, g, x.lo, a⟩ (callEntry s 0).noMem) (hlo : A.LoOK g x.lo)
    (hneed : sig.need ≤ 32) (hacc : A.Acc x.S x.B ∧ DeclRd x.S x.d)
    (hret : ∀ (s' : MachineData) (v : β) (σ' : DS A.C) (g' : A.G),
      m ⟨x.S, x.B, x.d, σ, g, x.lo, a⟩ = .ok (v, σ') →
      sig.res v σ' (afterCall s s').noMem → A.Grows σ g σ' g' →
      wpS rest Q (fun a' s'' => X86WP.Runs a' s'' (C.Tgt ((amCR A sig0 m0).Outcome 0 x R ra0 t) n)) (afterCall s s')
        (Satisfies (ACellsR A x.S x.B x.d σ' g' ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗
          (F ∗ R)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun a' s'' => X86WP.Runs a' s'' (C.Tgt ((amCR A sig0 m0).Outcome 0 x R ra0 t) n)) s (Satisfies P) := by
  refine wpS_callA A hc htgt ⟨x.S, x.B, x.d, σ, g, x.lo, a⟩ (F ∗ R) hmem hst.al hdf (by rw [h14]; exact h14t)
    (by rw [h15]; exact h15t) hregs hlo ?_ hacc hst.area ?_ ?_
  · have := hst.room
    show x.lo.toNat + (sig.need + 8) ≤ _
    lia
  · intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 ⟨rfl, rfl, rfl, rfl⟩, by xdrop hm'⟩))
  · intro s' v σ' g' h1 h2 h3 _
    exact hret s' v σ' g' h1 h2 h3

/-- **The return**: from the state after the epilogue. -/
theorem cert_ret {α β : Type} {sig : ASigR A α β} {m : AArgsR A α → Except Exit (β × DS A.C)} {x : AArgsR A α}
    {R : SepProp} {ra : Int64} {t st : MachineData} {sp : BitVec 64} {v : β} {σ' : DS A.C} {g' : A.G}
    (hsp : sp + 40#64 = t.regs.rsp.toBitVec) (hroom : x.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = sp + 48#64) (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t st)
    (hm : m x = .ok (v, σ')) (hres : sig.res v σ' st.noMem) (hg : A.Grows x.σ x.g σ' g')
    (hmem : st.dmem ⊨ ACellsR A x.S x.B x.d σ' g' ∗ memRegion x.lo (sp.toNat - x.lo.toNat) ∗
      ((CertFr ra t sp ∗ memRegion sp 8) ∗ R)) :
    (amCR A sig m).Outcome 0 x R ra t ⟨st, ra⟩ := by
  have e : sp = t.regs.rsp.toBitVec - 40#64 := by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine amC_retR A (v := v) (σ' := σ') (g' := g') ?_ hdf hsaved ⟨rfl, rfl, rfl, rfl⟩ hm hres hg ?_
  · rw [hrsp, e]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · rw [cert_split x.lo _ hroom, ← e]
    refine Satisfies.mono ?_ hmem
    unfold CertFr
    have e1 : sp + 40#64 = t.regs.rsp.toBitVec := hsp
    have e2 : sp + 32#64 = t.regs.rsp.toBitVec - 8#64 := by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e3 : sp + 24#64 = t.regs.rsp.toBitVec - 16#64 := by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e4 : sp + 16#64 = t.regs.rsp.toBitVec - 24#64 := by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e5 : sp + 8#64 = t.regs.rsp.toBitVec - 32#64 := by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e1, e2, e3, e4, e5]
    refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left
      (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _))))))))) (Entails.of_eq ?_)
    ac_rfl

/-! ## A term of a statement -/

omit [XHost] in
/-- **A term of a statement whose handle the store has**: the substitution applied to that handle. -/
theorem st_hit {C : CoreI} (hL : DivModPin.CoreLaws C) {c : C.CS} {s : Sb} {T : Expr} {h : Handle}
    (hw : (C.store c).WF2) (hd : (C.store c).decodeE h = some T) : stHF2 C s T c = sbHF2 C s h c := by
  unfold stHF2
  rw [wm_bind_ok (DivModPinModel.exprH_hit hL hw.toWF hd)]

/-- **The statement's record through the arms' cells**: its words `hs`, what they are in the state, and their loads. -/
theorem cert_words {T : Tables2} (hP : PinsCIR A T) {S B : BitVec 64} {d : DeclImg} {σ : DS A.C} {g : A.G}
    {lo : BitVec 64} (hlo : A.LoOK g lo) (hH : VHeldR A S B σ g) (hA : A.Acc S B) {i : Nat} {q : CStmt}
    (hq : StmtG i q) :
    ∃ w : Nat → BitVec 32, (w 0).toNat = q.tys.length ∧ (w 1).toNat = q.d ∧
      ((stOR A σ).decodeE (w 2).toNat = some q.concl ∧ LiveER A σ (w 2).toNat) ∧
      (∀ j (hj : j < q.tys.length), (stOR A σ).decodeE (w (4 + j)).toNat = some q.tys[j] ∧
        LiveER A σ (w (4 + j)).toNat) ∧
      (stOR A σ).WF2 ∧ RdOK (slotAddr S i) 64 ∧
      ∀ (P R : SepProp) (j : Nat) (a : BitVec 64), j < 16 → a = slotAddr S i + BitVec.ofNat 64 (4 * j) →
        (P ⊢ ACellsR A S B d σ g ∗ R) → MemRd (Satisfies P) a .W32 (w j) := by
  obtain ⟨hs, hp, hacc, hrd⟩ := slots_rd hP hlo hH
  have hw := wf_of_held hP hlo hH
  have hc := stmtW_c hp (ctx_of_held hP hlo hH) hq
  refine ⟨fun j => hs.getD (i + j) 0#32, stmtW_n hp hq, stmtW_d hp hq, ⟨hc, live_of_dec hP hw hc⟩, fun j hj => ?_, hw,
    hacc hA i 16 hq.1, fun P R j a hj ha hPA => ?_⟩
  · have ht := stmtW_t hp (ctx_of_held hP hlo hH) hq hj
    rw [Nat.add_assoc] at ht
    exact ⟨ht, live_of_dec hP hw ht⟩
  · have h1 : P ⊢ A.V S B σ g ∗ (DeclCells S d ∗ R) :=
      entails_trans hPA (entails_trans (sepConj_mono_left (acells_v S B d σ g)) (Entails.of_eq (sepConj_assoc _ _ _)))
    have h2 := hrd P _ (i + j) (by have := hq.1; lia) h1
    have e : slotAddr S (i + j) = a := by
      rw [ha]; unfold slotAddr
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      congr 2; lia
    rwa [e] at h2

/-- **The statement's record under a WP judgement**: `cert_words` at the current memory. -/
theorem wpS_words {T : Tables2} (hP : PinsCIR A T) {S B : BitVec 64} {d : DeclImg} {σ : DS A.C} {g : A.G}
    {lo : BitVec 64} (hlo : A.LoOK g lo) (hA : A.Acc S B) {i : Nat} {q : CStmt} (hq : StmtG i q) {p : Program}
    {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P R : SepProp}
    (hPA : P ⊢ ACellsR A S B d σ g ∗ R)
    (k : ∀ w : Nat → BitVec 32, (w 0).toNat = q.tys.length → (w 1).toNat = q.d →
      ((stOR A σ).decodeE (w 2).toNat = some q.concl ∧ LiveER A σ (w 2).toNat) →
      (∀ j (hj : j < q.tys.length), (stOR A σ).decodeE (w (4 + j)).toNat = some q.tys[j] ∧
        LiveER A σ (w (4 + j)).toNat) →
      (stOR A σ).WF2 → RdOK (slotAddr S i) 64 →
      (∀ (j : Nat) (a : BitVec 64), j < 16 → a = slotAddr S i + BitVec.ofNat 64 (4 * j) →
        MemRd (Satisfies P) a .W32 (w j)) → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := by
  refine ConLecheX86.Prove.F9.PinsC.wpS_held (V := A.V S B σ g) (entails_trans hPA
    (entails_trans (sepConj_mono_left (acells_v _ _ _ _ _)) (Entails.of_eq (sepConj_assoc _ _ _)))) (fun hH => ?_)
  obtain ⟨w, h0, h1, h2, h3, h4, h5, h6⟩ := cert_words (d := d) hP hlo hH hA hq
  exact k w h0 h1 h2 h3 h4 h5 (fun j a hj ha => h6 P R j a hj ha hPA)

omit [XHost] in
/-- A handle's u32 cell, from the register it was stored from. -/
theorem lo32 {r : BitVec 64} {n : Nat} (h : r.toNat = n) : BitVec.setWidth 32 r = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h]

omit [XHost] in
/-- A handle's u32 cell, loaded into a register. -/
theorem zext_lo {n : Nat} (h : n < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 n)).toNat = n := by
  rw [zext_w, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

omit [XHost] in
/-- The compare of the loop's index with the number of binders. -/
theorem ult_nat {r : BitVec 64} {w : BitVec 32} (hr : r.toNat < 2 ^ 32) :
    (BitVec.setWidth 32 r).ult w = decide (r.toNat < w.toNat) := by
  simp only [BitVec.ult, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hr]

omit [XHost] in
/-- The next index after `addl $1`. -/
theorem inc_nat {r : BitVec 64} {n : Nat} (hr : r.toNat < n) (hn : n ≤ 8) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r + 1#32)).toNat = r.toNat + 1 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; lia

/-! ## The answers of the checks -/

omit [XHost] in
/-- `testl %eax, %eax` found a nonzero answer. -/
theorem resZ_true {τ : Type} {b : Bool} {σ : τ} {s : MachineData} (h : resZ b σ s)
    (hz : (BitVec.setWidth 32 s.regs.rax.toBitVec == 0#32) = false) : b = true :=
  h.1 (by simpa using hz)

omit [XHost] in
/-- `testl %eax, %eax` found zero. -/
theorem resZ_false {τ : Type} {b : Bool} {σ : τ} {s : MachineData} (h : resZ b σ s)
    (hz : BitVec.setWidth 32 s.regs.rax.toBitVec = 0#32) : b = false := by
  cases b with
  | false => rfl
  | true => exact absurd hz (h.2 rfl)

omit [XHost] in
/-- The answer 0 is `false`. -/
theorem resZ_zero {τ : Type} {σ : τ} {s : MachineData} (h : s.regs.rax.toBitVec = 0#64) : resZ false σ s := by
  unfold resZ
  rw [h]
  exact ⟨fun h1 => absurd rfl h1, fun h1 => by cases h1⟩

end

end ConLecheX86.F2.Prove.F9.Sg
