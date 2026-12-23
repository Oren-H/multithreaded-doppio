import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import Kraken.X64.Parser
import ConLecheX86.Prove.Walk.WrapLemmas
import AsmRead
import ConLecheX86Text.InstRev3

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.Walk.Wrap

open ConLecheX86.Prove.Walk

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

def b0 : Program := ⸨prog|
walk_wrap:
  movq 928(%r14), %rax
  movl $16, %r11d
  imulq $1048576, %r11, %r11
  xorl %r10d, %r10d⸩

def b1 : Program := ⸨prog|
walk_wrap__loop:
  movl $0, 8(%rax,%r10)
  addq $16, %r10
  cmpq %r11, %r10
  jne walk_wrap__loop
  movl $1, 532(%r14)
  movl $1, %eax
  retq⸩

def code : Program := b0 ++ b1

theorem code_eq_text3 : code = ConLecheX86.Text.InstRev3.fn.walk_wrap := by rfl

/-! ## The contract -/

/-- The ghost values of a call: the walk area's words, its address, the generation at the entry. -/
structure WrapArgs where
  area : List (BitVec 64)
  A : BitVec 64
  gen : BitVec 32

variable [XHost]

/-- The contract of `walk_wrap` (no argument register; `r14` = the state block `S`). -/
def wrapC : Contract WrapArgs where
  pre x t := (x.A ↦₆₄* x.area) ∗ ((t.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗
    ((t.regs.r14.toBitVec + 928#64) ↦₆₄ x.A)
  args x _ := x.area.length = aWords ∧ x.A.toNat + 8 * aWords ≤ 2 ^ 64
  acc x t := WrOK x.A (8 * aWords) ∧ WrOK (t.regs.r14.toBitVec + 532#64) 4 ∧
    RdOK (t.regs.r14.toBitVec + 928#64) 8
  post x t _ := (x.A ↦₆₄* clearStamps x.area) ∗ ((t.regs.r14.toBitVec + 532#64) ↦₃₂ 1#32) ∗
    ((t.regs.r14.toBitVec + 928#64) ↦₆₄ x.A)
  res _ t s := s.regs.rax.toBitVec = 1#64 ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
    s.regs.rdx = t.regs.rdx ∧ s.regs.rcx = t.regs.rcx ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9

theorem wrapC_pre (x : WrapArgs) (t : MachineData) :
    wrapC.pre x t.noMem = ((x.A ↦₆₄* x.area) ∗ ((t.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗
      ((t.regs.r14.toBitVec + 928#64) ↦₆₄ x.A)) := rfl

/-! ## The cut table -/

inductive Cut | entry | loop (i : Nat)

def ArgsKept (t s : MachineData) : Prop :=
  s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.rcx = t.regs.rcx ∧
    s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9

/-- What holds at the loop head with `i` iterations done. -/
def LoopRegs (x : WrapArgs) (t : MachineData) (i : Nat) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ ArgsKept t s ∧
  x.area.length = aWords ∧ s.regs.rax.toBitVec = x.A ∧ s.regs.r11.toBitVec = 16777216#64 ∧
  s.regs.r10.toBitVec.toNat = 16 * i ∧ i < 2 ^ 20 ∧
  WrOK s.regs.rax.toBitVec (8 * aWords) ∧ WrOK (s.regs.r14.toBitVec + 532#64) 4 ∧
  RdOK s.regs.rsp.toBitVec 8

def cuts (x : WrapArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "walk_wrap" | .loop _ => "walk_wrap__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        ArgsKept t s ∧ wrapC.args x s ∧ wrapC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .loop i => fun s => LoopRegs x t i s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (wrapC.pre x t.noMem ∗ R))
    | .loop i => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((s.regs.rax.toBitVec ↦₆₄* clearPrefix i x.area) ∗ ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗
          ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.A)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 21
    | .loop i => fun _ => 2 ^ 20 - i

/-- A return of `walk_wrap`: what the contract's outcome asks, from the registers and the memory. -/
theorem wrap_ret {x : WrapArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : wrapC.res x t.noMem st.noMem)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((x.A ↦₆₄* clearStamps x.area) ∗ ((t.regs.r14.toBitVec + 532#64) ↦₃₂ 1#32) ∗
        ((t.regs.r14.toBitVec + 928#64) ↦₆₄ x.A)) ∗ R)) :
    wrapC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  simp only [wrapC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono ?_ hm
  exact SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : WrapArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (wrapC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hargk, ⟨hlen, hA⟩, ⟨hwA, hwG, hrB⟩, hrS⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [wrapC_pre, ← h14]
  xrun hk
  xcut (.loop 0)
  · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hargk, hlen, rfl, rfl, rfl, by decide, hwA, hwG, hrS⟩
  · rw [clearPrefix_zero]
    xsep hm

theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : WrapArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (i : Nat) :
    (cuts x R ra t).Region (wrapC.Outcome 0 x R ra t) (.loop i) := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hargk, hlen, hrax, hr11, hr10, hi, hwA, hwG, hrS⟩ := hpre
  have hlen' : (clearPrefix i x.area).length = 2097152 := by rw [length_clearPrefix, hlen]; rfl
  have hwA' : WrOK s.regs.rax.toBitVec 16777216 := hwA
  have hj : (s.regs.r10.toBitVec.toNat + 8) / 8 = 2 * i + 1 := by omega
  have ho : (s.regs.r10.toBitVec.toNat + 8) % 8 = 0 := by omega
  have h11 : s.regs.r11.toBitVec.toNat = 16777216 := by rw [hr11]; rfl
  have hadd : (s.regs.r10.toBitVec + 16#64).toNat = 16 * (i + 1) := by
    rw [BitVec.toNat_add, hr10]; simp only [BitVec.toNat_ofNat]; omega
  have hstep : clearPrefix (i + 1) x.area = (clearPrefix i x.area).set (2 * i + 1)
      (putW ((clearPrefix i x.area).getD (2 * i + 1) 0#64) 0 .W32 0#32) :=
    clearPrefix_succ i x.area (by rw [hlen]; simp only [aWords, kWords]; omega)
  xrun hk
  ·
    have hne : (s.regs.r10.toBitVec + 16#64 == s.regs.r11.toBitVec) = false := by assumption
    have hne' : (s.regs.r10.toBitVec + 16#64).toNat ≠ s.regs.r11.toBitVec.toNat := by
      intro e; have := BitVec.eq_of_toNat_eq e; simp [this] at hne
    xcut (.loop (i + 1))
    · exact ⟨hsp, hsaved, hdf, hkept, hargk, hlen, hrax, hr11, hadd, by omega, hwA, hwG, hrS⟩
    · rw [hj, ho, ← hstep] at hm
      xsep hm
    · omega
  ·
    have heq : s.regs.r10.toBitVec + 16#64 = s.regs.r11.toBitVec := by assumption
    have hn : i + 1 = 2 ^ 20 := by
      have := congrArg BitVec.toNat heq; rw [hadd, h11] at this; omega
    xend
    rw [hj, ho, ← hstep, hn, clearPrefix_full _ _ (by rw [hlen]; exact Nat.le_refl _), hrax] at hm
    obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
    obtain ⟨hdi, hsi, hdx, hcx, hr8, hr9⟩ := hargk
    refine wrap_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ⟨rfl, hdi, hsi, hdx, hcx, hr8, hr9⟩ ?_
    show m ⊨ _
    rw [hsp, h14] at hm
    xsep hm

/-- **`walk_wrap` meets its contract** on every host that holds its code, at every placement `k`: the composition
of the two regions. -/
theorem wrap_meets_code {k : Nat} (hk : XInfixAt code k) :
    wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop i => r_loop hk x R ra t i)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      hargs, hacc, hstk.ret (by decide)⟩ hmem

/-- **`walk_wrap` meets `wrapC` wherever its own file's code is placed**. -/
theorem walk_wrap_meets_fn {k : Nat} (hk : XInfixAt ConLecheX86.Text.InstRev3.fn.walk_wrap k) :
    wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap") :=
  wrap_meets_code (code_eq_text3 ▸ hk)

end ConLecheX86.Prove.Walk.Wrap
