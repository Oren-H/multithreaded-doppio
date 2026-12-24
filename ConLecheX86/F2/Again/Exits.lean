import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Isa.OutKeep

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Again

def leaveCode : Program := ⸨prog|
cl_leave:
  movl $3, %eax
  movq 8(%r14), %rbx
  movq 16(%r14), %rbp
  movq 24(%r14), %r12
  movq 32(%r14), %r13
  movq 48(%r14), %r15
  movq 0(%r14), %rsp
  movq 40(%r14), %r14
  retq⸩

def exhaustedCode : Program := ⸨prog|
cl_exhausted:
  cmpq $0, 57741312(%r14)
  jne cl_again
  jmp cl_leave⸩

variable [XHost]

theorem r_leave {k : Nat} (hk : XInfixAt leaveCode k) (S : BitVec 64) (w : Saved) (ra : BitVec 64) (F : SepProp) (s0 : MachineData) :
    (cuts "cl_leave" S w ra F s0).Region (ExitPost 3#64 S w ra F s0) .entry := by
  xenter hk
  obtain ⟨h14, hdf, hkept, hrS, hrR⟩ := hpre
  subst h14
  unfold ExitPost
  unfold ExitCells at hmem ⊢
  xrun hk
  xend
  exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdf, hkept⟩, hm⟩

/-- **`cl_leave`**: every run from the label with `r14 = S` and the saved words, the return cell and any frame in memory returns to `ra` with `rax = 3` and the saved registers. -/
theorem leave_runs {k : Nat} (hk : XInfixAt leaveCode k) {s s0 : MachineData} {S : BitVec 64} {w : Saved} {ra : BitVec 64} {F : SepProp}
    (h14 : s.regs.r14.toBitVec = S) (hdf : s.df = s0.df) (hrS : RdOK S 56) (hrR : RdOK w.ersp 8) (hm : s.dmem ⊨ ExitCells S w ∗ (w.ersp ↦₆₄ ra) ∗ F) :
    Runs (Kraken.Labels.label! "cl_leave") s (ExitPost 3#64 S w ra F s0) :=
  (cuts "cl_leave" S w ra F s0).runs_label (fun .entry => r_leave hk S w ra F s0) .entry rfl ⟨h14, hdf, Kept.intro, hrS, hrR⟩ hm

/-- The flag's cell, at the state block `S`. -/
abbrev Flag (S v : BitVec 64) : SepProp := (S + 57741312#64) ↦₆₄ v

theorem r_off {k kl : Nat} (hk : XInfixAt exhaustedCode k) (hl : XInfixAt leaveCode kl) (S : BitVec 64) (w : Saved) (ra : BitVec 64) (F : SepProp) (s0 : MachineData)
    (hf : RdOK (S + 57741312#64) 8) :
    (cuts "cl_exhausted" S w ra (Flag S 0#64 ∗ F) s0).Region (ExitPost 3#64 S w ra (Flag S 0#64 ∗ F) s0) .entry := by
  xenter hk
  obtain ⟨h14, hdf, hkept, hrS, hrR⟩ := hpre
  subst h14
  xrun hk
  intro m hm
  exact (leave_runs (s := { s with status := Flags.sub 0#64 0#64, dmem := m }) hl rfl hdf hrS hrR hm).mono fun st hp => Or.inl hp

/-- **`cl_exhausted` with the word 0**: as `leave_runs`. -/
theorem exhausted_off {k kl : Nat} (hk : XInfixAt exhaustedCode k) (hl : XInfixAt leaveCode kl) {s : MachineData} {S : BitVec 64} {w : Saved} {ra : BitVec 64} {F : SepProp}
    (h14 : s.regs.r14.toBitVec = S) (hrS : RdOK S 56) (hf : RdOK (S + 57741312#64) 8) (hrR : RdOK w.ersp 8) (hm : s.dmem ⊨ ExitCells S w ∗ (w.ersp ↦₆₄ ra) ∗ (Flag S 0#64 ∗ F)) :
    Runs (Kraken.Labels.label! "cl_exhausted") s (ExitPost 3#64 S w ra (Flag S 0#64 ∗ F) s) :=
  (cuts "cl_exhausted" S w ra (Flag S 0#64 ∗ F) s).runs_label (fun .entry => r_off hk hl S w ra F s hf) .entry rfl ⟨h14, rfl, Kept.intro, hrS, hrR⟩ hm

/-- The run stands at `cl_again`; the registers, the direction flag and the memory are those of `s0`. -/
def AtAgain (s0 : MachineData) (st : MachineState) : Prop :=
  st.pc = Kraken.Labels.label! "cl_again" ∧ st.data.regs = s0.regs ∧ st.data.df = s0.df ∧ st.data.dmem = s0.dmem

/-- The cut of `exhausted_on`. -/
def onCuts (S v : BitVec 64) (s0 : MachineData) : Cuts Cut where
  lab _ := "cl_exhausted"
  pre _ s := s.regs = s0.regs ∧ s.df = s0.df ∧ s.regs.r14.toBitVec = S ∧ RdOK (S + 57741312#64) 8 ∧ v ≠ 0#64
  mem _ _ m := m ⊨ Flag S v ∗ anyHeap
  meas _ _ := 0

theorem r_on {k : Nat} (hk : XInfixAt exhaustedCode k) (S v : BitVec 64) (s0 : MachineData) :
    (onCuts S v s0).Region (fun st => st.pc = Kraken.Labels.label! "cl_again" ∧ st.data.regs = s0.regs ∧ st.data.df = s0.df) .entry := by
  xenter hk
  obtain ⟨hr, hdf, h14, hf, hv⟩ := hpre
  subst h14
  xrun hk
  intro m hm
  exact Runs.done (Or.inl ⟨rfl, hr, hdf⟩)

theorem on_runs {k : Nat} (hk : XInfixAt exhaustedCode k) {s : MachineData} {S v : BitVec 64} (h14 : s.regs.r14.toBitVec = S) (hf : RdOK (S + 57741312#64) 8) (hv : v ≠ 0#64)
    (hm : s.dmem ⊨ Flag S v ∗ anyHeap) :
    Runs (Kraken.Labels.label! "cl_exhausted") s (fun st => st.pc = Kraken.Labels.label! "cl_again" ∧ st.data.regs = s.regs ∧ st.data.df = s.df) :=
  (onCuts S v s).runs_label (fun .entry => r_on hk S v s) .entry rfl ⟨rfl, rfl, h14, hf, hv⟩ hm

theorem exhausted_on (h : XHost) {k : Nat} (hk : @XInfixAt h exhaustedCode k) {s : MachineData} {S v : BitVec 64} (h14 : s.regs.r14.toBitVec = S)
    (hf : @RdOK h (S + 57741312#64) 8) (hv : v ≠ 0#64) (hm : s.dmem ⊨ Flag S v ∗ anyHeap) :
    @Runs h (Kraken.Labels.label! "cl_exhausted") s (AtAgain s) := by
  refine ConLecheX86.Isa.OutKeep.eventually_widen h (fun _ => False) ?_
  have H := @on_runs (h.narrow fun _ => False) k hk s S v h14 hf hv hm
  refine eventually_weaken _ _ _ _ (fun st hst => ?_) (@ConLecheX86.Isa.OutKeep.eventually_sameOut (h.narrow fun _ => False) _ _ H)
  refine ⟨hst.1.1, hst.1.2.1, hst.1.2.2, ?_⟩
  exact Std.ExtHashMap.ext_getElem? fun a => hst.2 a fun hw => hw.2

/-- **From any give-up with the word 0 the exits run**: `GiveUpAt.runs` over the text that asks. -/
theorem runs_off {kr kd ke kl : Nat} (hkr : XInfixAt rejectCode kr) (hkd : XInfixAt declineCode kd) (hke : XInfixAt exhaustedCode ke) (hkl : XInfixAt leaveCode kl)
    {t s : MachineData} {a : Int64} {S : BitVec 64} {w : Saved} {ra : BitVec 64} {F : SepProp} (h : GiveUpAt t a s) (hS : t.regs.r14.toBitVec = S) (hrS : RdOK S 56)
    (hf : RdOK (S + 57741312#64) 8) (hrR : RdOK w.ersp 8) (hm : s.dmem ⊨ ExitCells S w ∗ (w.ersp ↦₆₄ ra) ∗ (Flag S 0#64 ∗ F)) :
    Runs a s (fun st => ∃ v : BitVec 64, (v = 1#64 ∨ v = 2#64 ∨ v = 3#64) ∧ ExitPost v S w ra (Flag S 0#64 ∗ F) s st) := by
  obtain ⟨hg, h14, -, -, -⟩ := h
  have h14' : s.regs.r14.toBitVec = S := by rw [h14]; exact hS
  rcases hg with rfl | rfl | rfl
  · exact ((cuts "cl_decline" S w ra (Flag S 0#64 ∗ F) s).runs_label (fun .entry => r_decline hkd S w ra _ s) .entry rfl ⟨h14', rfl, kept_refl s, hrS, hrR⟩ hm).mono
      fun st hp => ⟨2#64, Or.inr (Or.inl rfl), hp⟩
  · exact ((cuts "cl_reject" S w ra (Flag S 0#64 ∗ F) s).runs_label (fun .entry => r_reject hkr S w ra _ s) .entry rfl ⟨h14', rfl, kept_refl s, hrS, hrR⟩ hm).mono
      fun st hp => ⟨1#64, Or.inl rfl, hp⟩
  · exact (exhausted_off hke hkl h14' hrS hf hrR hm).mono fun st hp => ⟨3#64, Or.inr (Or.inr rfl), hp⟩

structure ExitsAt where
  kr : Nat
  kd : Nat
  ke : Nat
  kl : Nat
  hr : XInfixAt rejectCode kr
  hd : XInfixAt declineCode kd
  he : XInfixAt exhaustedCode ke
  hl : XInfixAt leaveCode kl

end ConLecheX86.F2.Again
