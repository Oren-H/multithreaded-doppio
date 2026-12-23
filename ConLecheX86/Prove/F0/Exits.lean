import X86WP.Loop.Tactic
import X86WP.Heap.Extra
import Kraken.X64.Parser
import ConLecheX86Text.F0Exits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.Exit

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

def rejectCode : Program := ⸨prog|
cl_reject:
  movl $1, %eax
  movq 8(%r14), %rbx
  movq 16(%r14), %rbp
  movq 24(%r14), %r12
  movq 32(%r14), %r13
  movq 48(%r14), %r15
  movq 0(%r14), %rsp
  movq 40(%r14), %r14
  retq⸩

def declineCode : Program := ⸨prog|
cl_decline:
  movl $2, %eax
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
  movl $3, %eax
  movq 8(%r14), %rbx
  movq 16(%r14), %rbp
  movq 24(%r14), %r12
  movq 32(%r14), %r13
  movq 48(%r14), %r15
  movq 0(%r14), %rsp
  movq 40(%r14), %r14
  retq⸩

/-- The hand-written blocks are the reader's reading of the pinned text. -/
theorem reject_eq_text : rejectCode = ConLecheX86.Text.F0Exits.fn.cl_reject := by rfl
theorem decline_eq_text : declineCode = ConLecheX86.Text.F0Exits.fn.cl_decline := by rfl
theorem exhausted_eq_text : exhaustedCode = ConLecheX86.Text.F0Exits.fn.cl_exhausted := by rfl

/-! ## What an exit reads and what it gives back -/

/-- The seven words of the state block an exit reads: `S+0` the caller's `rsp` at the entry (the address of the
return cell), `S+8 .. S+48` the caller's `rbx rbp r12 r13 r14 r15`. -/
structure Saved where
  ersp : BitVec 64
  rbx : BitVec 64
  rbp : BitVec 64
  r12 : BitVec 64
  r13 : BitVec 64
  r14 : BitVec 64
  r15 : BitVec 64

/-- The cells of the seven saved words at the state block `S`. -/
def ExitCells (S : BitVec 64) (w : Saved) : SepProp :=
  (S ↦₆₄ w.ersp) ∗ ((S + 8#64) ↦₆₄ w.rbx) ∗ ((S + 16#64) ↦₆₄ w.rbp) ∗ ((S + 24#64) ↦₆₄ w.r12) ∗
    ((S + 32#64) ↦₆₄ w.r13) ∗ ((S + 40#64) ↦₆₄ w.r14) ∗ ((S + 48#64) ↦₆₄ w.r15)

/-- The registers at the end of an exit entered in `s0`: the answer `v`, `rsp` one word above the return cell,
the six saved registers, the direction flag and the kept state as at the exit. -/
def ExitRegs (v : BitVec 64) (w : Saved) (s0 st : MachineData) : Prop :=
  st.regs.rax.toBitVec = v ∧ st.regs.rsp.toBitVec = w.ersp + 8#64 ∧
  st.regs.rbx.toBitVec = w.rbx ∧ st.regs.rbp.toBitVec = w.rbp ∧ st.regs.r12.toBitVec = w.r12 ∧
  st.regs.r13.toBitVec = w.r13 ∧ st.regs.r14.toBitVec = w.r14 ∧ st.regs.r15.toBitVec = w.r15 ∧
  st.df = s0.df ∧ Kept s0 st

/-- Where every run of an exit entered in `s0` ends: at the return address `ra` read from the return cell, with
`ExitRegs` and the memory as it was (`ExitCells S w ∗ (w.ersp ↦₆₄ ra) ∗ F`). -/
def ExitPost (v S : BitVec 64) (w : Saved) (ra : BitVec 64) (F : SepProp) (s0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = Int64.ofBitVec ra ∧ ExitRegs v w s0 st.data ∧ st.data.dmem ⊨ ExitCells S w ∗ (w.ersp ↦₆₄ ra) ∗ F

variable [XHost]

/-! ## The proof: one cut at the exit's label, the nine instructions stepped to the `retq` -/

inductive Cut | entry

/-- The cut table of an exit at the label `l`, entered in `s0`. -/
def cuts (l : String) (S : BitVec 64) (w : Saved) (ra : BitVec 64) (F : SepProp) (s0 : MachineData) : Cuts Cut where
  lab _ := l
  pre _ s := s.regs.r14.toBitVec = S ∧ s.df = s0.df ∧ Kept s0 s ∧ RdOK S 56 ∧ RdOK w.ersp 8
  mem _ _ m := m ⊨ ExitCells S w ∗ (w.ersp ↦₆₄ ra) ∗ F
  meas _ _ := 0

theorem r_reject {k : Nat} (hk : XInfixAt rejectCode k) (S : BitVec 64) (w : Saved)
    (ra : BitVec 64) (F : SepProp) (s0 : MachineData) :
    (cuts "cl_reject" S w ra F s0).Region (ExitPost 1#64 S w ra F s0) .entry := by
  xenter hk
  obtain ⟨h14, hdf, hkept, hrS, hrR⟩ := hpre
  subst h14
  unfold ExitPost
  unfold ExitCells at hmem ⊢
  xrun hk
  xend
  exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdf, hkept⟩, hm⟩

theorem r_decline {k : Nat} (hk : XInfixAt declineCode k) (S : BitVec 64) (w : Saved)
    (ra : BitVec 64) (F : SepProp) (s0 : MachineData) :
    (cuts "cl_decline" S w ra F s0).Region (ExitPost 2#64 S w ra F s0) .entry := by
  xenter hk
  obtain ⟨h14, hdf, hkept, hrS, hrR⟩ := hpre
  subst h14
  unfold ExitPost
  unfold ExitCells at hmem ⊢
  xrun hk
  xend
  exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdf, hkept⟩, hm⟩

theorem r_exhausted {k : Nat} (hk : XInfixAt exhaustedCode k) (S : BitVec 64) (w : Saved)
    (ra : BitVec 64) (F : SepProp) (s0 : MachineData) :
    (cuts "cl_exhausted" S w ra F s0).Region (ExitPost 3#64 S w ra F s0) .entry := by
  xenter hk
  obtain ⟨h14, hdf, hkept, hrS, hrR⟩ := hpre
  subst h14
  unfold ExitPost
  unfold ExitCells at hmem ⊢
  xrun hk
  xend
  exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdf, hkept⟩, hm⟩

omit [XHost] in
theorem kept_refl (s : MachineData) : Kept s s := ⟨rfl, rfl, rfl, rfl⟩

/-! ## The run lemmas (on the reader's text) -/

/-- **`cl_reject`**: every run from the label with `r14 = S` and the saved words, the return cell and any frame in
memory returns to `ra` with `rax = 1` and the saved registers (`ExitPost`). -/
theorem reject_runs {k : Nat} (hk : XInfixAt ConLecheX86.Text.F0Exits.fn.cl_reject k)
    {s : MachineData} {S : BitVec 64} {w : Saved} {ra : BitVec 64} {F : SepProp}
    (h14 : s.regs.r14.toBitVec = S) (hrS : RdOK S 56) (hrR : RdOK w.ersp 8)
    (hm : s.dmem ⊨ ExitCells S w ∗ (w.ersp ↦₆₄ ra) ∗ F) :
    Runs (Kraken.Labels.label! "cl_reject") s (ExitPost 1#64 S w ra F s) :=
  (cuts "cl_reject" S w ra F s).runs_label (fun .entry => r_reject (reject_eq_text ▸ hk) S w ra F s)
    .entry rfl ⟨h14, rfl, kept_refl s, hrS, hrR⟩ hm

/-- **`cl_decline`**: as `reject_runs`, with `rax = 2`. -/
theorem decline_runs {k : Nat} (hk : XInfixAt ConLecheX86.Text.F0Exits.fn.cl_decline k)
    {s : MachineData} {S : BitVec 64} {w : Saved} {ra : BitVec 64} {F : SepProp}
    (h14 : s.regs.r14.toBitVec = S) (hrS : RdOK S 56) (hrR : RdOK w.ersp 8)
    (hm : s.dmem ⊨ ExitCells S w ∗ (w.ersp ↦₆₄ ra) ∗ F) :
    Runs (Kraken.Labels.label! "cl_decline") s (ExitPost 2#64 S w ra F s) :=
  (cuts "cl_decline" S w ra F s).runs_label (fun .entry => r_decline (decline_eq_text ▸ hk) S w ra F s)
    .entry rfl ⟨h14, rfl, kept_refl s, hrS, hrR⟩ hm

/-- **`cl_exhausted`**: as `reject_runs`, with `rax = 3`. -/
theorem exhausted_runs {k : Nat} (hk : XInfixAt ConLecheX86.Text.F0Exits.fn.cl_exhausted k)
    {s : MachineData} {S : BitVec 64} {w : Saved} {ra : BitVec 64} {F : SepProp}
    (h14 : s.regs.r14.toBitVec = S) (hrS : RdOK S 56) (hrR : RdOK w.ersp 8)
    (hm : s.dmem ⊨ ExitCells S w ∗ (w.ersp ↦₆₄ ra) ∗ F) :
    Runs (Kraken.Labels.label! "cl_exhausted") s (ExitPost 3#64 S w ra F s) :=
  (cuts "cl_exhausted" S w ra F s).runs_label (fun .entry => r_exhausted (exhausted_eq_text ▸ hk) S w ra F s)
    .entry rfl ⟨h14, rfl, kept_refl s, hrS, hrR⟩ hm

/-! ## From an exit's end to the System V return of `cl_check`'s call -/

/-- The saved words are those of the entry state `t` of the call (what `cl_check`'s prologue stores). -/
def Saved.Of (w : Saved) (t : MachineData) : Prop :=
  w.ersp = t.regs.rsp.toBitVec ∧ w.rbx = t.regs.rbx.toBitVec ∧ w.rbp = t.regs.rbp.toBitVec ∧
  w.r12 = t.regs.r12.toBitVec ∧ w.r13 = t.regs.r13.toBitVec ∧ w.r14 = t.regs.r14.toBitVec ∧
  w.r15 = t.regs.r15.toBitVec

omit [XHost] in
theorem u64_eq {a b : UInt64} (h : a.toBitVec = b.toBitVec) : a = b := UInt64.toBitVec_inj.mp h

omit [XHost] in
/-- **The end of an exit is the return of the call `t`** (Kraken's `SysV.Ret` with no stack room, the kept state):
for every `Q` that the saved words and the frame entail. -/
theorem ExitPost.ret {v S : BitVec 64} {w : Saved} {ra : BitVec 64} {F : SepProp} {s0 t : MachineData}
    {st : MachineState} (h : ExitPost v S w ra F s0 st) (hw : w.Of t) (hdf : s0.df = false) (hkept : Kept t s0)
    {Q : SepProp} (hQ : ExitCells S w ∗ F ⊢ Q) :
    st.pc = Int64.ofBitVec ra ∧
      Kraken.X64.SysV.Ret 0 (SepProp.Satisfies Q) (Int64.ofBitVec ra) t st.data ∧
      Kept t st.data ∧ st.data.regs.rax.toBitVec = v := by
  obtain ⟨hpc, ⟨hax, hsp, hbx, hbp, h12, h13, h14, h15, hdf', hk'⟩, hm⟩ := h
  obtain ⟨wsp, wbx, wbp, w12, w13, w14, w15⟩ := hw
  refine ⟨hpc, ⟨?_, hdf' ▸ hdf, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, hax⟩
  · rw [hsp, wsp]; rfl
  · exact u64_eq (hbx.trans wbx)
  · exact u64_eq (hbp.trans wbp)
  · exact u64_eq (h12.trans w12)
  · exact u64_eq (h13.trans w13)
  · exact u64_eq (h14.trans w14)
  · exact u64_eq (h15.trans w15)
  · apply sysv_ret_mem (by omega)
    rw [memRegion_zero, emp_sepConj]
    rw [wsp] at hm
    refine SepProp.Satisfies.mono ?_ hm
    rw [sepConj_left_comm]
    exact sepConj_mono (pointsTo64_memRegion _ _) hQ
  · obtain ⟨a1, a2, a3, a4⟩ := hkept
    obtain ⟨b1, b2, b3, b4⟩ := hk'
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4⟩

end ConLecheX86.Prove.Exit
