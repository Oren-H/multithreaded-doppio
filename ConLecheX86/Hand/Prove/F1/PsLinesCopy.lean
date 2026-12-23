import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F1.PfNatRun
import ConLecheX86.Prove.F1.PsNatRun
import ConLecheX86.Prove.F1.PsNatVal
import ConLecheX86.Prove.F1.SwarBsr
import ConLecheX86.Prove.F1.PsLinesFast
import ConLecheX86.Prove.F1.PsLinesBytes

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Swar
open ConLecheX86.Prove.F1.PsLines (Win win_cmp bytesU_drop)
open ConLecheX86.Prove.F1.PsNat (NatRes dist parse_pos parse_negzero val_lt val_succ digits_le_lf isD_of_ult
  not_isD_of_ult digit_val step_val not_isDigit_of entry_n)
open ConLecheX86.Prove.F1.PfNat (NilRes nilAddr low8_eq_minus_iff)

namespace ConLecheX86.Hand.Prove.F1.PsLinesCopy

/-! ## The code, over the label names -/

/-- The label names of one copy. -/
structure CLabs where
  zero : String
  nodigit : String
  long : String
  l8 : String
  body : String
  test : String
  none : String
  ret : String
  sep : String

/-- A jump target at a label. -/
def jl (l : String) : RelRegOrMem := .rel (.sub (.label l) .after_current_instruction)

/-- The head: the first eight bytes at `rdi` read and tested; one to seven digits are folded into `rax`, with
`rdx` at their end. -/
def headT (ℓ : CLabs) : Program := ⸨prog|
  movq (%rdi), %rax
  movabsq $3472328296227680304, %rcx
  xorq %rcx, %rax
  movabsq $8536140394893047414, %rdx
  addq %rax, %rdx
  orq %rax, %rdx
  movabsq $-9187201950435737472, %rcx
  andq %rcx, %rdx
  je ❰ℓ.long❱
  bswapq %rdx
  bsrq %rdx, %rcx
  xorl $63, %ecx
  je ❰ℓ.nodigit❱
  testb %al, %al
  je ❰ℓ.zero❱
  movl %ecx, %edx
  shrl $3, %edx
  addq %rdi, %rdx
  negl %ecx
  shlq %cl, %rax
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax⸩

/-! ### The ends of the `ℓ.long` block: the caller's separator test and save -/

/-! ## What holds along the copy -/

/-- The registers the copy does not write (it writes `rax`, `rcx`, `rdx` and the flags). -/
def Fr (s s' : MachineData) : Prop :=
  s'.regs.rbx = s.regs.rbx ∧ s'.regs.rsp = s.regs.rsp ∧ s'.regs.rbp = s.regs.rbp ∧ s'.regs.rsi = s.regs.rsi ∧
    s'.regs.rdi = s.regs.rdi ∧ s'.regs.r8 = s.regs.r8 ∧ s'.regs.r9 = s.regs.r9 ∧ s'.regs.r10 = s.regs.r10 ∧
    s'.regs.r11 = s.regs.r11 ∧ s'.regs.r12 = s.regs.r12 ∧ s'.regs.r13 = s.regs.r13 ∧ s'.regs.r14 = s.regs.r14 ∧
    s'.regs.r15 = s.regs.r15 ∧ s'.df = s.df ∧ s'.zmms = s.zmms

/-- `Fr` of two states whose fields are the same terms. -/
macro "fr_rfl" : tactic =>
  `(tactic| exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

variable [XHost]

/-- At `ℓ.zero`. -/
def ZeroP (A : LineArgs) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec = A.p ∧ LineInv A.L ∧ X86WP.RdOK A.p A.L.length ∧
    ∃ h8 : 8 ≤ A.L.length, A.L[0]'(by omega) = 0x30#8 ∧
    ∃ n, ∃ hn : n < 8, 1 ≤ n ∧ (∀ i (hi : i < n), IsD (A.L[i]'(by omega))) ∧ ¬ IsD (A.L[n]'(by omega)) ∧
      (BitVec.setWidth 32 s.regs.rcx.toBitVec).toNat = 8 * n

/-- At `ℓ.nodigit`. -/
def NoDigP (A : LineArgs) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec = A.p ∧ LineInv A.L ∧ X86WP.RdOK A.p A.L.length ∧
    ∃ h8 : 8 ≤ A.L.length, s.regs.rax.toBitVec = xw A.L ∧ ¬ IsD (A.L[0]'(by omega))

/-- At `ℓ.long`. -/
def LongP (A : LineArgs) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec = A.p ∧ LineInv A.L ∧ X86WP.RdOK A.p A.L.length ∧
    ∃ h8 : 8 ≤ A.L.length, s.regs.rax.toBitVec = xw A.L ∧ ∀ i (hi : i < 8), IsD (A.L[i]'(by omega))

/-! ## The cut table of the second part -/

/-! ## The regions of the second part -/

/-! ## The region of `ℓ.long`, for the separator `,"name":` and the save to `r8` -/

/-! ## The region of `ℓ.long`, for the separator `,"type":` and the save to `r9` -/

/-! ## The region of `ℓ.long`, for the separator `},"i` and the save to `r9` -/

/-! ## The region of `ℓ.long`, for the separator `},"i` and the save to `r10` -/

/-! ## The region of `ℓ.long`, for the separator `}}`, with no save -/

/-! ## The runs of the second part -/

/-! ## The head -/

end ConLecheX86.Hand.Prove.F1.PsLinesCopy
