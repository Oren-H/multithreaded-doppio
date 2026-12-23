import ConLecheX86.Prove.F1.ApplyBI
import ConLecheX86.Prove.F1.PaBVar
import ConLecheX86.Prove.Store.Tables
import ConLecheX86.Prove.Store.GenMakersVC
import ConLecheX86Text.Pa1
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply

namespace ConLecheX86.Prove.F1.PaStrVal

def b0 : Program := ⸨prog|
pa_strval:
  movq 1064(%r14), %rax
  cmpq %rax, %rdi
  jne cl_decline
  cmpq 1072(%r14), %rdi
  jae cl_decline
  movq %rsi, %rdi
  movq %rdx, %rsi
  subq $8, %rsp
  callq st_intern_str
  movl %eax, %edi
  callq st_mk_strlit
  addq $8, %rsp
  movq 1064(%r14), %rcx
  movq 1040(%r14), %rdx
  movl %eax, (%rdx,%rcx,4)
  addq $1, %rcx
  movq %rcx, 1064(%r14)
  retq⸩

def code : Program := b0

def regs : ExprRec → MachineData → Prop
  | .strVal x, t => t.regs.rdx.toBitVec.toNat = ((utf8Bytes x).map UInt8.toBitVec).length
  | _, _ => False

variable [XHost]

/-- The caller's cells: the string's bytes at `rsi` and the word `S_LIT_RES`. -/
def buf (lr : BitVec 64) : ExprRec → MachineData → SepProp
  | .strVal x, t => (t.regs.rsi.toBitVec ↦ᵣ ((utf8Bytes x).map UInt8.toBitVec)) ∗ LitCell t.regs.r14.toBitVec lr
  | _, _ => emp

/-- The bytes are readable. -/
def bufAcc : ExprRec → MachineData → Prop
  | .strVal x, t => RdOK t.regs.rsi.toBitVec ((utf8Bytes x).map UInt8.toBitVec).length
  | _, _ => True

inductive Cut | entry

omit [XHost] in
theorem regs_strVal {r : ExprRec} {t : MachineData} (h : regs r t) : ∃ xs, r = .strVal xs := by
  cases r <;> simp only [regs] at h
  exact ⟨_, rfl⟩

end ConLecheX86.Prove.F1.PaStrVal
