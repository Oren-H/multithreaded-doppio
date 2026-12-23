import ConLecheX86Text.Version14
import ConLecheX86.Prove.F1.ApplyB
import ConLecheX86.Prove.F1.PaBVar
import ConLecheX86.Prove.Store.Tables
import ConLecheX86.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.GenMakersVC
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply

namespace ConLecheX86.Prove.F1.PaNStr

def b0 : Program := ⸨prog|
pa_nstr:
  movq 1048(%r14), %rax
  cmpq %rax, %rdi
  jne cl_decline
  cmpq 1072(%r14), %rdi
  jae cl_decline
  cmpq %rax, %rsi
  jae cl_reject
  pushq %rbx
  movq 1024(%r14), %rax
  movl (%rax,%rsi,4), %ebx
  movq %rdx, %rdi
  movq %rcx, %rsi
  callq st_intern_str
  movl %ebx, %edi
  movl %eax, %esi
  callq st_mk_nstr
  popq %rbx
  movq 1048(%r14), %rcx
  movq 1024(%r14), %rdx
  movl %eax, (%rdx,%rcx,4)
  addq $1, %rcx
  movq %rcx, 1048(%r14)
  retq⸩

def code : Program := b0

def regs : NameRec → MachineData → Prop
  | .str q x, t => t.regs.rsi.toBitVec.toNat = q ∧ t.regs.rcx.toBitVec.toNat = (((utf8Bytes x).map UInt8.toBitVec)).length
  | _, _ => False

variable [XHost]

/-- The caller's buffer: the string's bytes at `rdx`. -/
def buf : NameRec → MachineData → SepProp
  | .str _ x, t => t.regs.rdx.toBitVec ↦ᵣ ((utf8Bytes x).map UInt8.toBitVec)
  | _, _ => emp

/-- The buffer's access fact: its bytes are readable. -/
def bufAcc : NameRec → MachineData → Prop
  | .str _ x, t => RdOK t.regs.rdx.toBitVec (((utf8Bytes x).map UInt8.toBitVec)).length
  | _, _ => True

inductive Cut | entry

omit [XHost] in
theorem regs_str {r : NameRec} {t : MachineData} (h : regs r t) : ∃ q xs, r = .str q xs := by
  cases r <;> simp only [regs] at h
  exact ⟨_, _, rfl⟩

end ConLecheX86.Prove.F1.PaNStr
