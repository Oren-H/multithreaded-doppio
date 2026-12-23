import ConLecheX86Text.Version14
import ConLecheX86.Prove.F1.PaBVar

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply

namespace ConLecheX86.Prove.F1.PaLet

def b0 : Program := ⸨prog|
pa_let:
  movq 1064(%r14), %rax
  cmpq %rax, %rdi
  jne cl_decline
  cmpq 1072(%r14), %rdi
  jae cl_decline
  cmpq %rax, %rdx
  jae cl_reject
  cmpq %rax, %rcx
  jae cl_reject
  cmpq %rax, %r8
  jae cl_reject
  movq 1040(%r14), %r9
  movl (%r9,%rdx,4), %edi
  movl (%r9,%rcx,4), %esi
  movl (%r9,%r8,4), %edx
  subq $8, %rsp
  callq st_mk_let
  addq $8, %rsp
  movq 1064(%r14), %rcx
  movq 1040(%r14), %rdx
  movl %eax, (%rdx,%rcx,4)
  addq $1, %rcx
  movq %rcx, 1064(%r14)
  retq⸩

def code : Program := b0

def regs : ExprRec → MachineData → Prop
  | .letE _ ty vl bd _, t => t.regs.rdx.toBitVec.toNat = ty ∧ t.regs.rcx.toBitVec.toNat = vl ∧
      t.regs.r8.toBitVec.toNat = bd
  | _, _ => False

variable [XHost]

inductive Cut | entry

omit [XHost] in
theorem regs_letE {r : ExprRec} {t : MachineData} (h : regs r t) : ∃ n ty vl bd nd, r = .letE n ty vl bd nd := by
  cases r <;> simp only [regs] at h
  exact ⟨_, _, _, _, _, rfl⟩

end ConLecheX86.Prove.F1.PaLet
