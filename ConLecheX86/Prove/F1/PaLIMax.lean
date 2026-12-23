import ConLecheX86Text.Version14
import ConLecheX86.Prove.F1.ApplyLN
import ConLecheX86.Prove.F1.PaBVar
import ConLecheX86.Prove.Store.Tables
import ConLecheX86.Prove.Store.MakersVC
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply

namespace ConLecheX86.Prove.F1.PaLIMax

def b0 : Program := ⸨prog|
pa_limax:
  movq 1056(%r14), %rax
  cmpq %rax, %rdi
  jne cl_decline
  cmpq 1072(%r14), %rdi
  jae cl_decline
  cmpq %rax, %rsi
  jae cl_reject
  cmpq %rax, %rdx
  jae cl_reject
  movq 1032(%r14), %rcx
  movl (%rcx,%rsi,4), %edi
  movl (%rcx,%rdx,4), %esi
  subq $8, %rsp
  callq st_mk_limax
  addq $8, %rsp
  movq 1056(%r14), %rcx
  movq 1032(%r14), %rdx
  movl %eax, (%rdx,%rcx,4)
  addq $1, %rcx
  movq %rcx, 1056(%r14)
  retq⸩

def code : Program := b0

def regs : LevelRec → MachineData → Prop
  | .imax u v, t => t.regs.rsi.toBitVec.toNat = u ∧ t.regs.rdx.toBitVec.toNat = v
  | _, _ => False

variable [XHost]

inductive Cut | entry

omit [XHost] in
theorem regs_imax {r : LevelRec} {t : MachineData} (h : regs r t) : ∃ u v, r = .imax u v := by
  cases r <;> simp only [regs] at h
  exact ⟨_, _, rfl⟩

end ConLecheX86.Prove.F1.PaLIMax
