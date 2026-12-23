import ConLecheX86Text.Version14
import ConLecheX86.Prove.F1.PaBVar

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply

namespace ConLecheX86.Prove.F1.PaProj

def b0 : Program := ⸨prog|
pa_proj:
  movq 1064(%r14), %rax
  cmpq %rax, %rdi
  jne cl_decline
  cmpq 1072(%r14), %rdi
  jae cl_decline
  movq %rdx, %r8
  shrq $32, %r8
  jne cl_decline
  cmpq 1048(%r14), %rsi
  jae cl_reject
  cmpq %rax, %rcx
  jae cl_reject
  movq 1024(%r14), %r8
  movl (%r8,%rsi,4), %edi
  movq %rdx, %rsi
  movq 1040(%r14), %r8
  movl (%r8,%rcx,4), %edx
  subq $8, %rsp
  callq st_mk_proj
  addq $8, %rsp
  movq 1064(%r14), %rcx
  movq 1040(%r14), %rdx
  movl %eax, (%rdx,%rcx,4)
  addq $1, %rcx
  movq %rcx, 1064(%r14)
  retq⸩

def code : Program := b0

def regs : ExprRec → MachineData → Prop
  | .proj tn ix sv, t => t.regs.rsi.toBitVec.toNat = tn ∧ t.regs.rdx.toBitVec.toNat = ix ∧
      t.regs.rcx.toBitVec.toNat = sv
  | _, _ => False

/-- A cell of a map read at a register's index, as the handle it holds. -/
theorem cell_at {a : Array Handle} {m : MapImg} {n cap : Nat} (h : MapOK a m n cap) (hcap : cap ≤ 2 ^ 32)
    {r : BitVec 64} {j : Nat} (hr : r.toNat = j) (hj : j < a.size) :
    (BitVec.setWidth 64 (m.cells.getD ((r * 4#64).toNat / 4) 0#32)).toNat = a[j] := by
  have hs := h.size
  have hle := h.le
  have i1 : (r * 4#64).toNat / 4 = j := by
    rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; omega
  rw [i1, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (m.cells.getD j 0#32).isLt; omega)]
  exact h.cell j hj

variable [XHost]

inductive Cut | entry

omit [XHost] in
theorem regs_proj {r : ExprRec} {t : MachineData} (h : regs r t) : ∃ tn ix sv, r = .proj tn ix sv := by
  cases r <;> simp only [regs] at h
  exact ⟨_, _, _, rfl⟩

end ConLecheX86.Prove.F1.PaProj
