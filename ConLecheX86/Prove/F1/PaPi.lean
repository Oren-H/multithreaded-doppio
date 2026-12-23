import ConLecheX86Text.Version14
import ConLecheX86.Prove.F1.Apply
import ConLecheX86.Prove.Store.MakerC
import ConLecheX86.Prove.Store.Tables
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply

namespace ConLecheX86.Prove.F1.PaPi

def b0 : Program := ⸨prog|
pa_pi:
  movq 1064(%r14), %rax
  cmpq %rax, %rdi
  jne cl_decline
  cmpq 1072(%r14), %rdi
  jae cl_decline
  cmpq %rax, %rcx
  jae cl_reject
  cmpq %rax, %r8
  jae cl_reject
  movq 1040(%r14), %rdx
  movl (%rdx,%rcx,4), %edi
  movl (%rdx,%r8,4), %esi
  subq $8, %rsp
  callq st_mk_pi
  addq $8, %rsp
  movq 1064(%r14), %rcx
  movq 1040(%r14), %rdx
  movl %eax, (%rdx,%rcx,4)
  addq $1, %rcx
  movq %rcx, 1064(%r14)
  retq⸩

def code : Program := b0

def regs : ExprRec → MachineData → Prop
  | .forallE _ _ f a, t => t.regs.rcx.toBitVec.toNat = f ∧ t.regs.r8.toBitVec.toNat = a
  | _, _ => False

variable [XHost]

inductive Cut | entry

/-- The applier's grant of `dg + 16` bytes below its entry `rsp` `r`: the pad word, the call's return slot, the
callee's grant. -/
theorem grant_pad_call (r : BitVec 64) (dg : Nat) (hd : dg + 16 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dg + 16)) (dg + 16) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 16#64 - BitVec.ofNat 64 dg) dg) := by
  rw [memRegion_split_top (n := 8) (by omega) hd, show dg + 16 - 8 = dg + 8 by omega]
  have ha : r - BitVec.ofNat 64 (dg + 16) = (r - 8#64) - BitVec.ofNat 64 (dg + 8) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; bv_omega
  rw [ha, memRegion_split_top (r := r - 8#64) (n := 8) (by omega) (by omega), show dg + 8 - 8 = dg by omega]
  have hb : r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 := by bv_omega
  have hc : r - 8#64 - BitVec.ofNat 64 (dg + 8) = r - 16#64 - BitVec.ofNat 64 dg := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; bv_omega
  rw [hb, hc]

omit [XHost] in
theorem regs_app {r : ExprRec} {t : MachineData} (h : regs r t) : ∃ n bi f a, r = .forallE n bi f a := by
  cases r <;> simp only [regs] at h
  exact ⟨_, _, _, _, rfl⟩

end ConLecheX86.Prove.F1.PaPi
