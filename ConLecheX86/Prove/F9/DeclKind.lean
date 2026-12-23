import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.Prove.F9.DeclIface
import ConLecheX86Text.F9Decl2

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)

namespace ConLecheX86.Prove.F9.Decl.Kind

/-! ## The code -/

def code : Program := ⸨prog|
decl_kind:
  movl %edi, %eax
  shlq $5, %rax
  addq 1080(%r14), %rax
  movzbl (%rax), %eax
  cmpl $3, %eax
  je check_thm_val
  cmpl $2, %eax
  je check_defn_val
  cmpl $6, %eax
  je ib_check_ind_decl
  cmpl $1, %eax
  je check_axiom
  cmpl $4, %eax
  je check_opaque_val
  cmpl $5, %eax
  je check_quot
  jmp cl_exhausted⸩

inductive Cut | entry

variable [XHost] (I : Iface)

omit [XHost] in
theorem tag_of_byte {w a b : BitVec 64} {c : Nat} (hc : c < 256)
    (h : BitVec.setWidth 32 (BitVec.setWidth 8 (w >>> (8 * (a + b - (b + a)).toNat))) = BitVec.ofNat 32 c) :
    w.toNat % 256 = c := by
  have e : a + b - (b + a) = 0#64 := by rw [BitVec.add_comm, BitVec.sub_self]
  rw [e, BitVec.toNat_zero, Nat.mul_zero, BitVec.ushiftRight_zero] at h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  omega

/-- The posts of two kind contracts agree on two states with the same stack pointer. -/
theorem post_eq {tg tg' : Option Nat} {x : KArgs I} {s t : MachineData} (h : s.regs.rsp = t.regs.rsp) :
    (kindC I tg).post x s.noMem = (kindC I tg').post x t.noMem := by
  funext v; simp only [kindC, StackCells, MachineData.noMem]; rw [h]

theorem code_eq_text : code = ConLecheX86.Text.F9Decl2.fn.decl_kind := by rfl

end ConLecheX86.Prove.F9.Decl.Kind
