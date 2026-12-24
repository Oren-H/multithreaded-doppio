import ConLecheX86.Prove.F9.PinsC.DmGuardsBase
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (stack_split frame32 wpS_open1 giveUpAt_of)
open ConLecheX86.Prove.F9 (words32RO_splitB)

namespace ConLecheX86.Prove.F9.PinsC.DmCertGuard

open ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.DmBase

/-! ## The code -/

def b0 : Program := ⸨prog|
dm_cert_guard:
  pushq %rbx
  pushq %r12
  pushq %r13
  movq %rsi, %rbx
  callq pin_term_guard
  testl %eax, %eax
  je dm_cert_guard__no
  xorl %r12d, %r12d⸩

def b1 : Program := ⸨prog|
dm_cert_guard__loop:
  cmpl (%rbx), %r12d
  jae dm_cert_guard__eq
  movl 4(%rbx,%r12,4), %edi
  callq consts_resolve
  testl %eax, %eax
  je dm_cert_guard__no
  addl $1, %r12d
  jmp dm_cert_guard__loop⸩

def b2 : Program := ⸨prog|
dm_cert_guard__eq:
  movl 12(%rbx), %edi
  callq consts_resolve
  jmp dm_cert_guard__out⸩

def b3 : Program := ⸨prog|
dm_cert_guard__no:
  xorl %eax, %eax⸩

def b4 : Program := ⸨prog|
dm_cert_guard__out:
  popq %r13
  popq %r12
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

/-! ## The model -/

theorem dcHyps_length (a : DCArgs) (hl : a.hy.length = 2) (hn : a.nh ≤ 2) : (dcHyps a).length = a.nh := by
  simp only [dcHyps, List.length_map, List.length_take, hl] <;> omega

theorem dcHyps_getD (a : DCArgs) {i : Nat} (hi : i < (dcHyps a).length) :
    (dcHyps a).getD i 0 = (a.hy.getD i 0#32).toNat := by
  have hi' : i < a.hy.length := by simp only [dcHyps, List.length_map, List.length_take] at hi; omega
  have hi'' : i < a.nh := by simp only [dcHyps, List.length_map, List.length_take] at hi; omega
  simp only [dcHyps, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, hi'', ite_true,
    List.getElem?_eq_getElem hi', Option.map_some, Option.getD_some]

theorem ult32 {w : BitVec 64} {n : Nat} (hw : w.toNat < 2 ^ 32) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 32 w).ult (BitVec.ofNat 32 n) = decide (w.toNat < n) := by
  simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hn]

theorem dcHyps_mem (a : DCArgs) {i : Nat} (hi : i < (dcHyps a).length) : (a.hy.getD i 0#32).toNat ∈ dcHyps a := by
  rw [← dcHyps_getD a hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem addr_swap (a j : BitVec 64) : a + 4#64 + j * 4#64 = a + j * 4#64 + 4#64 := by
  rw [BitVec.add_assoc, BitVec.add_comm (4#64), ← BitVec.add_assoc]

theorem add44 (a : BitVec 64) : a + 4#64 + 4#64 = a + 8#64 := by
  rw [BitVec.add_assoc]; rfl

/-! ## The machine side -/

variable [XHost]

end ConLecheX86.Prove.F9.PinsC.DmCertGuard
