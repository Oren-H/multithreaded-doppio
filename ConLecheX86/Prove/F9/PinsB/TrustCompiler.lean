import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86.Prove.F9.PinsB.Iface
import ConLecheX86.Prove.F9.PinCrecSpec
import ConLecheX86.Prove.F9.PinCvLink
import ConLecheX86.Prove.F9.PinsB.Forms

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F9.Pin ConLecheX86.Prove.F9.PinCrec
open ConLecheX86.Prove.F9.Decl (giveUpAt_of any_frame any_absorb wpS_open1 exit_tail)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.Prove.F9.PinsB.TrustCompiler

open CrecV

/-! ## The three pin records (kernel evaluation of M6's ghost run of the pinned table) -/

theorem pins_true : cvG gH 1280 = some trueCvA ∧ cvG gH 1312 = some trueIntroCvA ∧
    cvG gH 1344 = some trustCompilerA := by
  decide +kernel

/-! ## The code -/

def b0 : Program := ⸨prog|
trust_compiler_ok:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  movq %rdx, %r12
  movl 8408(%r14), %edi
  leaq 13312(%r14), %rsi
  movl $4, %edx
  xorl %ecx, %ecx
  callq pin_crec_ok
  testl %eax, %eax
  je trust_compiler_ok__no
  movl 8412(%r14), %edi
  leaq 13440(%r14), %rsi
  movl $5, %edx
  xorl %ecx, %ecx
  callq pin_crec_ok
  testl %eax, %eax
  je trust_compiler_ok__no
  movq %rbx, %rdi
  movq %rbp, %rsi
  movq %r12, %rdx
  leaq 13568(%r14), %rcx
  popq %r12
  popq %rbp
  popq %rbx
  jmp pin_cv_ok⸩

def b1 : Program := ⸨prog|
trust_compiler_ok__no:
  xorl %eax, %eax
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1

variable [XHost]

inductive Cut | entry

omit [XHost] in
/-- The frame of three pushes and a return cell, given back to the stack area (as `QuotPreds.frame_close`). -/
theorem frame_close (lo r : BitVec 64) (h : lo.toNat + 32 ≤ r.toNat) (v1 v2 v3 : BitVec 64) :
    ((r - 24#64) ↦₆₄ v1) ∗ ((r - 16#64) ↦₆₄ v2) ∗ ((r - 8#64) ↦₆₄ v3) ∗ memRegion (r - 32#64) 8 ∗
      memRegion lo ((r - 32#64).toNat - lo.toNat) ⊢ memRegion lo (r.toNat - lo.toNat) := by
  rw [stack_split lo r 32 h, region32]
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (pointsTo64_memRegion _ _)))) ?_
  xent

end ConLecheX86.Prove.F9.PinsB.TrustCompiler
