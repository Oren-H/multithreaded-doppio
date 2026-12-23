import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.RecEtaTeleC
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.Env.Contracts
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.RecEtaCert
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

open_if_ns ConLecheX86.F2.Prove.F7

/-- The checks: `ioNeutralH a` and `recEtaPartialH fe b` (reads, `spine_len` and `env_find`). -/
def b0 : Program := ⸨prog|
rec_eta_cert:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movl %edi, %ebx
    movl %esi, %ebp
    movq %rdx, %r12
    callq spine_len
    movzbl (%r15,%rdx,4), %ecx
    cmpl $6, %ecx
    je rec_eta_cert__no
    cmpl $8, %ecx
    je rec_eta_cert__no
    cmpl $1, %ecx
    je rec_eta_cert__no
    movl %ebp, %edi
    callq spine_len
    cmpb $4, (%r15,%rdx,4)
    jne rec_eta_cert__no
    movq %rax, %r13
    movl 8(%r15,%rdx,4), %edi
    callq env_find
    testq %rax, %rax
    je rec_eta_cert__no
    cmpb $6, 0(%rax)
    jne rec_eta_cert__no
    movl 24(%rax), %ecx
    cmpq %rcx, %r13
    ja rec_eta_cert__no
    subq %r13, %rcx
    addq $1, %rcx
    movq %rcx, %r13
    testl $256, 0(%rax)
    jne rec_eta_cert__go
    cmpl $1, 32(%rax)
    jne rec_eta_cert__no
    movl 36(%rax), %ecx
    leaq (%rdx,%rcx,8), %rcx
    movl 0(%rcx), %edi
    callq env_find
    testq %rax, %rax
    je rec_eta_cert__no
    cmpb $5, 0(%rax)
    jne rec_eta_cert__no
    movl 20(%rax), %edi
    callq env_find
    testq %rax, %rax
    je rec_eta_cert__no
    cmpb $4, 0(%rax)
    jne rec_eta_cert__no
    testl $65536, 0(%rax)
    je rec_eta_cert__no⸩

/-- The certificate: `inferIO`, `rec_eta_tele`, `defeq`. -/
def b1 : Program := ⸨prog|
rec_eta_cert__go:
    movl %ebp, %edi
    movl $1, %esi
    movq %r12, %rdx
    callq infer
    movl %ebp, %edi
    movl %eax, %esi
    movq %r13, %rdx
    movq %r12, %rcx
    callq rec_eta_tele
    testq %rax, %rax
    je rec_eta_cert__no
    movl %ebx, %edi
    movl %eax, %esi
    movq %r12, %rdx
    callq defeq
    jmp rec_eta_cert__ret⸩

def b2 : Program := ⸨prog|
rec_eta_cert__no:
    xorl %eax, %eax⸩

def b3 : Program := ⸨prog|
rec_eta_cert__ret:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

abbrev recEtaCertC (n : Nat) : Contract (KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) :=
  armC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K recEtaCertHF2 n

end ConLecheX86.F2.Prove.F7.RecEtaCert
