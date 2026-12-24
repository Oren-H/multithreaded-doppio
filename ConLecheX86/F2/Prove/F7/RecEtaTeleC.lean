import ConLecheX86.F2.Prove.F7.CtxCall1
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.M3c.Defeq
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7.RecEtaTele
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.RecEtaTele

open_if_ns ConLecheX86.F2.Prove.F7
/-- `rec_eta_tele:` (47 instructions). -/
def b0 : Program := ⸨prog|
rec_eta_tele:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movl %edi, %ebx
  movl %esi, %ebp
  movq %rdx, %r12
  movq %rcx, %r13
  testq %r12, %r12
  je rec_eta_tele__base
  movl %ebp, %edi
  movq %r13, %rsi
  callq whnf
  cmpb $7, (%r15,%rax,4)
  jne rec_eta_tele__none
  movl %eax, %ebp
  movq %r13, %rdi
  movl 4(%r15,%rbp,4), %esi
  xorl %edx, %edx
  callq ctx_open
  movq %rax, 0(%rsp)
  movl 8(%r15,%rbp,4), %edi
  movl %eax, %esi
  xorl %edx, %edx
  callq inst1_m
  movq %rax, 8(%rsp)
  movl %ebx, %edi
  movl 0(%rsp), %esi
  callq st_mk_app
  movl %eax, %edi
  movl 8(%rsp), %esi
  leaq -1(%r12), %rdx
  leaq 1(%r13), %rcx
  callq rec_eta_tele
  testq %rax, %rax
  je rec_eta_tele__ret
  movl %eax, %edi
  movq %r13, %rsi
  movl $1, %edx
  callq ctx_close
  movl 4(%r15,%rbp,4), %edi
  movl %eax, %esi
  callq st_mk_lam
  jmp rec_eta_tele__ret⸩

/-- `rec_eta_tele__base:` (18 instructions). -/
def b1 : Program := ⸨prog|
rec_eta_tele__base:
  movl %ebx, %edi
  movq %r13, %rsi
  callq iota_rec_at
  testq %rax, %rax
  je rec_eta_tele__ret
  movl %eax, %ebx
  movl %eax, %edi
  xorl %esi, %esi
  movq %r13, %rdx
  callq infer
  movl %eax, %edi
  movl %ebp, %esi
  movq %r13, %rdx
  callq defeq
  testl %eax, %eax
  je rec_eta_tele__none
  movl %ebx, %eax
  jmp rec_eta_tele__ret⸩

/-- `rec_eta_tele__none:` (1 instructions). -/
def b2 : Program := ⸨prog|
rec_eta_tele__none:
  xorl %eax, %eax⸩

/-- `rec_eta_tele__ret:` (6 instructions). -/
def b3 : Program := ⸨prog|
rec_eta_tele__ret:
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3

/-- The arguments of `rec_eta_tele`: the head `f`, the type `T`, the count `n`, the depth `d`. -/
structure TeleA where
  f : Handle
  T : Handle
  n : Nat
  d : Nat

/-- The entry registers: `rdi = f`, `rsi = T` (zero-extended handles), `rdx = n`, `rcx = d` (u64), both handles
live expression nodes. -/
def TeleA.regs (σ : RState) (x : TeleA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.f ∧ t.regs.rsi.toBitVec.toNat = x.T ∧ t.regs.rdx.toBitVec.toNat = x.n ∧
    t.regs.rcx.toBitVec.toNat = x.d ∧ LiveE σ.store x.f ∧ LiveE σ.store x.T

variable (V : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

def recEtaTeleC (r : Nat) : Contract (KArgs V TeleA) :=
  rmC V { regs := TeleA.regs, res := resOH }
    (fun x fe e => recEtaTeleHF2 e (K fe r e) fe x.n x.d x.f x.T) r

def iotaRecAtC (r : Nat) : Contract (KArgs V HD) :=
  rmC V { regs := HD.regs, res := resOH } (fun x fe e => iotaRecAtHF2 fe e (K fe r e) x.d x.i) r

end ConLecheX86.F2.Prove.F7.RecEtaTele
