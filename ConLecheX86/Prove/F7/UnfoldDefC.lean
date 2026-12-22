import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.Prove.F7.EnvKView
import ConLecheX86.Prove.F5.SpineC
import ConLecheX86.Prove.Env.Contracts
import ConLecheX86.Prove.F5c.ConstAtC
import Kraken.X64.Parser

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F7.UnfoldDef

open ConLecheX86.Prove.F7

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

def b0 : Program := ⸨prog|
unfold_def:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movl %edi, %ebx
    callq spine_len
    cmpb $4, (%r15,%rdx,8)
    jne unfold_def__none
    movq %rax, %r12
    movl %edx, %ebp
    movl 8(%r15,%rdx,8), %edi
    callq env_find
    testq %rax, %rax
    je unfold_def__none
    cmpb $2, 0(%rax)
    jne unfold_def__none
    movl 12(%r15,%rbp,8), %ecx
    movl 12(%rax), %esi
    movl (%rdx,%rsi,8), %esi
    cmpq %rsi, 8(%r15,%rcx,8)
    jne unfold_def__none
    movl %ebp, %edi
    callq const_val_at
    testq %r12, %r12
    je unfold_def__ret
    movl %eax, %ebp
    leaq 15(,%r12,4), %rcx
    andq $-16, %rcx
    movq %rsp, %r8
    subq 56(%r14), %r8
    jb cl_exhausted
    cmpq %r8, %rcx
    ja cl_exhausted⸩

/-- The buffer: the arguments, the application. -/
def b1 : Program := ⸨prog|
unfold_def__buf:
    subq %rcx, %rsp
    movq %rcx, %r13
    movl %ebx, %edi
    movq %rsp, %rsi
    movq %r12, %rdx
    callq spine_fill
    movl %ebp, %edi
    movq %rsp, %rsi
    xorl %edx, %edx
    movq %r12, %rcx
    callq mk_app_n
    addq %r13, %rsp
    jmp unfold_def__ret⸩

def b2 : Program := ⸨prog|
unfold_def__none:
    xorl %eax, %eax⸩

def b3 : Program := ⸨prog|
unfold_def__ret:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3

/-- The text is the pinned one. -/
theorem code_eq_text : code = ConLecheX86.Text.G7c1.fn.unfold_def := by rfl

/-! ## `mk_app_n` in the knot form -/

/-- `mk_app_n(rdi f, rsi buf, rdx 0, rcx n)`: the head and the argument handles, `n` u32 cells at `buf`. -/
structure AppNA where
  f : Handle
  buf : BitVec 64
  args : List Handle

def AppNA.regs (σ : RState) (x : AppNA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.f ∧ t.regs.rsi.toBitVec = x.buf ∧ t.regs.rdx.toBitVec.toNat = 0 ∧
    t.regs.rcx.toBitVec.toNat = x.args.length ∧ LiveE σ.store x.f ∧ ∀ a ∈ x.args, LiveE σ.store a

/-- The caller's buffer, read only (back unchanged). -/
def AppNA.xcells (x : AppNA) : SepProp :=
  ConLecheX86.Prove.Store.pointsToWords32 x.buf (x.args.map (BitVec.ofNat 32))

def AppNA.xacc [XHost] (x : AppNA) : Prop :=
  RdOK x.buf (4 * x.args.length) ∧ x.buf.toNat + 4 * x.args.length ≤ 2 ^ 64

variable [XHost]

/-- **`mk_app_n(rdi f, rsi buf, rdx 0, rcx n)`** in the knot form: `rax` = M3a's `Red.mkAppN f args` (con-leche
`Expr.mkAppN`: the applications interned left to right). -/
def mkAppNK (V : KView) (nd : Nat) : Contract (KArgs V AppNA) :=
  rmC V { regs := AppNA.regs, res := resH, xcells := AppNA.xcells, xacc := AppNA.xacc, need := nd }
    (fun x _ _ => Red.mkAppN x.f x.args) fuelTop

variable (W : KView)

/-- **What is to be proved**: at every placement of the code, for callee needs
`nd ≤ 65536` and every `nu ≥ 128`, `unfold_def` meets `udC (KView.withEnv W) nu` whenever its callees meet theirs. -/
def Statement : Prop :=
  ∀ {k : Nat}, XInfixAt code k → ∀ (nd nu : Nat), nd ≤ 65536 → 128 ≤ nu →
    ConLecheX86.Prove.F5.Spine.spineLenC.Meets 0 (Kraken.Labels.label! "spine_len") →
    ConLecheX86.Prove.F5.Spine.spineFillC.Meets 0 (Kraken.Labels.label! "spine_fill") →
    ConLecheX86.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find") →
    (ConLecheX86.Prove.F5c.constValAtK (KView.withEnv W)).Meets 0 (Kraken.Labels.label! "const_val_at") →
    (mkAppNK (KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "mk_app_n") →
    (Whnf.udC (KView.withEnv W) nu).Meets 0 (Kraken.Labels.label! "unfold_def")

end ConLecheX86.Prove.F7.UnfoldDef
