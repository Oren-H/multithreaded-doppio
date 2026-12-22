import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.Hand.Prove.F7.CvHit
import Kraken.X64.Parser
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.UnfoldDefC
import ConLecheX86.F2.Prove.F7.UnfoldCode2
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Store.Tables2

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.UnfoldDef
open_if_ns ConLecheX86.Prove.F7.UnfoldDef
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.UnfoldDef

open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

/-- `unfold_def:` (34 instructions). -/
def b0 : Program := ⸨prog|
unfold_def:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movl %edi, %ebx
  callq spine_len
  cmpb $4, (%r15,%rdx,4)
  jne unfold_def__none
  movq %rax, %r12
  movl %edx, %ebp
  movl 8(%r15,%rdx,4), %edi
  callq env_find
  testq %rax, %rax
  je unfold_def__none
  cmpb $2, 0(%rax)
  jne unfold_def__none
  movl 12(%r15,%rbp,4), %ecx
  movl 12(%rax), %esi
  movl (%rdx,%rsi,8), %esi
  cmpq %rsi, 8(%r15,%rcx,4)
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

/-- `unfold_def__none:` (1 instructions). -/
def b2 : Program := ⸨prog|
unfold_def__none:
  xorl %eax, %eax⸩

/-- `unfold_def__ret:` (6 instructions). -/
def b3 : Program := ⸨prog|
unfold_def__ret:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- The blocks of the file: `unfold_def`'s, then `unfold_whnf_c`'s. -/
def code : Program := ConLecheX86.F2.Prove.F7.UnfoldCode.codeUD ++ ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.codeUA ++
  ConLecheX86.F2.Prove.F7.UnfoldCode.codeUWC
/-- The text is the pinned one. -/
theorem code_eq_text : code = ConLecheX86.Text.Version9.fn.unfold_def :=
  ConLecheX86.F2.Prove.F7.UnfoldCode.code_eq_text.symm

/-! ## `mk_app_n` in the knot form -/

variable [XHost]

/-- **`mk_app_n(rdi f, rsi buf, rdx 0, rcx n)`** in the knot form: `rax` = M3a's `Red.mkAppN f args` (con-leche
`Expr.mkAppN`: the applications interned left to right). -/
def mkAppNK (V : KView) (nd : Nat) : Contract (KArgs V ConLecheX86.Prove.F7.UnfoldDef.AppNA) :=
  rmC V { regs := ConLecheX86.Prove.F7.UnfoldDef.AppNA.regs, res := resH, xcells := ConLecheX86.Prove.F7.UnfoldDef.AppNA.xcells, xacc := ConLecheX86.Prove.F7.UnfoldDef.AppNA.xacc, need := nd }
    (fun x _ _ => Red.mkAppNF2 x.f x.args) fuelTop

variable (W : KView)

/-- **What is to be proved**: at every placement of the code, for every stack need
`nd ≤ 65536` of `st_mk_app` and every `nu ≥ 128`, `unfold_def` meets `udC (KView.withEnv W) nu` whenever its callees
meet theirs, `st_mk_app`'s makers keep the view's tables and the view has the T9 law. -/
def Statement : Prop :=
  ∀ {k : Nat}, XInfixAt code k → ∀ (nd nu : Nat), nd ≤ 65536 → 128 ≤ nu →
    F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len") →
    F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find") →
    (F2.Prove.F5c.constValAtK (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0 (Kraken.Labels.label! "const_val_at") →
    ConLecheX86.Prove.Store.TablesKeep2 (ConLecheX86.F2.Prove.F7.KView.withEnv W).T →
    F2.Prove.Store.MkApp.mkAppC2.Meets nd (Kraken.Labels.label! "st_mk_app") →
    ConLecheX86.Hand.Prove.F7.CvHit.CvT9 W →
    (Whnf.udC (ConLecheX86.F2.Prove.F7.KView.withEnv W) nu).Meets 0 (Kraken.Labels.label! "unfold_def")

end ConLecheX86.F2.Prove.F7.UnfoldDef
