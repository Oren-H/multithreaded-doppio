import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86Text.F2
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Prove.F11.RappsCode
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G2.AbsSorts
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G2.AbsSorts
open_if_ns ConLecheX86.Prove.F11.G2.AbsSorts
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2

open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Leaf
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

def b20 : Program := ⸨prog|
ib_abs_ctor_sorts:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq %rdi, %rbx
  movl %esi, %esi
  movq %rsi, 0(%rsp)
  movq 944(%r14), %rax
  movq %rax, 8(%rsp)
  movq %rdx, %rbp
  movq %r8, %r12
  movq %rcx, %r13⸩

def b12 : Program := ⸨prog|
ib_abs_ctor_sorts__loop:
  testq %r13, %r13
  je ib_abs_ctor_sorts__done
  movq 16(%rbx), %rdi
  movl 0(%r12), %esi
  callq all_lparams_defined
  testl %eax, %eax
  je cl_exhausted
  movl 8(%rbp), %edi
  movl 0(%r12), %esi
  movl 4(%rbx), %edx
  movl 0(%rbx), %eax
  addq %rax, %rdx
  callq ib_open_pis
  testq %rax, %rax
  je cl_exhausted
  movq %rdx, %rdi
  movl 8(%rbp), %esi
  movl 4(%rbx), %edx
  movl 0(%rbx), %eax
  addq %rax, %rdx
  movl 56(%rbx), %ecx
  movq 0(%rsp), %r8
  xorl %r9d, %r9d
  callq ib_field_sorts
  movq 8(%rsp), %rax
  movq %rax, 944(%r14)
  addq $24, %rbp
  addq $16, %r12
  decq %r13
  jmp ib_abs_ctor_sorts__loop⸩

def b22 : Program := ⸨prog|
ib_abs_ctor_sorts__done:
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b20 ++ b12 ++ b22

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_abs_ctor_sorts := by rfl

/-! ## Small facts -/

variable [XHost] in
/-! ## The NCTX view, opened -/

section Nctx

variable [XHost]

end Nctx

/-! ## The model: the groups' walk is the flat walk -/

section Model

variable (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx) (isProp : Bool)

/-- The walk over two concatenations is the walk over the first pair, then over the second, when the first two
lists have the same length. -/
theorem abs_append : ∀ (cs : List (CValH × Nat)) (os : List (List NestFieldKind × Handle))
    (cs' : List (CValH × Nat)) (os' : List (List NestFieldKind × Handle)), cs.length = os.length →
    @checkAbsCtorSortsF2 RState I mode fe ctx isProp (cs ++ cs') (os ++ os') =
      (@checkAbsCtorSortsF2 RState I mode fe ctx isProp cs os >>= fun _ =>
        @checkAbsCtorSortsF2 RState I mode fe ctx isProp cs' os')
  | [], [], cs', os', _ => by
      show _ = (pure () >>= fun _ => _)
      rw [pure_bind]; rfl
  | c :: cs, o :: os, cs', os', h => by
      rw [List.cons_append, List.cons_append, checkAbsCtorSortsF2, checkAbsCtorSortsF2,
        abs_append cs os cs' os' (by simpa using h)]
      simp only [bind_assoc]
      congr 1; funext b
      cases b <;> simp [bind_assoc]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

/-- **The groups' walk is the flat walk** when the group sizes agree. -/
theorem abs_all_flat : ∀ (css : List (List (CValH × Nat))) (oss : List (List (List NestFieldKind × Handle))),
    css.length = oss.length → (∀ i (h1 : i < css.length) (h2 : i < oss.length), css[i].length = oss[i].length) →
    @checkAbsCtorSortsAllF2 RState I mode fe ctx isProp css oss =
      @checkAbsCtorSortsF2 RState I mode fe ctx isProp css.flatten oss.flatten
  | [], [], _, _ => rfl
  | cs :: css, os :: oss, hl, hg => by
      rw [List.flatten_cons, List.flatten_cons,
        abs_append I mode fe ctx isProp cs os _ _ (hg 0 (by simp) (by simp)),
        ← abs_all_flat css oss (by simpa using hl)
          (fun i h1 h2 => hg (i + 1) (by simp; omega) (by simp; omega))]
      rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

end Model

/-- What the loop has done after `i` entries: every run of the flat walk on the rest from `σi` is a run of the
model from the entry state. -/
def Done (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx) (isProp : Bool)
    (css : List (List (CValH × Nat))) (oss : List (List (List NestFieldKind × Handle))) (σ0 : RState) (i : Nat)
    (σi : RState) : Prop :=
  ∀ σ', @checkAbsCtorSortsF2 RState I mode fe ctx isProp (css.flatten.drop i) (oss.flatten.drop i) σi = .ok ((), σ') →
    @checkAbsCtorSortsAllF2 RState I mode fe ctx isProp css oss σ0 = .ok ((), σ')

theorem Done.zero (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx) (isProp : Bool)
    (css : List (List (CValH × Nat))) (oss : List (List (List NestFieldKind × Handle))) (σ0 : RState)
    (hl : css.length = oss.length) (hg : ∀ i (h1 : i < css.length) (h2 : i < oss.length),
      css[i].length = oss[i].length) :
    Done I mode fe ctx isProp css oss σ0 0 σ0 := by
  intro σ' h
  rw [abs_all_flat I mode fe ctx isProp css oss hl hg]
  simpa using h

theorem Done.step {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {ctx : NestCtx} {isProp : Bool}
    {css : List (List (CValH × Nat))} {oss : List (List (List NestFieldKind × Handle))} {σ0 σi σ1 σ2 σ3 : RState}
    {i : Nat} (hi : i < css.flatten.length) (hio : i < oss.flatten.length)
    (hd : Done I mode fe ctx isProp css oss σ0 i σi) {fvs : List Handle} {r : Handle}
    (h1 : @allLevelParamsDefined RState I ctx.lps (oss.flatten[i]).2 σi = .ok (true, σ1))
    (h2 : @openPisAtFvarsFF2 RState I (css.flatten[i]).2 (oss.flatten[i]).2 (ctx.hiAt 0) σ1 =
      .ok (some (fvs, r), σ2))
    (h3 : @checkStructFieldSortsIF2 RState I mode fe isProp false ctx.sort (ctx.hiAt 0) fvs [] (css.flatten[i]).2 σ2 =
      .ok ((), σ3)) :
    Done I mode fe ctx isProp css oss σ0 (i + 1) σ3 := by
  intro σ' h
  apply hd
  rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hio, checkAbsCtorSortsF2, RM.bind_ok h1]
  simp only [↓reduceIte]
  rw [RM.bind_ok h2]
  have hu : (@unwrapOr RState _ (some (fvs, r)) (.internal "direct rec: abstracted constructor fields")) σ2 =
      Except.ok ((fvs, r), σ2) := rfl
  rw [RM.bind_ok hu, RM.bind_ok h3]
  exact h

theorem Done.last {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {ctx : NestCtx} {isProp : Bool}
    {css : List (List (CValH × Nat))} {oss : List (List (List NestFieldKind × Handle))} {σ0 σn : RState}
    (hd : Done I mode fe ctx isProp css oss σ0 css.flatten.length σn) :
    @checkAbsCtorSortsAllF2 RState I mode fe ctx isProp css oss σ0 = .ok ((), σn) :=
  hd σn (by rw [List.drop_length]; rfl)

/-! ## The cuts -/

section Proof

variable [XHost] (T : TierI)

/-- The ghost of the loop head after `i` entries: the model state, the image, the fuel word. -/
structure G where
  i : Nat
  σ : RState
  x : KImg T.V
  φ : Nat

inductive Cut (T : TierI) | entry | loop (g : G T)

/-- The facts of the loop head (registers and ghost) after `g.i` entries. -/
def LoopRegs (nd : Nat) (a : IArgs T AbsA) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧
    s.regs.rbx.toBitVec = a.a.nc ∧ s.regs.rbp.toBitVec = a.a.cs + BitVec.ofNat 64 (24 * g.i) ∧
    s.regs.r12.toBitVec = a.a.oa + BitVec.ofNat 64 (16 * g.i) ∧
    s.regs.r13.toBitVec.toNat = a.a.css.flatten.length - g.i ∧ g.i ≤ a.a.css.flatten.length ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (absC T nd).args a s0 ∧ (absC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    Done T.I a.a.mode a.fe a.a.ctx a.a.isProp a.a.css a.a.oss a.σ g.i g.σ ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img

end Proof

end ConLecheX86.F2.Prove.F11.G2.AbsSorts
