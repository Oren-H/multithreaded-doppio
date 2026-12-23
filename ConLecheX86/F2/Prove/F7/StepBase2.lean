import ConLecheX86.F2.Prove.F7.LoopC
import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.Hand.Prove.Env.FindInline
import ConLecheX86.F2.Prove.F7.QuickDefeq
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.M3c.Link.PropRead
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.MajorIsProof
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Model2.U5
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.F2.Models.Fused
import ConLecheX86.F2.Prove.F7.WhnfCoreModel
import ConLecheX86Text.F2
import ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC
import ConLecheX86.F2.Prove.F7.FindStable

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Step
open_if_ns ConLecheX86.Prove

open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm
open ConLecheX86.F2.Prove.F7.Loop (UnfoldM stepUC uwlC HDL limW resUW costUW wpS_callKJ)

noncomputable section

/-! ## The code (the text's blocks, in order) -/

/-- `lazy_delta_step:` (13 instructions). -/
def b0 : Program := ⸨prog|
lazy_delta_step:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $72, %rsp
  movq %rdi, %rbx
  movq %rsi, %rbp
  movq %rdx, %r12
  movq %rdi, %rax
  cmpb $5, 0(%r15,%rax,4)
  jne lazy_delta_step__ha_done⸩

/-- `lazy_delta_step__ha:` (3 instructions). -/
def b1 : Program := ⸨prog|
lazy_delta_step__ha:
  movl 4(%r15,%rax,4), %eax
  cmpb $5, 0(%r15,%rax,4)
  je lazy_delta_step__ha⸩

/-- `lazy_delta_step__ha_done:` (20 instructions). -/
def b2 : Program := ⸨prog|
lazy_delta_step__ha_done:
  movq %rax, 0(%rsp)
  movq $0, 16(%rsp)
  cmpb $4, 0(%r15,%rax,4)
  jne lazy_delta_step__hb_start
  movl 8(%r15,%rax,4), %edi
  movl 16(%r15,%rdi,4), %ecx
  testl %ecx, %ecx
  je lazy_delta_step__ef_a0
  movq 1248(%r14), %rdx
  movzwl (%rdx,%rcx,8), %esi
  cmpb $2, %sil
  jne lazy_delta_step__hb_start
  movl %esi, 24(%rsp)
  movq %rcx, 32(%rsp)
  movl 12(%rdx,%rcx,8), %ecx
  movl (%rdx,%rcx,8), %ecx
  movl 12(%r15,%rax,4), %esi
  cmpq 8(%r15,%rsi,4), %rcx
  jne lazy_delta_step__hb_start
  movq $1, 16(%rsp)⸩

/-- `lazy_delta_step__hb_start:` (3 instructions). -/
def b3 : Program := ⸨prog|
lazy_delta_step__hb_start:
  movq %rbp, %rax
  cmpb $5, 0(%r15,%rax,4)
  jne lazy_delta_step__hb_done⸩

/-- `lazy_delta_step__hb:` (3 instructions). -/
def b4 : Program := ⸨prog|
lazy_delta_step__hb:
  movl 4(%r15,%rax,4), %eax
  cmpb $5, 0(%r15,%rax,4)
  je lazy_delta_step__hb⸩

/-- `lazy_delta_step__hb_done:` (20 instructions). -/
def b5 : Program := ⸨prog|
lazy_delta_step__hb_done:
  movq %rax, 8(%rsp)
  movq $0, 40(%rsp)
  cmpb $4, 0(%r15,%rax,4)
  jne lazy_delta_step__dispatch
  movl 8(%r15,%rax,4), %edi
  movl 16(%r15,%rdi,4), %ecx
  testl %ecx, %ecx
  je lazy_delta_step__ef_b0
  movq 1248(%r14), %rdx
  movzwl (%rdx,%rcx,8), %esi
  cmpb $2, %sil
  jne lazy_delta_step__dispatch
  movl %esi, 48(%rsp)
  movq %rcx, 56(%rsp)
  movl 12(%rdx,%rcx,8), %ecx
  movl (%rdx,%rcx,8), %ecx
  movl 12(%r15,%rax,4), %esi
  cmpq 8(%r15,%rsi,4), %rcx
  jne lazy_delta_step__dispatch
  movq $1, 40(%rsp)⸩

/-- `lazy_delta_step__dispatch:` (11 instructions). -/
def b6 : Program := ⸨prog|
lazy_delta_step__dispatch:
  cmpq $0, 16(%rsp)
  jne lazy_delta_step__a_unf
  cmpq $0, 40(%rsp)
  je lazy_delta_step__unknown
  movq %rbx, %rdi
  movq %rbp, %rsi
  callq str_of_list_expand
  testl %eax, %eax
  je lazy_delta_step__dproj
  movq %rax, %rbx
  jmp lazy_delta_step__quick⸩

/-- `lazy_delta_step__dproj:` (11 instructions). -/
def b7 : Program := ⸨prog|
lazy_delta_step__dproj:
  movq 0(%rsp), %rax
  cmpb $11, 0(%r15,%rax,4)
  jne lazy_delta_step__unfold_b
  movq %rbx, %rdi
  xorl %esi, %esi
  movq %r12, %rdx
  callq whnf_core
  cmpl %eax, %ebx
  je lazy_delta_step__unfold_b
  movq %rax, %rbx
  jmp lazy_delta_step__quick⸩

/-- `lazy_delta_step__a_unf:` (9 instructions). -/
def b8 : Program := ⸨prog|
lazy_delta_step__a_unf:
  cmpq $0, 40(%rsp)
  jne lazy_delta_step__both
  movq %rbp, %rdi
  movq %rbx, %rsi
  callq str_of_list_expand
  testl %eax, %eax
  je lazy_delta_step__aproj
  movq %rax, %rbp
  jmp lazy_delta_step__quick⸩

/-- `lazy_delta_step__aproj:` (11 instructions). -/
def b9 : Program := ⸨prog|
lazy_delta_step__aproj:
  movq 8(%rsp), %rax
  cmpb $11, 0(%r15,%rax,4)
  jne lazy_delta_step__unfold_a
  movq %rbp, %rdi
  xorl %esi, %esi
  movq %r12, %rdx
  callq whnf_core
  cmpl %eax, %ebp
  je lazy_delta_step__unfold_a
  movq %rax, %rbp
  jmp lazy_delta_step__quick⸩

/-- `lazy_delta_step__both:` (29 instructions). -/
def b10 : Program := ⸨prog|
lazy_delta_step__both:
  movl 48(%rsp), %eax
  movl 24(%rsp), %ecx
  cmpl %ecx, %eax
  jne lazy_delta_step__hdiff
  cmpb $2, 49(%rsp)
  jne lazy_delta_step__same
  movq 1248(%r14), %rdx
  movq 56(%rsp), %rax
  movq 24(%rdx,%rax,8), %rax
  movq 32(%rsp), %rcx
  movq 24(%rdx,%rcx,8), %rcx
  cmpq %rcx, %rax
  jb lazy_delta_step__unfold_a
  ja lazy_delta_step__unfold_b
  cmpb $5, 0(%r15,%rbx,4)
  jne lazy_delta_step__same
  cmpb $5, 0(%r15,%rbp,4)
  jne lazy_delta_step__same
  movq 0(%rsp), %rax
  movl 8(%r15,%rax,4), %eax
  movq 8(%rsp), %rcx
  cmpl 8(%r15,%rcx,4), %eax
  jne lazy_delta_step__same
  movq %rbx, %rdi
  movq %rbp, %rsi
  movq %r12, %rdx
  callq defeq_spine
  testl %eax, %eax
  jne lazy_delta_step__eq⸩

/-- `lazy_delta_step__same:` (13 instructions). -/
def b11 : Program := ⸨prog|
lazy_delta_step__same:
  movq %rbx, %rdi
  movq %r12, %rdx
  movq $-1, %r10
  callq unfold_whnf_c
  testq %rax, %rax
  je lazy_delta_step__unknown
  movq %rax, %rbx
  movq %rbp, %rdi
  movq %r12, %rdx
  movq $-1, %r10
  callq unfold_whnf_c
  testq %rax, %rax
  je lazy_delta_step__unknown
  movq %rax, %rbp
  jmp lazy_delta_step__quick⸩

/-- `lazy_delta_step__unfold_a:` (7 instructions). -/
def b12 : Program := ⸨prog|
lazy_delta_step__unfold_a:
  movq %rbx, %rdi
  movq %r12, %rdx
  movq $-1, %r10
  callq unfold_whnf_c
  testq %rax, %rax
  je lazy_delta_step__unknown
  movq %rax, %rbx
  jmp lazy_delta_step__quick⸩

/-- `lazy_delta_step__unfold_b:` (6 instructions). -/
def b13 : Program := ⸨prog|
lazy_delta_step__unfold_b:
  movq %rbp, %rdi
  movq %r12, %rdx
  movq $-1, %r10
  callq unfold_whnf_c
  testq %rax, %rax
  je lazy_delta_step__unknown
  movq %rax, %rbp⸩

/-- `lazy_delta_step__quick:` (6 instructions). -/
def b14 : Program := ⸨prog|
lazy_delta_step__quick:
  cmpb $5, 0(%r15,%rbx,4)
  jne lazy_delta_step__qc
  cmpb $5, 0(%r15,%rbp,4)
  jne lazy_delta_step__qc
  cmpl %ebp, %ebx
  jne lazy_delta_step__qn⸩

/-- `lazy_delta_step__qc:` (8 instructions). -/
def b15 : Program := ⸨prog|
lazy_delta_step__qc:
  movq %rbx, %rdi
  movq %rbp, %rsi
  movq %r12, %rdx
  callq quick_defeq
  cmpl $1, %eax
  je lazy_delta_step__eq
  testl %eax, %eax
  je lazy_delta_step__diff⸩

/-- `lazy_delta_step__qn:` (5 instructions). -/
def b16 : Program := ⸨prog|
lazy_delta_step__qn:
  movq %rbp, %rdx
  shlq $32, %rdx
  orq %rbx, %rdx
  xorl %eax, %eax
  jmp lazy_delta_step__out⸩

/-- `lazy_delta_step__eq:` (2 instructions). -/
def b16c : Program := ⸨prog|
lazy_delta_step__eq:
  movl $1, %eax
  jmp lazy_delta_step__out⸩

/-- `lazy_delta_step__diff:` (2 instructions). -/
def b16n : Program := ⸨prog|
lazy_delta_step__diff:
  movl $2, %eax
  jmp lazy_delta_step__out⸩

/-- `lazy_delta_step__unknown:` (1 instructions). -/
def b17 : Program := ⸨prog|
lazy_delta_step__unknown:
  movl $3, %eax⸩

/-- `lazy_delta_step__out:` (6 instructions). -/
def b18 : Program := ⸨prog|
lazy_delta_step__out:
  addq $72, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `lazy_delta_step__ef_a0:` (19 instructions). -/
def b19 : Program := ⸨prog|
lazy_delta_step__ef_a0:
  callq env_find
  testq %rax, %rax
  je lazy_delta_step__hb_start
  movzwl (%rax), %esi
  cmpb $2, %sil
  jne lazy_delta_step__hb_start
  movl %esi, 24(%rsp)
  movq %rax, %rcx
  subq 1248(%r14), %rcx
  sarq $3, %rcx
  movq %rcx, 32(%rsp)
  movl 12(%rax), %ecx
  movl (%rdx,%rcx,8), %ecx
  movq (%rsp), %rsi
  movl 12(%r15,%rsi,4), %esi
  cmpq 8(%r15,%rsi,4), %rcx
  jne lazy_delta_step__hb_start
  movq $1, 16(%rsp)
  jmp lazy_delta_step__hb_start⸩

/-- `lazy_delta_step__ef_b0:` (19 instructions). -/
def b20 : Program := ⸨prog|
lazy_delta_step__ef_b0:
  callq env_find
  testq %rax, %rax
  je lazy_delta_step__dispatch
  movzwl (%rax), %esi
  cmpb $2, %sil
  jne lazy_delta_step__dispatch
  movl %esi, 48(%rsp)
  movq %rax, %rcx
  subq 1248(%r14), %rcx
  sarq $3, %rcx
  movq %rcx, 56(%rsp)
  movl 12(%rax), %ecx
  movl (%rdx,%rcx,8), %ecx
  movq 8(%rsp), %rsi
  movl 12(%r15,%rsi,4), %esi
  cmpq 8(%r15,%rsi,4), %rcx
  jne lazy_delta_step__dispatch
  movq $1, 40(%rsp)
  jmp lazy_delta_step__dispatch⸩

/-- `lazy_delta_step__hdiff:` (9 instructions). -/
def b21 : Program := ⸨prog|
lazy_delta_step__hdiff:
  cmpb $1, 49(%rsp)
  je lazy_delta_step__unfold_b
  cmpb $1, 25(%rsp)
  je lazy_delta_step__unfold_a
  cmpb $2, 49(%rsp)
  je lazy_delta_step__unfold_b
  cmpb $2, 25(%rsp)
  je lazy_delta_step__unfold_a
  jmp lazy_delta_step__same⸩

/-- The text of the routine: its blocks in order. -/
def code : Program :=
  b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b16c ++
  b16n ++ b17 ++ b18 ++ b19 ++ b20 ++ b21

set_option maxRecDepth 100000 in
/-- The blocks are the text. -/
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.lazy_delta_step := by rfl

section Model

open ConLecheX86.Link.M3c.PropRdL

/-- The hint's rank in the text's slot (`0` opaque, `1` regular, `2` abbrev). -/
def hrank : ReducibilityHint → Nat
  | .opaque => 0
  | .abbrev => 2
  | .regular _ => 1

/-- The height in the text's slot (`0` unless regular). -/
def hht : ReducibilityHint → Nat
  | .regular h => h
  | _ => 0

theorem lt_opaque_r (x : ReducibilityHint) : ReducibilityHint.lt x .opaque = false := by cases x <;> rfl
theorem lt_abbrev_l (y : ReducibilityHint) : ReducibilityHint.lt .abbrev y = false := by cases y <;> rfl
theorem lt_regular (h₁ h₂ : Nat) : ReducibilityHint.lt (.regular h₁) (.regular h₂) = decide (h₁ < h₂) := rfl
theorem lt_opaque_regular (h : Nat) : ReducibilityHint.lt .opaque (.regular h) = true := rfl
theorem lt_opaque_abbrev : ReducibilityHint.lt .opaque .abbrev = true := rfl
theorem lt_regular_abbrev (h : Nat) : ReducibilityHint.lt (.regular h) .abbrev = true := rfl

/-- **The hint order is the text's**: `lt x y` iff the rank of `x` is below `y`'s, or both are regular and the
height of `x` is below `y`'s. -/
theorem lt_char (x y : ReducibilityHint) :
    ReducibilityHint.lt x y = true ↔ (hrank x < hrank y ∨ (hrank x = 1 ∧ hrank y = 1 ∧ hht x < hht y)) := by
  cases x <;> cases y <;>
    (first | rw [lt_opaque_r] | rw [lt_abbrev_l] | rw [lt_opaque_regular] | rw [lt_opaque_abbrev]
           | rw [lt_regular_abbrev] | rw [lt_regular]) <;>
    simp only [hrank, hht, Bool.false_eq_true, false_iff, true_iff, decide_eq_true_eq, true_and] <;> omega

theorem sameRegular_char (x y : ReducibilityHint) :
    ReducibilityHint.sameRegular x y = true ↔ (hrank x = 1 ∧ hrank y = 1 ∧ hht x = hht y) := by
  cases x <;> cases y
  all_goals first
    | (show false = true ↔ _
       simp only [hrank, hht, Bool.false_eq_true, false_iff]; omega)
    | (show (_ == _) = true ↔ _
       simp only [hrank, hht, beq_iff_eq, true_and])

/-! ### The spine head (the text's walk) -/

theorem app_getAppFn (F X : Expr) : (Expr.app F X).getAppFn = F.getAppFn := rfl

/-- One step of the text's head walk: the head of an application is the head of its function. -/
theorem head_app {st : Store} (hwf : st.WF) {h f x : Handle} (hv : st.viewE? h = some (.app f x)) :
    Red.appFnS st h = Red.appFnS st f ∧ f < h ∧ LiveE st f := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  have h0 := ConLecheX86.Link.decodeE_of_view hwf hv
  rw [hE] at h0
  obtain ⟨F, X, hF, -, rfl⟩ := ConLecheX86.Link.opt2_eq_some.mp h0.symm
  obtain ⟨f', x', hv', hf, -, -, -⟩ := ConLecheX86.Link.decodeE_app_inv hE
  rw [hv] at hv'
  cases hv'
  obtain ⟨g, hg, hdg⟩ := appFnS_spec hwf hE
  obtain ⟨g', hg', hdg'⟩ := appFnS_spec hwf hF
  rw [app_getAppFn] at hdg
  have : g = g' := ConLecheX86.Link.decodeE_inj hwf hdg hdg'
  subst this
  refine ⟨hg.trans hg'.symm, hf, ?_⟩
  obtain ⟨w, hw⟩ := view_some hF
  show (st.viewE? f).isSome
  rw [hw]; rfl

/-- The end of the walk: a node that is not an application is its own head. -/
theorem head_self {st : Store} (hwf : st.WF) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hna : ∀ f x, v ≠ .app f x) : Red.appFnS st h = some h := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  obtain ⟨g, hg, hdg⟩ := appFnS_spec hwf hE
  have hn := not_app_of hv hE (fun f x h => hna f x h)
  have : E.getAppFn = E := by
    cases E
    case app F X => exact absurd rfl (hn F X)
    all_goals rfl
  rw [this] at hdg
  rw [hg, ConLecheX86.Link.decodeE_inj hwf hdg hE]

/-- `headViewH` on the head the walk found. -/
theorem headView_run {σ : RState} {a hd : Handle} {v : NodeE} (hh : Red.appFnS σ.store a = some hd)
    (hv : σ.store.viewE? hd = some v) : headViewH a σ = .ok (v, σ) :=
  (ConLecheX86.Prove.F7.RM.bind_ok (m := Red.appFn a) (readS_run (f := (Red.appFnS · a)) hh)).trans
    (ConLecheX86.Link.viewE_ok.mpr ⟨hv, rfl⟩)

/-- The head is not a constant: not unfoldable, opaque. -/
theorem head_nonconst {fe : EnvV} {σ : RState} {a hd : Handle} {v : NodeE}
    (hh : Red.appFnS σ.store a = some hd) (hv : σ.store.viewE? hd = some v) (hnc : ∀ nm us, v ≠ .const nm us) :
    unfoldableHeadH fe a σ = .ok (false, σ) ∧ headHintH fe a σ = .ok (.opaque, σ) := by
  have hr := headView_run hh hv
  constructor
  · refine (ConLecheX86.Prove.F7.RM.bind_ok hr).trans ?_
    cases v
    case const nm us => exact absurd rfl (hnc nm us)
    all_goals rfl
  · refine (ConLecheX86.Prove.F7.RM.bind_ok hr).trans ?_
    cases v
    case const nm us => exact absurd rfl (hnc nm us)
    all_goals rfl

/-- The head is a constant whose name finds no definition: not unfoldable, opaque. -/
theorem head_nodefn {fe : EnvV} {σ : RState} {a hd nm us : Handle}
    (hh : Red.appFnS σ.store a = some hd) (hv : σ.store.viewE? hd = some (.const nm us))
    (hnd : ∀ cv val h, fe.findV σ.store nm ≠ some (.defnInfo cv val h)) :
    unfoldableHeadH fe a σ = .ok (false, σ) ∧ headHintH fe a σ = .ok (.opaque, σ) := by
  have hr := headView_run hh hv
  have hf : findC fe nm σ = .ok (fe.findV σ.store nm, σ) := ConLecheX86.Link.findC_ok.mpr ⟨rfl, rfl⟩
  constructor
  · refine (ConLecheX86.Prove.F7.RM.bind_ok hr).trans ((ConLecheX86.Prove.F7.RM.bind_ok hf).trans ?_)
    generalize fe.findV σ.store nm = o at hnd
    rcases o with _ | ⟨c⟩
    · rfl
    · cases c
      case defnInfo cv val h => exact absurd rfl (hnd cv val h)
      all_goals rfl
  · refine (ConLecheX86.Prove.F7.RM.bind_ok hr).trans ((ConLecheX86.Prove.F7.RM.bind_ok hf).trans ?_)
    generalize fe.findV σ.store nm = o at hnd
    rcases o with _ | ⟨c⟩
    · rfl
    · cases c
      case defnInfo cv val h => exact absurd rfl (hnd cv val h)
      all_goals rfl

/-- The head is a constant with a definition: unfoldable iff the level counts agree; the definition's hint. -/
theorem head_defn {fe : EnvV} {σ : RState} {a hd nm us : Handle} {cv : CValH} {val : Handle}
    {hint : ReducibilityHint} {L : Nat}
    (hh : Red.appFnS σ.store a = some hd) (hv : σ.store.viewE? hd = some (.const nm us))
    (hd' : fe.findV σ.store nm = some (.defnInfo cv val hint)) (hL : σ.store.lsLen? us = some L) :
    unfoldableHeadH fe a σ = .ok (L == cv.lps.length, σ) ∧ headHintH fe a σ = .ok (hint, σ) := by
  have hr := headView_run hh hv
  have hf : findC fe nm σ = .ok (some (.defnInfo cv val hint), σ) :=
    ConLecheX86.Link.findC_ok.mpr ⟨hd'.symm, rfl⟩
  have hl : lsLen us σ = .ok (L, σ) := ConLecheX86.Link.lsLen_ok.mpr ⟨hL, rfl⟩
  constructor
  · refine (ConLecheX86.Prove.F7.RM.bind_ok hr).trans ((ConLecheX86.Prove.F7.RM.bind_ok hf).trans ?_)
    exact (ConLecheX86.Prove.F7.RM.bind_ok hl).trans rfl
  · exact (ConLecheX86.Prove.F7.RM.bind_ok hr).trans ((ConLecheX86.Prove.F7.RM.bind_ok hf).trans rfl)

/-- `headIsProjH` on the head the walk found. -/
theorem headIsProj_run {σ : RState} {a hd : Handle} {v : NodeE} (hh : Red.appFnS σ.store a = some hd)
    (hv : σ.store.viewE? hd = some v) :
    headIsProjH a σ = .ok ((match v with | .proj .. => true | _ => false), σ) := by
  refine (ConLecheX86.Prove.F7.RM.bind_ok (headView_run hh hv)).trans ?_
  cases v <;> rfl

/-! ### The model's continuations after the dispatch, and its run case by case -/

section Runs

variable (eager : Bool) (k : KnotH) (fe : EnvV) (uw : Nat → Option Nat → H → RM (Option (H × Nat))) (d : Nat)

def contU (a b : Handle) : RM DeltaStepH := do
  match ← uw d none a with
  | some (a₃, _) => deltaQuickHF2 k d a₃ b
  | none => pure .unknown

def contV (a b : Handle) : RM DeltaStepH := do
  match ← uw d none b with
  | some (b₃, _) => deltaQuickHF2 k d a b₃
  | none => pure .unknown

def contS (a b : Handle) : RM DeltaStepH := do
  match ← uw d none a with
  | none => pure .unknown
  | some (a₃, _) =>
    match ← uw d none b with
    | none => pure .unknown
    | some (b₃, _) => deltaQuickHF2 k d a₃ b₃

variable {eager k fe uw d}

theorem step_ff {a b : Handle} {σ : RState} (ha : unfoldableHeadH fe a σ = .ok (false, σ))
    (hb : unfoldableHeadH fe b σ = .ok (false, σ)) : lazyDeltaStepUHF2 eager k fe uw d a b σ = .ok (.unknown, σ) := by
  unfold lazyDeltaStepUHF2; rm_simp [ha, hb] <;> try rfl

theorem step_tf_lit {a b b' : Handle} {σ σ₁ : RState} (ha : unfoldableHeadH fe a σ = .ok (true, σ))
    (hb : unfoldableHeadH fe b σ = .ok (false, σ)) (hx : Red.strOfListExpandHF2 fe b a σ = .ok (some b', σ₁)) :
    lazyDeltaStepUHF2 eager k fe uw d a b σ = deltaQuickHF2 k d a b' σ₁ := by
  unfold lazyDeltaStepUHF2; rm_simp [ha, hb, hx] <;> try rfl

theorem step_tf_proj {a b b' : Handle} {σ σ₀ σ₁ : RState} (ha : unfoldableHeadH fe a σ = .ok (true, σ))
    (hb : unfoldableHeadH fe b σ = .ok (false, σ)) (hx : Red.strOfListExpandHF2 fe b a σ = .ok (none, σ₀))
    (hp : headIsProjH b σ₀ = .ok (true, σ₀)) (hw : k.whnfCore false d b σ₀ = .ok (b', σ₁)) (hne : b' ≠ b) :
    lazyDeltaStepUHF2 eager k fe uw d a b σ = deltaQuickHF2 k d a b' σ₁ := by
  unfold lazyDeltaStepUHF2 tryUnfoldProjAppH; rm_simp [ha, hb, hx, hp, hw, hne] <;> try rfl

theorem step_tf_same {a b : Handle} {σ σ₀ σ₁ : RState} (ha : unfoldableHeadH fe a σ = .ok (true, σ))
    (hb : unfoldableHeadH fe b σ = .ok (false, σ)) (hx : Red.strOfListExpandHF2 fe b a σ = .ok (none, σ₀))
    (hp : headIsProjH b σ₀ = .ok (true, σ₀)) (hw : k.whnfCore false d b σ₀ = .ok (b, σ₁)) :
    lazyDeltaStepUHF2 eager k fe uw d a b σ = contU k uw d a b σ₁ := by
  unfold lazyDeltaStepUHF2 tryUnfoldProjAppH contU; rm_simp [ha, hb, hx, hp, hw] <;> try rfl

theorem step_tf_np {a b : Handle} {σ σ₀ : RState} (ha : unfoldableHeadH fe a σ = .ok (true, σ))
    (hb : unfoldableHeadH fe b σ = .ok (false, σ)) (hx : Red.strOfListExpandHF2 fe b a σ = .ok (none, σ₀))
    (hp : headIsProjH b σ₀ = .ok (false, σ₀)) :
    lazyDeltaStepUHF2 eager k fe uw d a b σ = contU k uw d a b σ₀ := by
  unfold lazyDeltaStepUHF2 tryUnfoldProjAppH contU; rm_simp [ha, hb, hx, hp] <;> try rfl

theorem step_ft_lit {a b a' : Handle} {σ σ₁ : RState} (ha : unfoldableHeadH fe a σ = .ok (false, σ))
    (hb : unfoldableHeadH fe b σ = .ok (true, σ)) (hx : Red.strOfListExpandHF2 fe a b σ = .ok (some a', σ₁)) :
    lazyDeltaStepUHF2 eager k fe uw d a b σ = deltaQuickHF2 k d a' b σ₁ := by
  unfold lazyDeltaStepUHF2; rm_simp [ha, hb, hx] <;> try rfl

theorem step_ft_proj {a b a' : Handle} {σ σ₀ σ₁ : RState} (ha : unfoldableHeadH fe a σ = .ok (false, σ))
    (hb : unfoldableHeadH fe b σ = .ok (true, σ)) (hx : Red.strOfListExpandHF2 fe a b σ = .ok (none, σ₀))
    (hp : headIsProjH a σ₀ = .ok (true, σ₀)) (hw : k.whnfCore false d a σ₀ = .ok (a', σ₁)) (hne : a' ≠ a) :
    lazyDeltaStepUHF2 eager k fe uw d a b σ = deltaQuickHF2 k d a' b σ₁ := by
  unfold lazyDeltaStepUHF2 tryUnfoldProjAppH; rm_simp [ha, hb, hx, hp, hw, hne] <;> try rfl

theorem step_ft_same {a b : Handle} {σ σ₀ σ₁ : RState} (ha : unfoldableHeadH fe a σ = .ok (false, σ))
    (hb : unfoldableHeadH fe b σ = .ok (true, σ)) (hx : Red.strOfListExpandHF2 fe a b σ = .ok (none, σ₀))
    (hp : headIsProjH a σ₀ = .ok (true, σ₀)) (hw : k.whnfCore false d a σ₀ = .ok (a, σ₁)) :
    lazyDeltaStepUHF2 eager k fe uw d a b σ = contV k uw d a b σ₁ := by
  unfold lazyDeltaStepUHF2 tryUnfoldProjAppH contV; rm_simp [ha, hb, hx, hp, hw] <;> try rfl

theorem step_ft_np {a b : Handle} {σ σ₀ : RState} (ha : unfoldableHeadH fe a σ = .ok (false, σ))
    (hb : unfoldableHeadH fe b σ = .ok (true, σ)) (hx : Red.strOfListExpandHF2 fe a b σ = .ok (none, σ₀))
    (hp : headIsProjH a σ₀ = .ok (false, σ₀)) :
    lazyDeltaStepUHF2 eager k fe uw d a b σ = contV k uw d a b σ₀ := by
  unfold lazyDeltaStepUHF2 tryUnfoldProjAppH contV; rm_simp [ha, hb, hx, hp] <;> try rfl

theorem step_tt_lt {a b : Handle} {σ : RState} {ha' hb' : ReducibilityHint}
    (ha : unfoldableHeadH fe a σ = .ok (true, σ)) (hb : unfoldableHeadH fe b σ = .ok (true, σ))
    (hha : headHintH fe a σ = .ok (ha', σ)) (hhb : headHintH fe b σ = .ok (hb', σ))
    (hlt : ReducibilityHint.lt hb' ha' = true) :
    lazyDeltaStepUHF2 eager k fe uw d a b σ = contU k uw d a b σ := by
  unfold lazyDeltaStepUHF2 contU; rm_simp [ha, hb, hha, hhb, hlt] <;> try rfl

theorem step_tt_gt {a b : Handle} {σ : RState} {ha' hb' : ReducibilityHint}
    (ha : unfoldableHeadH fe a σ = .ok (true, σ)) (hb : unfoldableHeadH fe b σ = .ok (true, σ))
    (hha : headHintH fe a σ = .ok (ha', σ)) (hhb : headHintH fe b σ = .ok (hb', σ))
    (hlt : ReducibilityHint.lt hb' ha' = false) (hgt : ReducibilityHint.lt ha' hb' = true) :
    lazyDeltaStepUHF2 eager k fe uw d a b σ = contV k uw d a b σ := by
  unfold lazyDeltaStepUHF2 contV; rm_simp [ha, hb, hha, hhb, hlt, hgt] <;> try rfl

/-- Equal hints, the spine shortcut not taken (not both regular, or not the same head). -/
theorem step_tt_nosp {a b : Handle} {σ : RState} {ha' hb' : ReducibilityHint} {same : Bool}
    (ha : unfoldableHeadH fe a σ = .ok (true, σ)) (hb : unfoldableHeadH fe b σ = .ok (true, σ))
    (hha : headHintH fe a σ = .ok (ha', σ)) (hhb : headHintH fe b σ = .ok (hb', σ))
    (hlt : ReducibilityHint.lt hb' ha' = false) (hgt : ReducibilityHint.lt ha' hb' = false)
    (hs : sameConstHeadsH a b σ = .ok (same, σ)) (hno : (ReducibilityHint.sameRegular ha' hb' && same) = false) :
    lazyDeltaStepUHF2 eager k fe uw d a b σ = contS k uw d a b σ := by
  unfold lazyDeltaStepUHF2 contS; rm_simp [ha, hb, hha, hhb, hlt, hgt, hs, hno] <;> try rfl

/-- Equal regular hints and the same head: the spine's answer. -/
theorem step_tt_sp {a b : Handle} {σ σ₁ : RState} {ha' hb' : ReducibilityHint} {r : Bool}
    (ha : unfoldableHeadH fe a σ = .ok (true, σ)) (hb : unfoldableHeadH fe b σ = .ok (true, σ))
    (hha : headHintH fe a σ = .ok (ha', σ)) (hhb : headHintH fe b σ = .ok (hb', σ))
    (hlt : ReducibilityHint.lt hb' ha' = false) (hgt : ReducibilityHint.lt ha' hb' = false)
    (hs : sameConstHeadsH a b σ = .ok (true, σ)) (hsr : ReducibilityHint.sameRegular ha' hb' = true)
    (hsp : defeqSpineHF2 eager k fe d a b σ = .ok (r, σ₁)) :
    lazyDeltaStepUHF2 eager k fe uw d a b σ = (if r then .ok (.eq, σ₁) else contS k uw d a b σ₁) := by
  unfold lazyDeltaStepUHF2 contS; cases r <;> rm_simp [ha, hb, hha, hhb, hlt, hgt, hs, hsr, hsp] <;> try rfl

/-! The continuations' runs. -/

theorem dq_run {a b : Handle} {σ σ₁ : RState} {o : Option Bool} (hq : quickDefEqHF2 k d a b σ = .ok (o, σ₁)) :
    deltaQuickHF2 k d a b σ = .ok ((match o with | some true => .eq | some false => .diff | none => .cont a b), σ₁) := by
  unfold deltaQuickHF2; rcases o with _ | _ | _ <;> rm_simp [hq] <;> try rfl

theorem contU_none {a b : Handle} {σ σ₁ : RState} (hu : uw d none a σ = .ok (none, σ₁)) :
    contU k uw d a b σ = .ok (.unknown, σ₁) := by
  unfold contU; rm_simp [hu] <;> try rfl

theorem contU_some {j₁ : Nat} {a b a₃ : Handle} {σ σ₁ : RState} (hu : uw d none a σ = .ok (some (a₃, j₁), σ₁)) :
    contU k uw d a b σ = deltaQuickHF2 k d a₃ b σ₁ := by
  unfold contU; rm_simp [hu] <;> try rfl

theorem contV_none {a b : Handle} {σ σ₁ : RState} (hu : uw d none b σ = .ok (none, σ₁)) :
    contV k uw d a b σ = .ok (.unknown, σ₁) := by
  unfold contV; rm_simp [hu] <;> try rfl

theorem contV_some {j₂ : Nat} {a b b₃ : Handle} {σ σ₁ : RState} (hu : uw d none b σ = .ok (some (b₃, j₂), σ₁)) :
    contV k uw d a b σ = deltaQuickHF2 k d a b₃ σ₁ := by
  unfold contV; rm_simp [hu] <;> try rfl

theorem contS_none {a b : Handle} {σ σ₁ : RState} (hua : uw d none a σ = .ok (none, σ₁)) :
    contS k uw d a b σ = .ok (.unknown, σ₁) := by
  unfold contS; rm_simp [hua] <;> try rfl

theorem contS_some_none {j₁ : Nat} {a b a₃ : Handle} {σ σ₁ σ₂ : RState}
    (hua : uw d none a σ = .ok (some (a₃, j₁), σ₁))
    (hub : uw d none b σ₁ = .ok (none, σ₂)) :
    contS k uw d a b σ = .ok (.unknown, σ₂) := by
  unfold contS; rm_simp [hua, hub] <;> try rfl

theorem contS_some_some {j₁ j₂ : Nat} {a b a₃ b₃ : Handle} {σ σ₁ σ₂ : RState}
    (hua : uw d none a σ = .ok (some (a₃, j₁), σ₁))
    (hub : uw d none b σ₁ = .ok (some (b₃, j₂), σ₂)) :
    contS k uw d a b σ = deltaQuickHF2 k d a₃ b₃ σ₂ := by
  unfold contS; rm_simp [hua, hub] <;> try rfl

end Runs

end Model

section Callees

variable [XHost] (V : KView)

end Callees

/-! ## The cut table -/

section Cuts

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (UW : UnfoldM)

/-- The callees: `whnf_core` at rank `n` (the one knot entry the text calls), `defeq_spine` and `quick_defeq` at
rank `n`, `env_find` (`envFindC`) and `str_of_list_expand` (`strExpK`, a stack use within the slack) off the cycle, and
`unfold_whnf_c` (`uwlC` over `UW` at rank `n`, `nu` bytes of stack; called without a limit).
`knot` is `whnf_core`'s contract alone, so a caller holding `whnf_core` at rank `n` fits. -/
structure Callees (nu n : Nat) : Prop where
  knot : (whnfCoreC V K n).Meets 0 (Kraken.Labels.label! "whnf_core")
  spine : (spineC V K n).Meets 0 (Kraken.Labels.label! "defeq_spine")
  quick : (quickC V K n).Meets 0 (Kraken.Labels.label! "quick_defeq")
  find : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")
  uwl : (uwlC V K UW n nu).Meets 0 (Kraken.Labels.label! "unfold_whnf_c")
  sox : ∃ nx, nx + 112 ≤ cStackSlack ∧
    (ConLecheX86.F2.Prove.F7.strExpK V nx).Meets 0 (Kraken.Labels.label! "str_of_list_expand")

/-- The view's environment relation fixes the lookup: at two states it relates for the same view `fe`, `findV`
answers alike. -/
def ViewFindStable : Prop :=
  ∀ {fe : EnvV} {st st' : Store} {im im' : StoreImg2} {e e' : V.Env}, V.envOK fe st im e → V.envOK fe st' im' e' →
    ∀ n, fe.findV st' n = fe.findV st n

/-- `KView.withEnv W` fixes the lookup (`EnvRep` at both states, `findV_stable`). -/
theorem viewFindStable_withEnv (W : KView) : ViewFindStable (ConLecheX86.F2.Prove.F7.KView.withEnv W) :=
  fun h h' n => ConLecheX86.F2.Prove.Env.findV_stable (ConLecheX86.F2.Prove.F7.EnvOKW.rep h)
    (ConLecheX86.F2.Prove.F7.EnvOKW.rep h') n

/-- The frame below the return cell, relative to the frame's `rsp` = `b` (= the entry's `rsp` - 104): the four
saved registers, the unused slot at `b + 64`, the eight slots `sl` at `b`. -/
def FrameS (ra : Int64) (t : MachineData) (b : BitVec 64) (sl : List (BitVec 64)) : SepProp :=
  ((b + 104#64) ↦₆₄ ra.toBitVec) ∗ ((b + 96#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 88#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 80#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 72#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (b + 64#64) 8 ∗ (b ↦₆₄* sl)

/-- What holds at every cut but the entry. -/
def Com (n : Nat) (y : KArgs V HHD) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 104#64 ∧ s.df = false ∧ Kept t s ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.regs.r12.toBitVec.toNat = y.a.d ∧
    t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    y.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea y.lo t.regs.rsp.toBitVec ∧
    y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧ y.φ ≤ n ∧ y.φ ≤ fuelTop ∧
    LiveE y.σ.store y.a.a ∧ LiveE y.σ.store y.a.b

/-- The model's run at the entry's ghost. -/
abbrev Mdl (n : Nat) (y : KArgs V HHD) : Except Stop (DeltaStepH × RState) :=
  lazyDeltaStepUHF2 y.e (K y.fe n y.e) y.fe (UW y.e (K y.fe n y.e) y.fe) y.a.d y.a.a y.a.b y.σ

/-- A state reached after the dispatch: the image stands for it, it grew from the entry's, the fuel did not rise. -/
def Later (y : KArgs V HHD) (σc : RState) (xc : KImg V) (φc : Nat) : Prop :=
  KRep V y.fe xc σc ∧ KGeom V y.x xc ∧ y.σ.store.Ext σc.store ∧ φc ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σc.store y.x.img xc.img ∧ KAcc V y.S y.B xc

/-- The head of `h` and what the model reads of it (pure: the state is kept). -/
def HeadIs (fe : EnvV) (σ : RState) (h : Handle) (u : Bool) (hint : ReducibilityHint) (hd : Handle) : Prop :=
  Red.appFnS σ.store h = some hd ∧ LiveE σ.store hd ∧ unfoldableHeadH fe h σ = .ok (u, σ) ∧
    headHintH fe h σ = .ok (hint, σ) ∧ hht hint < 2 ^ 64
/-- The hint byte of a definition's record (`0` opaque, `1` abbrev, `2` regular). -/
def hcode : ReducibilityHint → Nat
  | .opaque => 0
  | .abbrev => 1
  | .regular _ => 2

omit [XHost] in
theorem hcode_le (h : ReducibilityHint) : hcode h ≤ 2 := by cases h <;> simp [hcode]

omit [XHost] in
/-- A hint byte and the rank of the hint. -/
theorem hcode_rank (h : ReducibilityHint) : (hcode h = 0 ∧ hrank h = 0) ∨
    (hcode h = 1 ∧ hrank h = 2) ∨ (hcode h = 2 ∧ hrank h = 1) := by
  cases h <;> simp [hcode, hrank]

def HtAt (e : ConLecheX86.Prove.Env.EnvImg) (w : BitVec 64) (h : Nat) : Prop :=
  (∃ o, o + 4 ≤ e.ews.length ∧ w = BitVec.ofNat 64 o ∧ (e.ews.getD (o + 3) 0#64).toNat = h) ∨
    (∃ o, o + 4 ≤ e.rws.length ∧ e.eb + w * 8#64 = e.rb + BitVec.ofNat 64 (8 * o) ∧ (e.rws.getD (o + 3) 0#64).toNat = h)

def RecAt (e : ConLecheX86.Prove.Env.EnvImg) (w : BitVec 64) (P : List (BitVec 64) → Nat → Prop) : Prop :=
  (∃ o, o + 4 ≤ e.ews.length ∧ w = BitVec.ofNat 64 o ∧ P e.ews o) ∨
    (∃ o, o + 4 ≤ e.rws.length ∧ e.eb + w * 8#64 = e.rb + BitVec.ofNat 64 (8 * o) ∧ P e.rws o)

/-- `w` is the place of a record whose value word names the node `val`. -/
def ValPlace (env : V.Env) (w : BitVec 64) (val : Handle) : Prop :=
  ∃ e : ConLecheX86.Prove.Env.EnvImg, HEq e env ∧ RecAt e w (fun ws o => ConLecheX86.Prove.Store.fld (ws.getD (o + 2) 0#64) 32 32 = val)

omit [XHost] in
theorem ValPlace.get {W : KView} [XHost] {e : ConLecheX86.Prove.Env.EnvImg} {w : BitVec 64} {val : Handle}
    (hp : ValPlace (ConLecheX86.F2.Prove.F7.KView.withEnv W) e w val) :
    RecAt e w (fun ws o => ConLecheX86.Prove.Store.fld (ws.getD (o + 2) 0#64) 32 32 = val) := by
  obtain ⟨e', he, h'⟩ := hp
  obtain rfl := eq_of_heq he
  exact h'

/-- `HtAt` for a view whose environment is the image of the prefix records and the overlay. -/
def PlaceAt (env : V.Env) (w : BitVec 64) (h : Nat) : Prop :=
  ∃ e : ConLecheX86.Prove.Env.EnvImg, HEq e env ∧ HtAt e w h

omit [XHost] in
theorem PlaceAt.get {W : KView} [XHost] {e : ConLecheX86.Prove.Env.EnvImg} {w : BitVec 64} {h : Nat}
    (hp : PlaceAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) e w h) : HtAt e w h := by
  obtain ⟨e', he, h'⟩ := hp
  obtain rfl := eq_of_heq he
  exact h'

def SlotsOf (env : V.Env) (sl : List (BitVec 64)) (i : Nat) (u : Bool) (hint : ReducibilityHint) (hd : Handle) : Prop :=
  sl.getD i 0#64 = BitVec.ofNat 64 hd ∧ sl.getD (2 + 3 * i) 0#64 = BitVec.ofNat 64 u.toNat ∧
    (u = true → BitVec.setWidth 32 (sl.getD (3 + 3 * i) 0#64) = BitVec.ofNat 32 (2 + 256 * hcode hint)) ∧
    (u = true → hcode hint = 2 → PlaceAt V env (sl.getD (4 + 3 * i) 0#64) (hht hint))

inductive Cut (V : KView) where
  | entry
  /-- the head walk of `a` at an application node (`rax`) -/
  | ha (sl : List (BitVec 64)) (cur : Nat)
  /-- the end of `a`'s walk: `rax` is `a`'s head -/
  | haDone (sl : List (BitVec 64)) (cur : Nat)
  | efA (sl : List (BitVec 64)) (cur nm us : Nat) (c : CInfoH) (φc : Nat)
  /-- the start of `b`'s walk: `a`'s part read, the fuel after `env_find` -/
  | hbS (sl : List (BitVec 64)) (ua : Bool) (hintA : ReducibilityHint) (hA φc : Nat)
  /-- the head walk of `b` at an application node: `a`'s part read, the fuel after `env_find`, the current handle -/
  | hb (sl : List (BitVec 64)) (ua : Bool) (hintA : ReducibilityHint) (hA φc cur : Nat)
  /-- the end of `b`'s walk: `rax` is `b`'s head -/
  | hbDone (sl : List (BitVec 64)) (ua : Bool) (hintA : ReducibilityHint) (hA φc cur : Nat)
  | efB (sl : List (BitVec 64)) (ua : Bool) (hintA : ReducibilityHint) (hA φc cur nm us : Nat) (c : CInfoH)
  /-- the dispatch: both parts read -/
  | disp (sl : List (BitVec 64)) (ua : Bool) (hintA : ReducibilityHint) (hA : Nat) (ub : Bool)
      (hintB : ReducibilityHint) (hB φc : Nat)
  | unfA (sl : List (BitVec 64)) (σc : RState) (xc : KImg V) (φc : Nat)
  | unfB (sl : List (BitVec 64)) (σc : RState) (xc : KImg V) (φc : Nat)
  | same (sl : List (BitVec 64)) (σc : RState) (xc : KImg V) (φc : Nat)
  | quick (sl : List (BitVec 64)) (σc : RState) (xc : KImg V) (φc p q : Nat)
  | out (sl : List (BitVec 64)) (σc : RState) (xc : KImg V) (φc : Nat) (v : DeltaStepH)

/-- The memory at every cut but the entry. -/
def CutMem (y : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (sl : List (BitVec 64)) (xc : KImg V)
    (φc : Nat) : SepProp :=
  FrameS ra t (t.regs.rsp.toBitVec - 104#64) sl ∗ ((KCells V y.S y.B xc ∗ KnotWords y.S y.lim φc y.e ∗
    memRegion y.lo ((t.regs.rsp.toBitVec - 104#64).toNat - y.lo.toNat)) ∗ R)

def cuts (n : Nat) (y : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab
    | .entry => "lazy_delta_step"
    | .ha .. => "lazy_delta_step__ha"
    | .haDone .. => "lazy_delta_step__ha_done"
    | .efA .. => "lazy_delta_step__ef_a0"
    | .hbS .. => "lazy_delta_step__hb_start"
    | .hb .. => "lazy_delta_step__hb"
    | .hbDone .. => "lazy_delta_step__hb_done"
    | .efB .. => "lazy_delta_step__ef_b0"
    | .disp .. => "lazy_delta_step__dispatch"
    | .unfA .. => "lazy_delta_step__unfold_a"
    | .unfB .. => "lazy_delta_step__unfold_b"
    | .same .. => "lazy_delta_step__same"
    | .quick .. => "lazy_delta_step__quick"
    | .out .. => "lazy_delta_step__out"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        (stepUC V K UW n).args y s ∧ (stepUC V K UW n).acc y s ∧ Kraken.X64.Stack.EntryAligned s
    | .ha sl cur => fun s => Com V n y t s ∧ sl.length = 8 ∧ s.regs.rbx.toBitVec.toNat = y.a.a ∧
        s.regs.rbp.toBitVec.toNat = y.a.b ∧ s.regs.rax.toBitVec.toNat = cur ∧
        Red.appFnS y.σ.store y.a.a = Red.appFnS y.σ.store cur ∧ LiveE y.σ.store cur ∧
        KRep V y.fe y.x y.σ ∧ KAcc V y.S y.B y.x ∧ ∃ f x, y.σ.store.viewE? cur = some (.app f x)
    | .haDone sl cur => fun s => Com V n y t s ∧ sl.length = 8 ∧ s.regs.rbx.toBitVec.toNat = y.a.a ∧
        s.regs.rbp.toBitVec.toNat = y.a.b ∧ s.regs.rax.toBitVec.toNat = cur ∧
        Red.appFnS y.σ.store y.a.a = some cur ∧ LiveE y.σ.store cur ∧
        KRep V y.fe y.x y.σ ∧ KAcc V y.S y.B y.x
    | .efA sl cur nm us _ φc => fun s => Com V n y t s ∧ sl.length = 8 ∧ s.regs.rbx.toBitVec.toNat = y.a.a ∧
        s.regs.rbp.toBitVec.toNat = y.a.b ∧ s.regs.rdi.toBitVec.toNat = nm ∧ sl.getD 0 0#64 = BitVec.ofNat 64 cur ∧ sl.getD 2 0#64 = 0#64 ∧
        Red.appFnS y.σ.store y.a.a = some cur ∧ LiveE y.σ.store cur ∧ y.σ.store.viewE? cur = some (.const nm us) ∧ φc = y.φ ∧
        KRep V y.fe y.x y.σ ∧ KAcc V y.S y.B y.x
    | .hbS sl ua hintA hA φc => fun s => Com V n y t s ∧ sl.length = 8 ∧ s.regs.rbx.toBitVec.toNat = y.a.a ∧
        s.regs.rbp.toBitVec.toNat = y.a.b ∧
        HeadIs y.fe y.σ y.a.a ua hintA hA ∧ SlotsOf V y.x.env sl 0 ua hintA hA ∧ φc ≤ y.φ ∧
        KRep V y.fe y.x y.σ ∧ KAcc V y.S y.B y.x
    | .hb sl ua hintA hA φc cur => fun s => Com V n y t s ∧ sl.length = 8 ∧ s.regs.rbx.toBitVec.toNat = y.a.a ∧
        s.regs.rbp.toBitVec.toNat = y.a.b ∧ s.regs.rax.toBitVec.toNat = cur ∧
        Red.appFnS y.σ.store y.a.b = Red.appFnS y.σ.store cur ∧ LiveE y.σ.store cur ∧
        HeadIs y.fe y.σ y.a.a ua hintA hA ∧ SlotsOf V y.x.env sl 0 ua hintA hA ∧ φc ≤ y.φ ∧
        KRep V y.fe y.x y.σ ∧ KAcc V y.S y.B y.x ∧ ∃ f x, y.σ.store.viewE? cur = some (.app f x)
    | .hbDone sl ua hintA hA φc cur => fun s => Com V n y t s ∧ sl.length = 8 ∧ s.regs.rbx.toBitVec.toNat = y.a.a ∧
        s.regs.rbp.toBitVec.toNat = y.a.b ∧ s.regs.rax.toBitVec.toNat = cur ∧
        Red.appFnS y.σ.store y.a.b = some cur ∧ LiveE y.σ.store cur ∧
        HeadIs y.fe y.σ y.a.a ua hintA hA ∧ SlotsOf V y.x.env sl 0 ua hintA hA ∧ φc ≤ y.φ ∧
        KRep V y.fe y.x y.σ ∧ KAcc V y.S y.B y.x
    | .efB sl ua hintA hA φc cur nm us _ => fun s => Com V n y t s ∧ sl.length = 8 ∧
        s.regs.rbx.toBitVec.toNat = y.a.a ∧ s.regs.rbp.toBitVec.toNat = y.a.b ∧ s.regs.rdi.toBitVec.toNat = nm ∧
        sl.getD 1 0#64 = BitVec.ofNat 64 cur ∧ sl.getD 5 0#64 = 0#64 ∧
        Red.appFnS y.σ.store y.a.b = some cur ∧ LiveE y.σ.store cur ∧ y.σ.store.viewE? cur = some (.const nm us) ∧
        HeadIs y.fe y.σ y.a.a ua hintA hA ∧ SlotsOf V y.x.env sl 0 ua hintA hA ∧ φc ≤ y.φ ∧
        KRep V y.fe y.x y.σ ∧ KAcc V y.S y.B y.x
    | .disp sl ua hintA hA ub hintB hB φc => fun s => Com V n y t s ∧ sl.length = 8 ∧
        s.regs.rbx.toBitVec.toNat = y.a.a ∧ s.regs.rbp.toBitVec.toNat = y.a.b ∧
        HeadIs y.fe y.σ y.a.a ua hintA hA ∧ SlotsOf V y.x.env sl 0 ua hintA hA ∧
        HeadIs y.fe y.σ y.a.b ub hintB hB ∧ SlotsOf V y.x.env sl 1 ub hintB hB ∧ φc ≤ y.φ ∧
        KRep V y.fe y.x y.σ ∧ KAcc V y.S y.B y.x
    | .unfA sl σc xc φc => fun s => Com V n y t s ∧ sl.length = 8 ∧ s.regs.rbx.toBitVec.toNat = y.a.a ∧
        s.regs.rbp.toBitVec.toNat = y.a.b ∧
        Mdl V K UW n y = contU (K y.fe n y.e) (UW y.e (K y.fe n y.e) y.fe) y.a.d y.a.a y.a.b σc ∧ Later V y σc xc φc ∧
        unfoldableHeadH y.fe y.a.a σc = .ok (true, σc)
    | .unfB sl σc xc φc => fun s => Com V n y t s ∧ sl.length = 8 ∧ s.regs.rbx.toBitVec.toNat = y.a.a ∧
        s.regs.rbp.toBitVec.toNat = y.a.b ∧
        Mdl V K UW n y = contV (K y.fe n y.e) (UW y.e (K y.fe n y.e) y.fe) y.a.d y.a.a y.a.b σc ∧ Later V y σc xc φc ∧
        unfoldableHeadH y.fe y.a.b σc = .ok (true, σc)
    | .same sl σc xc φc => fun s => Com V n y t s ∧ sl.length = 8 ∧ s.regs.rbx.toBitVec.toNat = y.a.a ∧
        s.regs.rbp.toBitVec.toNat = y.a.b ∧
        Mdl V K UW n y = contS (K y.fe n y.e) (UW y.e (K y.fe n y.e) y.fe) y.a.d y.a.a y.a.b σc ∧ Later V y σc xc φc ∧
        unfoldableHeadH y.fe y.a.a σc = .ok (true, σc) ∧ unfoldableHeadH y.fe y.a.b σc = .ok (true, σc)
    | .quick sl σc xc φc p q => fun s => Com V n y t s ∧ sl.length = 8 ∧ s.regs.rbx.toBitVec.toNat = p ∧
        s.regs.rbp.toBitVec.toNat = q ∧ LiveE σc.store p ∧ LiveE σc.store q ∧
        Mdl V K UW n y = deltaQuickHF2 (K y.fe n y.e) y.a.d p q σc ∧ Later V y σc xc φc
    | .out sl σc xc φc v => fun s => Com V n y t s ∧ sl.length = 8 ∧
        Mdl V K UW n y = .ok (v, σc) ∧ resStep v σc s ∧ Later V y σc xc φc
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((stepUC V K UW n).pre y t.noMem ∗ R))
    | .ha sl _ => fun _ => SepProp.Satisfies (CutMem V y R ra t sl y.x y.φ)
    | .haDone sl _ => fun _ => SepProp.Satisfies (CutMem V y R ra t sl y.x y.φ)
    | .efA sl _ _ _ _ φc => fun _ => SepProp.Satisfies (CutMem V y R ra t sl y.x φc)
    | .hbS sl _ _ _ φc => fun _ => SepProp.Satisfies (CutMem V y R ra t sl y.x φc)
    | .hb sl _ _ _ φc _ => fun _ => SepProp.Satisfies (CutMem V y R ra t sl y.x φc)
    | .hbDone sl _ _ _ φc _ => fun _ => SepProp.Satisfies (CutMem V y R ra t sl y.x φc)
    | .efB sl _ _ _ φc _ _ _ _ => fun _ => SepProp.Satisfies (CutMem V y R ra t sl y.x φc)
    | .disp sl _ _ _ _ _ _ φc => fun _ => SepProp.Satisfies (CutMem V y R ra t sl y.x φc)
    | .unfA sl _ xc φc => fun _ => SepProp.Satisfies (CutMem V y R ra t sl xc φc)
    | .unfB sl _ xc φc => fun _ => SepProp.Satisfies (CutMem V y R ra t sl xc φc)
    | .same sl _ xc φc => fun _ => SepProp.Satisfies (CutMem V y R ra t sl xc φc)
    | .quick sl _ xc φc _ _ => fun _ => SepProp.Satisfies (CutMem V y R ra t sl xc φc)
    | .out sl _ xc φc _ => fun _ => SepProp.Satisfies (CutMem V y R ra t sl xc φc)
  meas
    | .entry => fun _ => 2 ^ 34
    | .ha _ cur => fun _ => 2 ^ 33 + 2 + cur
    | .haDone _ cur => fun _ => 2 ^ 33 + 1 + cur
    | .efA _ cur _ _ _ _ => fun _ => 2 ^ 33 + cur
    | .hbS .. => fun _ => 2 ^ 33
    | .hb _ _ _ _ _ cur => fun _ => 5 + cur
    | .hbDone _ _ _ _ _ cur => fun _ => 4 + cur
    | .efB _ _ _ _ _ cur _ _ _ => fun _ => 3 + cur
    | .disp .. => fun _ => 3
    | .unfA .. => fun _ => 2
    | .unfB .. => fun _ => 2
    | .same .. => fun _ => 2
    | .quick .. => fun _ => 1
    | .out .. => fun _ => 0

end Cuts

/-! ## Frame lemmas -/

section FrameLemmas

theorem words_region (a : BitVec 64) (ws : List (BitVec 64)) (h : 8 * ws.length ≤ 2 ^ 64) :
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length) := by
  induction ws generalizing a with
  | nil =>
    rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact SepProp.entails_refl _
  | cons w ws ih =>
    have hl : 8 * (w :: ws).length = 8 + 8 * ws.length := by simp only [List.length_cons]; omega
    have h' : 8 * ws.length ≤ 2 ^ 64 := by rw [hl] at h; omega
    rw [pointsToWords64_cons, hl, memRegion_split a 8 _ (by omega)]
    exact sepConj_mono (pointsTo64_memRegion _ _) (ih _ h')

/-- The stack area below the return cell at `b + 104`: the frame of 104 bytes (eight slots, the unused slot, the four
saved registers) above the area left below `b`. -/
theorem frame_region {lo b : BitVec 64} (h1 : lo.toNat ≤ b.toNat) (h2 : b.toNat + 112 ≤ 2 ^ 64) :
    memRegion lo ((b + 104#64).toNat - lo.toNat) = memRegion b 64 ∗ (memRegion (b + 64#64) 8 ∗
      (memRegion (b + 72#64) 8 ∗ (memRegion (b + 80#64) 8 ∗ (memRegion (b + 88#64) 8 ∗
        (memRegion (b + 96#64) 8 ∗ memRegion lo (b.toNat - lo.toNat)))))) := by
  have hb : (b + 104#64).toNat = b.toNat + 104 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [memRegion_split_below (n := 104) (by omega)]
  have e0 : b + 104#64 - BitVec.ofNat 64 104 = b := by bv_omega
  rw [e0, show (104 : Nat) = 64 + 40 from rfl, memRegion_split _ 64 40 (by decide),
    show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : b + BitVec.ofNat 64 64 = b + 64#64 := rfl
  have e2 : b + 64#64 + BitVec.ofNat 64 8 = b + 72#64 := by bv_omega
  have e3 : b + 72#64 + BitVec.ofNat 64 8 = b + 80#64 := by bv_omega
  have e4 : b + 80#64 + BitVec.ofNat 64 8 = b + 88#64 := by bv_omega
  have e5 : b + 88#64 + BitVec.ofNat 64 8 = b + 96#64 := by bv_omega
  have e6 : (b + 104#64).toNat - (64 + (8 + (8 + (8 + (8 + 8))))) - lo.toNat = b.toNat - lo.toNat := by omega
  rw [e1, e2, e3, e4, e5, e6]
  simp only [sepConj_assoc]

/-- **The memory at the return**: the frame's cells given back to the stack area, the return cell as a region. -/
theorem ret_mem {m : DataMem} {b lo ra v1 v2 v3 v4 : BitVec 64} {sl : List (BitVec 64)} {A B R : SepProp}
    (hl : sl.length = 8) (h1 : lo.toNat ≤ b.toNat) (h2 : b.toNat + 112 ≤ 2 ^ 64)
    (hm : m ⊨ (((b + 104#64) ↦₆₄ ra) ∗ ((b + 96#64) ↦₆₄ v1) ∗ ((b + 88#64) ↦₆₄ v2) ∗ ((b + 80#64) ↦₆₄ v3) ∗
      ((b + 72#64) ↦₆₄ v4) ∗ memRegion (b + 64#64) 8 ∗ (b ↦₆₄* sl)) ∗
      ((A ∗ B ∗ memRegion lo (b.toNat - lo.toNat)) ∗ R)) :
    m ⊨ memRegion (b + 104#64) 8 ∗ ((A ∗ B ∗ emp ∗ memRegion lo ((b + 104#64).toNat - lo.toNat)) ∗ R) := by
  rw [frame_region h1 h2]
  have hw := words_region b sl (by omega)
  rw [hl] at hw
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (SepProp.entails_refl _) hw)))))) (SepProp.entails_refl _)) ?_
  simp only [emp_sepConj]
  xent

end FrameLemmas

/-- `scallK hc with y (frame := f)`: a call to a function in the knot form (`wpS_callK`). -/
syntax "scallK " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| scallK $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F7.wpS_callK _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

theorem toNat_shl_or {A B : BitVec 64} (ha : A.toNat < 2 ^ 32) (hb : B.toNat < 2 ^ 32) :
    (B <<< 32 ||| A).toNat = A.toNat + B.toNat * 2 ^ 32 := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have e := Nat.shiftLeft_add_eq_or_of_lt ha B.toNat
  rw [Nat.shiftLeft_eq] at e
  rw [← e]; omega

theorem ob_one {r : BitVec 64} {o : Option Bool} (h : r.toNat = ConLecheX86.Prove.F7.obCode o) (h1 : BitVec.setWidth 32 r = 1#32) :
    o = some true := by
  have := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_setWidth, h, BitVec.toNat_ofNat] at this
  rcases o with _ | _ | _ <;> simp_all [ConLecheX86.Prove.F7.obCode]

theorem ob_zero {r : BitVec 64} {o : Option Bool} (h : r.toNat = ConLecheX86.Prove.F7.obCode o) (h1 : BitVec.setWidth 32 r = 0#32) :
    o = some false := by
  have := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_setWidth, h, BitVec.toNat_ofNat] at this
  rcases o with _ | _ | _ <;> simp_all [ConLecheX86.Prove.F7.obCode]

theorem ob_two {r : BitVec 64} {o : Option Bool} (h : r.toNat = ConLecheX86.Prove.F7.obCode o)
    (h1 : (BitVec.setWidth 32 r == 1#32) = false) (h0 : (BitVec.setWidth 32 r == 0#32) = false) : o = none := by
  rcases o with _ | _ | _
  · rfl
  · exfalso; simp only [beq_eq_false_iff_ne, ne_eq] at h0; apply h0
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, h, BitVec.toNat_ofNat]; rfl
  · exfalso; simp only [beq_eq_false_iff_ne, ne_eq] at h1; apply h1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, h, BitVec.toNat_ofNat]; rfl

/-- A live handle is not 0. -/
theorem LiveE.ne0 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) : h ≠ 0 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  have := span_of_viewE hok hv
  omega

theorem resOHs_zero {v : Option Handle} {σ : RState} {s : MachineData} {img : StoreImg2}
    (hok : StoreImgOK2 σ.store img) (h : resOH v σ s) (h0 : s.regs.rax.toBitVec = 0#64) : v = none := by
  rcases v with _ | w
  · rfl
  · exfalso
    obtain ⟨h1, h2⟩ := h
    rw [h0] at h1
    exact LiveE.ne0 hok h2 (by simpa using h1.symm)

/-- An optional handle answer that `testl %eax, %eax` finds zero is `none` (a live handle is at least 1 and below
`2^32`). -/
theorem resOHs_zero32 {v : Option Handle} {σ : RState} {s : MachineData} {img : StoreImg2}
    (hok : StoreImgOK2 σ.store img) (h : resOH v σ s) (h0 : BitVec.setWidth 32 s.regs.rax.toBitVec = 0#32) :
    v = none := by
  rcases v with _ | w
  · rfl
  · exfalso
    obtain ⟨h1, h2⟩ := h
    have h32 : @LT.lt Nat instLTNat w (2 ^ 32) := h2.lt32 hok.wf
    have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_setWidth, h1, BitVec.toNat_ofNat] at this
    exact LiveE.ne0 hok h2 (by omega)

/-- An optional handle answer that `testl %eax, %eax` finds nonzero is a live handle. -/
theorem resOHs_ne32 {v : Option Handle} {σ : RState} {s : MachineData}
    (h : resOH v σ s) (h0 : (BitVec.setWidth 32 s.regs.rax.toBitVec == 0#32) = false) :
    ∃ w, v = some w ∧ s.regs.rax.toBitVec.toNat = w ∧ LiveE σ.store w := by
  rcases v with _ | w
  · exfalso
    have h1 : s.regs.rax.toBitVec.toNat = 0 := h
    have : s.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h1)
    rw [this] at h0; simp at h0
  · exact ⟨w, rfl, h.1, h.2⟩

theorem resOHs_ne {v : Option Handle} {σ : RState} {s : MachineData}
    (h : resOH v σ s) (h0 : (s.regs.rax.toBitVec == 0#64) = false) :
    ∃ w, v = some w ∧ s.regs.rax.toBitVec.toNat = w ∧ LiveE σ.store w := by
  rcases v with _ | w
  · exfalso
    have h1 : s.regs.rax.toBitVec.toNat = 0 := h
    have : s.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h1)
    rw [this] at h0; simp at h0
  · exact ⟨w, rfl, h.1, h.2⟩

/-! ## The unfolding's answer -/

/-- The unfolding's answer that `testq %rax, %rax` finds zero is no answer. -/
theorem uwOut_zero {o : Option (H × Nat)} {σ : RState} {img : StoreImg2} (hok : StoreImgOK2 σ.store img) {s : MachineData} (h : resUW o σ s)
    (hz : s.regs.rax.toBitVec = 0#64) : o = none := by
  cases o with
  | none => rfl
  | some p => exact absurd (resOHs_zero hok (v := some p.1) h hz) (by simp)

/-- The unfolding's answer that `testq %rax, %rax` finds nonzero is a live handle, with a number. -/
theorem uwOut_ne {o : Option (H × Nat)} {σ : RState} {s : MachineData} (h : resUW o σ s) (hnz : (s.regs.rax.toBitVec == 0#64) = false) :
    ∃ h' j, o = some (h', j) ∧ s.regs.rax.toBitVec.toNat = h' ∧ LiveE σ.store h' := by
  cases o with
  | none =>
    obtain ⟨_, h', -⟩ := resOHs_ne (v := none) (σ := σ) h hnz
    cases h'
  | some p =>
    obtain ⟨q, h', hr, hl⟩ := resOHs_ne (v := some p.1) h hnz
    cases h'
    exact ⟨p.1, p.2, rfl, hr, hl⟩

theorem list8 {sl : List (BitVec 64)} (h : sl.length = 8) :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7, sl = [v0, v1, v2, v3, v4, v5, v6, v7] := by
  match sl, h with
  | [v0, v1, v2, v3, v4, v5, v6, v7], _ => exact ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩

/-! ## The regions -/

theorem headIsProj_tag {σ : RState} {a hd : Handle} {v : NodeE} (hh : Red.appFnS σ.store a = some hd)
    (hv : σ.store.viewE? hd = some v) : headIsProjH a σ = .ok ((tagOf (.e v) == 11), σ) := by
  rw [headIsProj_run hh hv]; cases v <;> rfl

/-- The low halves of two words that hold handles below `2^32` agree iff the handles do. -/
theorem lo32_eq_iff {x y : BitVec 64} {a b : Nat} (hx : x.toNat = a) (hy : y.toNat = b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : BitVec.setWidth 32 x = BitVec.setWidth 32 y ↔ a = b := by
  constructor
  · intro h; have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth] at this; omega
  · intro h; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega

/-- An unfoldable head is a constant. -/
theorem head_const_of_unf {fe : EnvV} {σ : RState} {a hd : Handle} {v : NodeE}
    (hh : Red.appFnS σ.store a = some hd) (hv : σ.store.viewE? hd = some v)
    (hu : unfoldableHeadH fe a σ = .ok (true, σ)) : ∃ nm us, v = .const nm us := by
  cases v
  case const nm us => exact ⟨nm, us, rfl⟩
  all_goals
    have := (head_nonconst (fe := fe) hh hv (by intro nm us h; cases h)).1
    rw [hu] at this; cases this

/-- The name of a constant node is a smaller handle. -/
theorem const_name_lt {st : Store} (hwf : st.WF) {h nm us : Handle} (hv : st.viewE? h = some (.const nm us)) :
    nm < h := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  have h0 := ConLecheX86.Link.decodeE_of_view hwf hv
  rw [hE] at h0
  obtain ⟨N, U, -, -, rfl⟩ := ConLecheX86.Link.opt2_eq_some.mp h0.symm
  obtain ⟨nh, ush, hv', hlt, -⟩ := ConLecheX86.Link.decodeE_const_inv hE
  rw [hv] at hv'; cases hv'; exact hlt

/-- `sameConstHeadsH` as the text computes it: both applications (tag 5) and the heads' names equal. -/
theorem sch_run {σ : RState} (hwf : σ.store.WF) {a b hA hB n₁ n₂ us₁ us₂ : Handle} {wa wb : NodeE}
    (hva : σ.store.viewE? a = some wa) (hvb : σ.store.viewE? b = some wb)
    (hha : Red.appFnS σ.store a = some hA) (hhb : Red.appFnS σ.store b = some hB)
    (hcA : σ.store.viewE? hA = some (.const n₁ us₁)) (hcB : σ.store.viewE? hB = some (.const n₂ us₂)) :
    sameConstHeadsH a b σ = .ok ((tagOf (.e wa) == 5 && tagOf (.e wb) == 5 && (n₁ == n₂)), σ) := by
  have ea : viewE a σ = .ok (wa, σ) := ConLecheX86.Link.viewE_ok.mpr ⟨hva, rfl⟩
  have eb : viewE b σ = .ok (wb, σ) := ConLecheX86.Link.viewE_ok.mpr ⟨hvb, rfl⟩
  unfold sameConstHeadsH
  refine (ConLecheX86.Prove.F7.RM.bind_ok ea).trans ((ConLecheX86.Prove.F7.RM.bind_ok eb).trans ?_)
  cases wa <;> cases wb <;> try rfl
  rename_i f₁ x₁ f₂ x₂
  have h1 := (head_app hwf hva).1
  have h2 := (head_app hwf hvb).1
  rw [hha] at h1; rw [hhb] at h2
  exact (ConLecheX86.Prove.F7.RM.bind_ok (headView_run h1.symm hcA)).trans
    ((ConLecheX86.Prove.F7.RM.bind_ok (headView_run h2.symm hcB)).trans rfl)

theorem ult_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).ult (BitVec.ofNat 64 y) = decide (x < y) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem ofNat64_inj {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 x = BitVec.ofNat 64 y ↔ x = y := by
  constructor
  · intro h; have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this; exact this
  · intro h; rw [h]

theorem ofNat32_inj {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    BitVec.ofNat 32 x = BitVec.ofNat 32 y ↔ x = y := by
  constructor
  · intro h; have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this; exact this
  · intro h; rw [h]

theorem lo32_of_toNat {x : BitVec 64} {v : Nat} (h : x.toNat = v) (hv : v < 2 ^ 32) :
    BitVec.setWidth 32 x = BitVec.ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h]

theorem ha_viewE_const2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h n us : Nat}
    (hv : st.viewE? h = some (.const n us)) :
    (∃ v, st.node? n = some (.n v)) ∧ (∃ l, st.viewLs? us = some l) ∧ n < 2 ^ 32 ∧ us < 2 ^ 32 ∧
      u64At img.us (h + 2) = pack n us := by
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hok.wf hv
  rw [ConLecheX86.Link.decodeE_of_view hok.wf hv] at hd
  simp only at hd
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨nm, ls, hn, hls, -⟩ := ConLecheX86.Link.opt2_eq_some.1 hE
  have hnn : ∃ v, st.viewN? n = some v := by
    rw [Store.decodeN] at hn
    cases hvn : st.viewN? n with
    | none => rw [hvn] at hn; cases hn
    | some v => exact ⟨v, rfl⟩
  have hll : ∃ l, st.viewLs? us = some l := by
    rw [Store.decodeLs] at hls
    cases hvl : st.viewLs? us with
    | none => rw [hvl] at hls; cases hls
    | some l => exact ⟨l, rfl⟩
  obtain ⟨vn, hvn⟩ := hnn
  obtain ⟨l, hvl⟩ := hll
  have hnd : st.node? n = some (.n vn) := ConLecheX86.Link.node?_of_viewN hvn
  have hld : st.node? us = some (.ls l) := ConLecheX86.Link.node?_of_viewLs hvl
  have hn32 : n < 2 ^ 32 := (ConLecheX86.Prove.Store.handle_bounds hok.wf hnd).2
  have hus32 : us < 2 ^ 32 := (ConLecheX86.Prove.Store.handle_bounds hok.wf hld).2
  refine ⟨⟨vn, hnd⟩, ⟨l, hvl⟩, hn32, hus32, ?_⟩
  obtain ⟨ent, he, hnd⟩ := ConLecheX86.Prove.F7.viewE_entry hv
  have hf := (hok.arena.node h ent he).2
  rw [hnd] at hf
  exact hf

/-! ## Byte tests and slot facts -/

/-- The tag byte of a live node, as `cmpb` reads it: the low byte of its header unit. -/
theorem tag8 {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) : BitVec.setWidth 8 (ws.getD h 0#32) = BitVec.ofNat 8 (tagOf (.e v)) := by
  have h32 := ConLecheX86.F2.Prove.F7.QuickDefeq.tag32 har hv
  have hlt := ConLecheX86.F2.Prove.F7.QuickDefeq.tagOf_lt (.e v)
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h32
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this ⊢
  omega

/-- Two 8-bit tags agree iff the tags do (both below 32). -/
theorem tag8_eq_iff (v : Node) (c : Nat) (hc : c < 32) :
    BitVec.ofNat 8 (tagOf v) = BitVec.ofNat 8 c ↔ tagOf v = c := by
  have := ConLecheX86.F2.Prove.F7.QuickDefeq.tagOf_lt v
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
  · intro h; rw [h]

/-- A tag byte equal to `c` (below 32): the node's tag is `c`. -/
theorem tag8_eq {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) {c : Nat} (hc : c < 32)
    (hb : BitVec.setWidth 8 (ws.getD h 0#32) = BitVec.ofNat 8 c) : tagOf (.e v) = c := by
  have hlt := ConLecheX86.F2.Prove.F7.QuickDefeq.tagOf_lt (.e v)
  rw [tag8 har hv] at hb
  have := congrArg BitVec.toNat hb
  simp only [BitVec.toNat_ofNat] at this
  omega

/-- A tag byte other than `c`: the node's tag is not `c`. -/
theorem tag8_ne {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) {c : Nat}
    (hb : (BitVec.setWidth 8 (ws.getD h 0#32) == BitVec.ofNat 8 c) = false) : tagOf (.e v) ≠ c := by
  intro he
  rw [tag8 har hv, he] at hb
  simp at hb

/-- A live node whose tag byte is 5 is an application. -/
theorem isApp_of_tag8 {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Nat} (hl : LiveE st h)
    (hb : BitVec.setWidth 8 (ws.getD h 0#32) = 5#8) : ∃ f x, st.viewE? h = some (.app f x) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  have h5 := tag8_eq har hv (by decide : 5 < 32) hb
  cases v <;> first | exact ⟨_, _, hv⟩ | (exfalso; simp only [tagOf] at h5 <;> omega)

/-- A live node whose tag byte is not 5 is not an application. -/
theorem notApp_of_tag8 {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Nat} (hl : LiveE st h)
    (hb : (BitVec.setWidth 8 (ws.getD h 0#32) == 5#8) = false) : ∀ f x, st.viewE? h ≠ some (.app f x) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  have h5 := tag8_ne har hv hb
  intro f x he
  rw [hv] at he
  cases he
  exact h5 rfl

/-- The low byte of a word, as `cmpb` of the word's first byte reads it. -/
theorem byte8 (w : BitVec 64) : BitVec.setWidth 8 w = BitVec.ofNat 8 (fld w 0 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Store.fld, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.pow_zero, Nat.div_one]
  omega

/-- The slots of a side whose `u` slot is 0. -/
theorem slots_false {V : KView} {env : V.Env} {sl : List (BitVec 64)} {i : Nat} {hint : ReducibilityHint} {hd : Handle}
    (h0 : sl.getD i 0#64 = BitVec.ofNat 64 hd) (h2 : sl.getD (2 + 3 * i) 0#64 = 0#64) :
    SlotsOf V env sl i false hint hd :=
  ⟨h0, h2, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

theorem slots_true {V : KView} {env : V.Env} {sl : List (BitVec 64)} {i : Nat} {hint : ReducibilityHint} {hd : Handle}
    (h0 : sl.getD i 0#64 = BitVec.ofNat 64 hd) (h2 : sl.getD (2 + 3 * i) 0#64 = 1#64)
    (h3 : BitVec.setWidth 32 (sl.getD (3 + 3 * i) 0#64) = BitVec.ofNat 32 (2 + 256 * hcode hint))
    (h4 : hcode hint = 2 → PlaceAt V env (sl.getD (4 + 3 * i) 0#64) (hht hint)) :
    SlotsOf V env sl i true hint hd :=
  ⟨h0, h2, fun _ => h3, fun _ => h4⟩

/-- Two different application nodes: `quick_defeq`'s answer is `none`, the state kept (the text's skip). -/
theorem qd_app_app {k : KnotH} {d a b : Nat} {σ : RState} (hne : a ≠ b)
    (ha : ∃ f x, σ.store.viewE? a = some (.app f x)) (hb : ∃ f x, σ.store.viewE? b = some (.app f x)) : quickDefEqHF2 k d a b σ = .ok (none, σ) := by
  obtain ⟨f₁, x₁, ha⟩ := ha
  obtain ⟨f₂, x₂, hb⟩ := hb
  exact ConLecheX86.F2.Prove.F7.QuickDefeq.qd_none hne ha hb (Or.inl ⟨rfl, Or.inl rfl⟩)
end

end ConLecheX86.F2.Prove.F7.Step
