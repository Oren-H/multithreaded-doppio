import ConLecheX86.F2.Prove.F7.QuickDefeq
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.RangeCK
import ConLecheX86.F2.Prove.F7.CtxK
import ConLecheX86.F2.Prove.F7.CtxU
import ConLecheX86.F2.Prove.Env.Base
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
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

syntax "xcallB2 " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallB2 $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.F2.Prove.F7.wpS_callK _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

namespace ConLecheX86.F2.Prove.F7.Binders
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.Binders

open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm

/-- `defeq_binders:` (16 instructions). -/
def b0 : Program := ⸨prog|
defeq_binders:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $56, %rsp
  movq %rsp, %rbp
  movq %rdx, 0(%rbp)
  movzbl 0(%r15,%rdi,4), %r8d
  movq %r8, 8(%rbp)
  movq %rdi, 16(%rbp)
  movq %rsi, 24(%rbp)
  movl $1, %r12d
  movq %rdi, %rax
  movq %rsi, %rcx⸩

/-- `defeq_binders__count:` (12 instructions). -/
def b1 : Program := ⸨prog|
defeq_binders__count:
  movl 8(%r15,%rax,4), %r9d
  movl 8(%r15,%rcx,4), %r10d
  movzbl 0(%r15,%r9,4), %r11d
  cmpl %r8d, %r11d
  jne defeq_binders__counted
  movzbl 0(%r15,%r10,4), %r11d
  cmpl %r8d, %r11d
  jne defeq_binders__counted
  movq %r9, %rax
  movq %r10, %rcx
  addq $1, %r12
  jmp defeq_binders__count⸩

/-- `defeq_binders__counted:` (2 instructions). -/
def b2 : Program := ⸨prog|
defeq_binders__counted:
  leaq 15(,%r12,4), %rcx
  andq $-16, %rcx⸩

/-- `defeq_binders__room:` (14 instructions). -/
def b3 : Program := ⸨prog|
defeq_binders__room:
  movq %rsp, %rax
  subq 56(%r14), %rax
  jb cl_exhausted
  cmpq %rcx, %rax
  jb cl_exhausted
  subq %rcx, %rsp
  movq %rsp, %rbx
  xorl %r13d, %r13d
  movl 4(%r15,%rsi,4), %eax
  movq %rax, 32(%rbp)
  movl 4(%r15,%rdi,4), %ecx
  cmpl %eax, %ecx
  je defeq_binders__mkfv
  movq %rcx, %rdi⸩

/-- `defeq_binders__dom_cmp:` (6 instructions). -/
def b4 : Program := ⸨prog|
defeq_binders__dom_cmp:
  movq 32(%rbp), %rsi
  movq 0(%rbp), %rdx
  addq %r13, %rdx
  callq defeq
  testl %eax, %eax
  je defeq_binders__false⸩

/-- `defeq_binders__mkfv:` (18 instructions). -/
def b5 : Program := ⸨prog|
defeq_binders__mkfv:
  movq 0(%rbp), %rdi
  addq %r13, %rdi
  movq 32(%rbp), %rsi
  xorl %edx, %edx
  callq ctx_open
  movl %eax, (%rbx,%r13,4)
  subq $1, 64(%r14)
  jb cl_exhausted
  leaq 1(%r13), %rax
  cmpq %r12, %rax
  je defeq_binders__inner
  movq 16(%rbp), %rcx
  movl 8(%r15,%rcx,4), %ecx
  movq %rcx, 16(%rbp)
  movq 24(%rbp), %rcx
  movl 8(%r15,%rcx,4), %ecx
  movq %rcx, 24(%rbp)
  movq %rax, %r13⸩

/-- `defeq_binders__inst_dom2:` (18 instructions). -/
def b6 : Program := ⸨prog|
defeq_binders__inst_dom2:
  movq 24(%rbp), %rax
  movl 4(%r15,%rax,4), %edi
  leaq (%rbx,%r13,4), %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_c
  movq %rax, 32(%rbp)
  movq 16(%rbp), %rcx
  movl 4(%r15,%rcx,4), %edi
  movq 24(%rbp), %rcx
  cmpl 4(%r15,%rcx,4), %edi
  je defeq_binders__mkfv
  leaq (%rbx,%r13,4), %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_c
  movq %rax, %rdi
  jmp defeq_binders__dom_cmp⸩

/-- `defeq_binders__inner:` (47 instructions). -/
def b7 : Program := ⸨prog|
defeq_binders__inner:
  movq %rax, %r13
  movq 16(%rbp), %rax
  movl 8(%r15,%rax,4), %edi
  leaq (%rbx,%r13,4), %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_c
  movq %rax, 32(%rbp)
  movq 24(%rbp), %rax
  movl 8(%r15,%rax,4), %edi
  leaq (%rbx,%r13,4), %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_c
  movq %rax, 40(%rbp)
  movq %rax, %rsi
  movq 32(%rbp), %rdi
  movq 0(%rbp), %rdx
  addq %r13, %rdx
  callq defeq
  testl %eax, %eax
  je defeq_binders__false
  cmpq $6, 8(%rbp)
  jne defeq_binders__true
  movq 32(%rbp), %rdi
  xorl %esi, %esi
  movq 0(%rbp), %rdx
  addq %r13, %rdx
  callq infer
  movq %rax, 32(%rbp)
  movq 40(%rbp), %rdi
  xorl %esi, %esi
  movq 0(%rbp), %rdx
  addq %r13, %rdx
  callq infer
  movq %rax, %rsi
  movq 32(%rbp), %rdi
  movq 0(%rbp), %rdx
  addq %r13, %rdx
  callq defeq
  movq %rbp, %rsp
  addq $56, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `defeq_binders__true:` (8 instructions). -/
def b8 : Program := ⸨prog|
defeq_binders__true:
  movl $1, %eax
  movq %rbp, %rsp
  addq $56, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `defeq_binders__false:` (1 instructions). -/
def b9 : Program := ⸨prog|
defeq_binders__false:
  xorl %eax, %eax⸩

/-- `defeq_binders__out:` (7 instructions). -/
def b10 : Program := ⸨prog|
defeq_binders__out:
  movq %rbp, %rsp
  addq $56, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10

/-! ## The model: the binder kind, `binderPairH?` on two nodes, the levels left -/

/-- The binder node of kind `lam` (`true`: λ, tag 6; `false`: ∀, tag 7). -/
def bv : Bool → H → H → NodeE
  | true, t, b => .lam t b
  | false, t, b => .forallE t b

/-- The tag of the binder kind. -/
def tagB : Bool → Nat
  | true => 6
  | false => 7

/-- What `binderPairH? lam` answers on two nodes. -/
def bpN : Bool → NodeE → NodeE → Option (H × H × H × H)
  | true, .lam t1 b1, .lam t2 b2 => some (t1, b1, t2, b2)
  | false, .forallE t1 b1, .forallE t2 b2 => some (t1, b1, t2, b2)
  | _, _, _ => none

theorem bpN_bv (lam : Bool) (t1 b1 t2 b2 : H) : bpN lam (bv lam t1 b1) (bv lam t2 b2) = some (t1, b1, t2, b2) := by
  cases lam <;> rfl

theorem tagOf_bv (lam : Bool) (t b : H) : tagOf (.e (bv lam t b)) = tagB lam := by
  cases lam <;> rfl

theorem bv_of_tag {v : NodeE} {lam : Bool} (h : tagOf (.e v) = tagB lam) : ∃ t b, v = bv lam t b := by
  cases lam <;> cases v <;> first | exact ⟨_, _, rfl⟩ | nomatch h

theorem bpN_none {lam : Bool} {va vb : NodeE} (h : ¬ (tagOf (.e va) = tagB lam ∧ tagOf (.e vb) = tagB lam)) :
    bpN lam va vb = none := by
  cases lam <;> cases va <;> cases vb <;> first | rfl | exact absurd ⟨rfl, rfl⟩ h

theorem bpH_ok {lam : Bool} {a b : H} {va vb : NodeE} {σ : RState} (ha : σ.store.viewE? a = some va)
    (hb : σ.store.viewE? b = some vb) : binderPairH? lam a b σ = .ok (bpN lam va vb, σ) := by
  show (viewE a >>= _) σ = _
  rw [RM.bind_ok (ConLecheX86.Link.viewE_ok.mpr ⟨ha, rfl⟩)]
  show (viewE b >>= _) σ = _
  rw [RM.bind_ok (ConLecheX86.Link.viewE_ok.mpr ⟨hb, rfl⟩)]
  cases lam <;> cases va <;> cases vb <;> rfl

/-- The levels left below two bodies: `n` more pairs of binders of the kind, then a pair that is not. -/
def Rest (st : Store) (lam : Bool) : Nat → H → H → Prop
  | 0, b1, b2 => ∃ v1 v2, st.viewE? b1 = some v1 ∧ st.viewE? b2 = some v2 ∧ bpN lam v1 v2 = none
  | n + 1, b1, b2 => ∃ t1 c1 t2 c2, st.viewE? b1 = some (bv lam t1 c1) ∧ st.viewE? b2 = some (bv lam t2 c2) ∧
      Rest st lam n c1 c2

theorem Rest.ext {st st' : Store} (hx : ExtC st st') {lam : Bool} : ∀ {n : Nat} {b1 b2 : H},
    Rest st lam n b1 b2 → Rest st' lam n b1 b2
  | 0, _, _, ⟨v1, v2, h1, h2, h3⟩ => ⟨v1, v2, hx.viewE? h1, hx.viewE? h2, h3⟩
  | _ + 1, _, _, ⟨t1, c1, t2, c2, h1, h2, h3⟩ => ⟨t1, c1, t2, c2, hx.viewE? h1, hx.viewE? h2, Rest.ext hx h3⟩

theorem dbH_succ (k : KnotH) (lam : Bool) (F D : Nat) (fvs : Array H) (ty₁ body₁ ty₂ body₂ : H) :
    defeqBindersHF2 k lam (F+1) D fvs ty₁ body₁ ty₂ body₂ = ConLecheX86.Model.M3c.defeqBindersH._fF2 k lam (F+1)
    (Nat.brecOn.go (motive := fun _ => Nat → Array H → H → H → H → H → RM Bool) F (ConLecheX86.Model.M3c.defeqBindersH._fF2 k lam))
    D fvs ty₁ body₁ ty₂ body₂ := by
  delta defeqBindersHF2
  rfl

theorem dbH_zero (k : KnotH) (lam : Bool) (D : Nat) (fvs : Array H) (ty₁ body₁ ty₂ body₂ : H) :
    defeqBindersHF2 k lam 0 D fvs ty₁ body₁ ty₂ body₂ = ConLecheX86.Model.M3c.defeqBindersH._fF2 k lam 0
    PUnit.unit D fvs ty₁ body₁ ty₂ body₂ := by
  delta defeqBindersHF2
  rfl

/-- What a level does behind its opening. -/
noncomputable def level (k : KnotH) (lam : Bool) (fuel D : Nat) (fvs : Array H) (body₁ body₂ fv : H) : RM Bool := do
  match fuel, ← binderPairH? lam body₁ body₂ with
  | F + 1, some (t1, b1, t2, b2) => defeqBindersHF2 k lam F (D + 1) (fvs.push fv) t1 b1 t2 b2
  | _, _ => do
    let b₁ ← Red.instRevF2 body₁ (fvs.push fv)
    let b₂ ← Red.instRevF2 body₂ (fvs.push fv)
    defeqBindersInnerH k lam D b₁ b₂

/-- A level whose domains are equal: its variable opened, then the rest. -/
theorem dbH_open {k : KnotH} {lam : Bool} {fuel D : Nat} {fvs : Array H} {ty₁ body₁ ty₂ body₂ dom₂ : H} {σ σ1 σ2 : RState}
    (h1 : (Red.instRevF2 ty₂ fvs : RM H) σ = .ok (dom₂, σ1)) (h2 : defeqDomainHF2 k D fvs ty₁ ty₂ dom₂ σ1 = .ok (true, σ2)) :
    defeqBindersHF2 k lam fuel D fvs ty₁ body₁ ty₂ body₂ σ = withOpenG opF2 D dom₂ (level k lam fuel D fvs body₁ body₂) true σ2 := by
  cases fuel with
  | zero =>
    rw [dbH_zero]
    show (Red.instRevF2 ty₂ fvs >>= _) σ = _
    rw [RM.bind_ok h1]
    show (defeqDomainHF2 k D fvs ty₁ ty₂ dom₂ >>= _) σ1 = _
    rw [RM.bind_ok h2]
    refine congrArg (fun b => withOpenG opF2 D dom₂ b true σ2) (funext fun fv => ?_)
    refine congrArg (fun g => binderPairH? lam body₁ body₂ >>= g) (funext fun r => ?_)
    cases r <;> rfl
  | succ F =>
    rw [dbH_succ]
    show (Red.instRevF2 ty₂ fvs >>= _) σ = _
    rw [RM.bind_ok h1]
    show (defeqDomainHF2 k D fvs ty₁ ty₂ dom₂ >>= _) σ1 = _
    rw [RM.bind_ok h2]
    refine congrArg (fun b => withOpenG opF2 D dom₂ b true σ2) (funext fun fv => ?_)
    refine congrArg (fun g => binderPairH? lam body₁ body₂ >>= g) (funext fun r => ?_)
    rcases r with _ | ⟨t1, b1, t2, b2⟩
    · rfl
    · show _ = defeqBindersHF2 k lam F (D + 1) (fvs.push fv) t1 b1 t2 b2
      delta defeqBindersHF2
      rfl

theorem level_some {k : KnotH} {lam : Bool} {F D : Nat} {fvs : Array H} {body₁ body₂ fv t1 b1 t2 b2 : H} {σ σ1 : RState}
    (h : binderPairH? lam body₁ body₂ σ = .ok (some (t1, b1, t2, b2), σ1)) :
    level k lam (F + 1) D fvs body₁ body₂ fv σ = defeqBindersHF2 k lam F (D + 1) (fvs.push fv) t1 b1 t2 b2 σ1 := by
  show (binderPairH? lam body₁ body₂ >>= _) σ = _
  rw [RM.bind_ok h]

theorem level_none {k : KnotH} {lam : Bool} {fuel D : Nat} {fvs : Array H} {body₁ body₂ fv : H} {σ σ1 : RState}
    (h : binderPairH? lam body₁ body₂ σ = .ok (none, σ1)) :
    level k lam fuel D fvs body₁ body₂ fv σ = (do
      let b₁ ← Red.instRevF2 body₁ (fvs.push fv)
      let b₂ ← Red.instRevF2 body₂ (fvs.push fv)
      defeqBindersInnerH k lam D b₁ b₂ : RM Bool) σ1 := by
  show (binderPairH? lam body₁ body₂ >>= _) σ = _
  rw [RM.bind_ok h]
  cases fuel <;> rfl

theorem dbH_false {k : KnotH} {lam : Bool} {fuel D : Nat} {fvs : Array H} {ty₁ body₁ ty₂ body₂ dom₂ : H}
    {σ σ1 σ2 : RState}
    (h1 : (Red.instRevF2 ty₂ fvs : RM H) σ = .ok (dom₂, σ1))
    (h2 : defeqDomainHF2 k D fvs ty₁ ty₂ dom₂ σ1 = .ok (false, σ2)) :
    defeqBindersHF2 k lam fuel D fvs ty₁ body₁ ty₂ body₂ σ = .ok (false, σ2) := by
  cases fuel with
  | zero =>
    rw [dbH_zero]
    show (Red.instRevF2 ty₂ fvs >>= _) σ = _
    rw [RM.bind_ok h1]
    show (defeqDomainHF2 k D fvs ty₁ ty₂ dom₂ >>= _) σ1 = _
    rw [RM.bind_ok h2]
    rfl
  | succ F =>
    rw [dbH_succ]
    show (Red.instRevF2 ty₂ fvs >>= _) σ = _
    rw [RM.bind_ok h1]
    show (defeqDomainHF2 k D fvs ty₁ ty₂ dom₂ >>= _) σ1 = _
    rw [RM.bind_ok h2]
    rfl

/-- `Red.instRev e #[]` is `e`, the state unchanged (`instRevRangeW` with `n - s = 0`): the text's level-0
shortcut. -/
theorem instRev_nil (e : H) (σ : RState) : (Red.instRevF2 e #[] : RM H) σ = .ok (e, σ) := rfl

theorem dom_eq {k : KnotH} {D : Nat} {fvs : Array H} {ty₁ ty₂ dom₂ : H} {σ : RState} (h : ty₁ = ty₂) :
    defeqDomainHF2 k D fvs ty₁ ty₂ dom₂ σ = .ok (true, σ) := by
  show (if (ty₁ == ty₂) = true then pure true else _ : RM Bool) σ = _
  rw [if_pos (by rw [h]; exact beq_self_eq_true ty₂)]
  rfl

theorem dom_ne {k : KnotH} {D : Nat} {fvs : Array H} {ty₁ ty₂ dom₁ dom₂ : H} {σ σ1 : RState} (h : ty₁ ≠ ty₂)
    (h1 : (Red.instRevF2 ty₁ fvs : RM H) σ = .ok (dom₁, σ1)) :
    defeqDomainHF2 k D fvs ty₁ ty₂ dom₂ σ = k.defeq D dom₁ dom₂ σ1 := by
  show (if (ty₁ == ty₂) = true then pure true else (Red.instRevF2 ty₁ fvs >>= fun d₁ => k.defeq D d₁ dom₂) : RM Bool) σ = _
  rw [if_neg (by rw [beq_iff_eq]; exact h)]
  exact RM.bind_ok h1

/-- The inner step: the bodies' `defeq` answers `false`. -/
theorem inner_false {k : KnotH} {lam : Bool} {D : Nat} {b₁ b₂ : H} {σ σ1 : RState}
    (h : k.defeq (D + 1) b₁ b₂ σ = .ok (false, σ1)) : defeqBindersInnerH k lam D b₁ b₂ σ = .ok (false, σ1) := by
  show (k.defeq (D + 1) b₁ b₂ >>= _) σ = _
  rw [RM.bind_ok h]
  rfl

/-- The inner step of two ∀s: the bodies' `defeq` answers `true`. -/
theorem inner_pi {k : KnotH} {D : Nat} {b₁ b₂ : H} {σ σ1 : RState}
    (h : k.defeq (D + 1) b₁ b₂ σ = .ok (true, σ1)) : defeqBindersInnerH k false D b₁ b₂ σ = .ok (true, σ1) := by
  show (k.defeq (D + 1) b₁ b₂ >>= _) σ = _
  rw [RM.bind_ok h]
  rfl

/-- The inner step of two λs: the bodies' `defeq` answers `true`, then the two types are compared. -/
theorem inner_lam {k : KnotH} {D : Nat} {b₁ b₂ t₁ t₂ : H} {σ σ1 σ2 σ3 σ4 : RState} {v : Bool}
    (h : k.defeq (D + 1) b₁ b₂ σ = .ok (true, σ1)) (h1 : k.infer (D + 1) b₁ σ1 = .ok (t₁, σ2))
    (h2 : k.infer (D + 1) b₂ σ2 = .ok (t₂, σ3)) (h3 : k.defeq (D + 1) t₁ t₂ σ3 = .ok (v, σ4)) :
    defeqBindersInnerH k true D b₁ b₂ σ = .ok (v, σ4) := by
  show (k.defeq (D + 1) b₁ b₂ >>= _) σ = _
  rw [RM.bind_ok h]
  show (k.infer (D + 1) b₁ >>= _) σ1 = _
  rw [RM.bind_ok h1]
  show (k.infer (D + 1) b₂ >>= _) σ2 = _
  rw [RM.bind_ok h2]
  show (k.defeq (D + 1) t₁ t₂ >>= _) σ3 = _
  rw [RM.bind_ok h3]
  cases v <;> rfl

/-- `bindersM` on two binder nodes of one kind. -/
theorem bindersM_bv {k : KnotH} {d a b : Nat} {lam : Bool} {t1 b1 t2 b2 : H} {σ : RState}
    (ha : σ.store.viewE? a = some (bv lam t1 b1)) (hb : σ.store.viewE? b = some (bv lam t2 b2)) :
    ConLecheX86.F2.Prove.F7.Arm.bindersM k d a b σ = defeqBindersHF2 k lam bindersFuel d #[] t1 b1 t2 b2 σ := by
  cases lam
  · exact F2.Prove.F7.QuickDefeq.bindersM_pi ha hb
  · exact F2.Prove.F7.QuickDefeq.bindersM_lam ha hb

/-! ## Store facts -/

theorem vE_of_node {st : Store} {h : Handle} {v : NodeE} (hn : st.node? h = some (.e v)) :
    st.viewE? h = some v := by
  show (match st.node? h with | some (.e v) => some v | _ => none) = some v
  rw [hn]

theorem live_of_dec {st : Store} {h : Handle} {E : Expr} (hd : st.decodeE h = some E) : LiveE st h := by
  obtain ⟨v, hv⟩ := live_of_decodeE (st := st) (h := h) (by rw [hd]; rfl)
  show (st.viewE? h).isSome = true
  rw [vE_of_node hv]; rfl

/-- The two children of a binder node: below it, and live. -/
theorem bv_kids {st : Store} (hwf : st.WF) {h t b : Nat} {lam : Bool} (hv : st.viewE? h = some (bv lam t b)) :
    t < h ∧ b < h ∧ LiveE st t ∧ LiveE st b := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hs
  have h' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at h'
  cases lam
  · dsimp only [bv] at h'
    obtain ⟨x, y, hx, hy, rfl⟩ := ConLecheX86.Link.opt2_eq_some.mp h'
    obtain ⟨ty, b', hv', h1, h2, -, -⟩ := ConLecheX86.Link.decodeE_forallE_inv hE
    have e : NodeE.forallE t b = NodeE.forallE ty b' := Option.some.inj (hv.symm.trans hv')
    injection e with e1 e2
    subst e1 e2
    exact ⟨h1, h2, live_of_dec hx, live_of_dec hy⟩
  · dsimp only [bv] at h'
    obtain ⟨x, y, hx, hy, rfl⟩ := ConLecheX86.Link.opt2_eq_some.mp h'
    obtain ⟨ty, b', hv', h1, h2, -, -⟩ := ConLecheX86.Link.decodeE_lam_inv hE
    have e : NodeE.lam t b = NodeE.lam ty b' := Option.some.inj (hv.symm.trans hv')
    injection e with e1 e2
    subst e1 e2
    exact ⟨h1, h2, live_of_dec hx, live_of_dec hy⟩

/-- The fvar buffer's cells as handles. -/
abbrev fvsOf (cs : List (BitVec 32)) : Array H := (cs.map BitVec.toNat).toArray

theorem fvsOf_push (cs : List (BitVec 32)) (v : BitVec 32) : fvsOf (cs ++ [v]) = (fvsOf cs).push v.toNat := by
  simp [fvsOf]

/-- A live node of stored range 0: a variable of the fvar buffer. -/
def ShutE (st : Store) (h : Handle) : Prop := LiveE st h ∧ st.lbr h = 0

theorem ShutE.ext {st st' : Store} (hx : st.Ext st') {h : Handle} (hs : ShutE st h) : ShutE st' h := by
  refine ⟨hs.1.ext hx, ?_⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs.1
  have h0 := hs.2
  cases hn : st.nodes[h]? with
  | none => simp [Store.viewE?, Store.node?, hn] at hv
  | some ent => simpa only [Store.lbr, Store.hdrD, Store.hdr?, hn, hx.nodes h ent hn] using h0

/-- A free variable's node has stored range 0. -/
theorem ShutE.fvar {st : Store} (hwf : st.WF) {h k T : Nat} (hv : st.viewE? h = some (.fvar k T)) : ShutE st h :=
  ⟨by show (st.viewE? h).isSome = true; rw [hv]; rfl, by simp only [Store.lbr, ConLecheX86.Link.hdrD_of_viewE hwf hv, hdrOf]⟩

/-- `inst_rev_range_c(rdi e, rsi top, rdx k, rcx 0)` with the `k` cells `cs` of the range at `top - 4k .. top`
(the caller's, handed over and back unchanged); `p` = `top - 4k`. -/
structure IRA where
  e : H
  p : BitVec 64
  cs : List (BitVec 32)

def ConLecheX86.F2.Prove.F7.IRA.regs (σ : RState) (x : IRA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.e ∧ t.regs.rsi.toBitVec = x.p + BitVec.ofNat 64 (4 * x.cs.length) ∧
    t.regs.rdx.toBitVec.toNat = x.cs.length ∧ t.regs.rcx.toBitVec.toNat = 0 ∧
    x.p.toNat + 4 * x.cs.length < 2 ^ 64 ∧ LiveE σ.store x.e ∧ ∀ c ∈ x.cs, ShutE σ.store c.toNat

/-- The stack bytes below `rsp` that the two off-cycle callees may use before a stack guard of their own. -/
def calleeNeed : Nat := 4096

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

def instRevC (n : Nat) : Contract (KArgs V IRA) :=
  rmC V { regs := ConLecheX86.F2.Prove.F7.IRA.regs, res := resH, xcells := fun x => ConLecheX86.Prove.Store.pointsToWords32 x.p x.cs,
          xacc := fun x => RdOK x.p (4 * x.cs.length), need := calleeNeed }
    (fun x _ _ => Red.instRevF2 x.e (fvsOf x.cs)) n

omit [XHost] in
/-- The model of `inst_rev_range_c` on the whole range at depth 0 is `Red.instRev` on the range. -/
theorem instRevRange_whole (e : H) (cs : List (BitVec 32)) :
    (Red.instRevRangeF2 e (fvsOf cs) 0 cs.length 0 : RM H) = Red.instRevF2 e (fvsOf cs) := by
  have hs : (fvsOf cs).size = cs.length := by simp [fvsOf]
  show Red.runW (instRevRangeWF2 memoNever · e (fvsOf cs) 0 cs.length 0) =
    Red.runW (instRevRangeWF2 memoNever · e (fvsOf cs) 0 (fvsOf cs).size 0)
  rw [hs]

/-- **The bridge**: `inst_rev_range_c` in the knot form (`instRevRangeCK`: the ghost `RangeA` with the range's top and
a depth) meets the form of the calls here (`instRevC`: the range's base, depth 0, the model `Red.instRev`). -/
theorem instRevC_meets_of_rangeCK {L : Int64} (h : (F2.Prove.F7.instRevRangeCK V calleeNeed).Meets 0 L) :
    (instRevC V fuelTop).Meets 0 L := by
  intro a R ra t hcall hargs hacc hstk
  let a' : KArgs V ConLecheX86.Prove.F7.RangeA :=
    { a with a := ⟨a.a.e, a.a.p + BitVec.ofNat 64 (4 * a.a.cs.length), a.a.cs, 0⟩ }
  have hx : ConLecheX86.Prove.F7.RangeA.xcells a'.a = ConLecheX86.Prove.Store.pointsToWords32 a.a.p a.a.cs := by
    show ConLecheX86.Prove.Store.pointsToWords32
      (a.a.p + BitVec.ofNat 64 (4 * a.a.cs.length) - BitVec.ofNat 64 (4 * a.a.cs.length)) a.a.cs = _
    rw [BitVec.add_sub_cancel]
  have hpre : ∀ t, (F2.Prove.F7.instRevRangeCK V calleeNeed).pre a' t = (instRevC V fuelTop).pre a t := by
    intro t
    show KCells V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ a.e ∗ ConLecheX86.Prove.F7.RangeA.xcells a'.a ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat) = _
    rw [hx]; rfl
  have hpost : ∀ t s, (F2.Prove.F7.instRevRangeCK V calleeNeed).post a' t s =
      (instRevC V fuelTop).post a t s := by
    intro t s
    show (∃∗ v : H, ∃∗ σ' : RState, ∃∗ x' : KImg V, ∃∗ φ' : Nat,
      ⌜(Red.instRevRangeF2 a.a.e (fvsOf a.a.cs) 0 a.a.cs.length 0 : RM H) a.σ = .ok (v, σ') ∧ resH v σ' s ∧
        KRep V a.fe x' σ' ∧ KGeom V a.x x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img⌝ ∗
      (KCells V a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗ ConLecheX86.Prove.F7.RangeA.xcells a'.a ∗
        memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat))) = _
    rw [hx, instRevRange_whole]; rfl
  have hO : (F2.Prove.F7.instRevRangeCK V calleeNeed).Outcome 0 a' R ra t =
      (instRevC V fuelTop).Outcome 0 a R ra t := by
    funext st
    simp only [Contract.Outcome, hpost]
    rfl
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hpn, hle, hlc⟩, hrep, h5, h6, h7, h8⟩ := hargs
  obtain ⟨hka, hxa, hsa⟩ := hacc
  have hwf := hrep.1.wf
  have hdec : ∀ {h : Nat}, LiveE a.σ.store h → (a.σ.store.decodeE h).isSome := by
    intro h hl
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
    exact ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  have htop : (a.a.p + BitVec.ofNat 64 (4 * a.a.cs.length)).toNat = a.a.p.toNat + 4 * a.a.cs.length := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have := h a' R ra t (by rw [hpre]; exact hcall)
    ⟨h14, h15, ⟨⟨hdi, hsi, hdx, hcx, by show 4 * a.a.cs.length ≤ (a.a.p + _).toNat; omega, hdec hle,
      fun v hv => hdec (hlc v hv).1⟩, fun v hv => (hlc v hv).2, .inl rfl⟩, hrep, h5, h6, h7, h8⟩
    ⟨hka, by
      show RdOK (a.a.p + BitVec.ofNat 64 (4 * a.a.cs.length) - BitVec.ofNat 64 (4 * a.a.cs.length))
        (4 * a.a.cs.length)
      rw [BitVec.add_sub_cancel]; exact hxa, hsa⟩ hstk
  rwa [hO] at this

/-- The callees: the two off-cycle functions (`inst_rev_range_c` in the knot form `instRevRangeCK`, used here through
`instRevC_meets_of_rangeCK`; `ctx_open`), the knot's entries at rank `n`; the view says nothing of what stands open. -/
structure Callees (n : Nat) : Prop where
  ir : (F2.Prove.F7.instRevRangeCK V calleeNeed).Meets 0 (Kraken.Labels.label! "inst_rev_range_c")
  fv : (ctxOpenC V calleeNeed).Meets 0 (Kraken.Labels.label! "ctx_open")
  knot : KnotMeets V K n
  free : CtxFree V

/-! ## The memory -/

def KRest (S B : BitVec 64) (y : KImg V) : SepProp :=
  (((S + 72#64) ↦₆₄ BitVec.ofNat 64 y.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 y.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (y.img.limit - 3)) ∗
      HotCellsApp2 S y.img.tapp ∗
      HotCellsLam2 S y.img.tlam ∗
      HotCellsPi2 S y.img.tpi) ∗
    V.T.cells S y.tv ∗ V.envCells S B y.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) y.hs ∗
    V.keptCells S B y.kept

theorem kc_split (S B : BitVec 64) (y : KImg V) :
    KCells V S B y = (X86WP.Heap.pointsToWords32 B y.img.us) ∗ KRest V S B y :=
  sepConj_assoc _ _ _

theorem kw_split (S lim : BitVec 64) (φ : Nat) (e : Bool) :
    KnotWords S lim φ e = ((S + 56#64) ↦₆₄ lim) ∗ ((S + 64#64) ↦₆₄ BitVec.ofNat 64 φ) ∗ TowerCell S e := rfl

theorem kat_unf {β : Type} (y : KArgs V β) (x : KImg V) (φ : Nat) (xc : SepProp) (r : BitVec 64) (F : SepProp) :
    KAt V y x φ xc r F = (KCells V y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗ xc ∗
      memRegion y.lo (r.toNat - y.lo.toNat) ∗ F) := rfl

/-- The return cell and the four pushed registers, at the frame base `r` (`rbp` = entry `rsp` − 88). -/
def Pushed (t : MachineData) (ra : Int64) (r : BitVec 64) : SepProp :=
  ((r + 88#64) ↦₆₄ ra.toBitVec) ∗ ((r + 80#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 72#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((r + 64#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 56#64) ↦₆₄ t.regs.r13.toBitVec)

/-- The fvar buffer's bytes for `L` levels: `4L` rounded up to 16 (`leaq 15(,%r12,4); andq $-16`). -/
def szOf (L : Nat) : Nat := 16 * ((4 * L + 15) / 16)

theorem szOf_ge (L : Nat) : 4 * L ≤ szOf L ∧ szOf L ≤ 4 * L + 15 ∧ szOf L % 16 = 0 := by
  unfold szOf; omega

/-! ## The ghost of the binder kind and the two bodies -/

/-- `a = bv lam t1 b1`, `b = bv lam t2 b2` (bindersC's `SameBinder`). -/
structure BG where
  lam : Bool
  t1 : Nat
  b1 : Nat
  t2 : Nat
  b2 : Nat

theorem bindersFuel_val : bindersFuel = 4611686018427387904 := by unfold bindersFuel; rfl

/-! ## The cut table -/

structure LG where
  L : Nat
  i : Nat
  c1 : Nat
  c2 : Nat
  σ : RState
  y : KImg V
  φ : Nat
  cs : List (BitVec 32)

inductive Cut
  | entry
  | count (p q j : Nat)
  | level (lg : LG V)
  | domcmp (lg : LG V) (dom1 dom2 : Nat)
  | mkfv (lg : LG V) (dom2 : Nat)
  | inner (lg : LG V)
  | out (v : Bool) (σ : RState) (y : KImg V) (φ : Nat)

/-- The model's run of the whole call. -/
noncomputable def full (n : Nat) (x : KArgs V HHD) : Except Stop (Bool × RState) :=
  ConLecheX86.F2.Prove.F7.Arm.bindersM (K x.fe n x.e) x.a.d x.a.a x.a.b x.σ

/-- What holds at every cut after the entry: the frame base, the registers kept, the entry's facts. -/
def Fix (n : Nat) (x : KArgs V HHD) (t : MachineData) (g : BG) (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rbp.toBitVec + 88#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.df = false ∧ Kept t s ∧ t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  x.φ ≤ n ∧ x.φ ≤ fuelTop ∧ x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
  StackArea x.lo t.regs.rsp.toBitVec ∧ KAcc V x.S x.B x.x ∧ KRep V x.fe x.x x.σ ∧
  x.σ.store.viewE? x.a.a = some (bv g.lam g.t1 g.b1) ∧ x.σ.store.viewE? x.a.b = some (bv g.lam g.t2 g.b2) ∧
  x.a.d < 2 ^ 64

def Frame (t : MachineData) (ra : Int64) (r : BitVec 64) (d tag c1 c2 : Nat) : SepProp :=
  Pushed t ra r ∗ (r ↦₆₄ BitVec.ofNat 64 d) ∗ ((r + 8#64) ↦₆₄ BitVec.ofNat 64 tag) ∗
    ((r + 16#64) ↦₆₄ BitVec.ofNat 64 c1) ∗ ((r + 24#64) ↦₆₄ BitVec.ofNat 64 c2)

/-- The memory of the count loop: the frame, the three free locals, the state at the entry, the area below. -/
def CountMem (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (g : BG) (s : MachineData) : SepProp :=
  Frame t ra s.regs.rbp.toBitVec x.a.d (tagB g.lam) x.a.a x.a.b ∗ memRegion (s.regs.rbp.toBitVec + 32#64) 8 ∗
    memRegion (s.regs.rbp.toBitVec + 40#64) 8 ∗ memRegion (s.regs.rbp.toBitVec + 48#64) 8 ∗
    ((KCells V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗
      memRegion x.lo (s.regs.rbp.toBitVec.toNat - x.lo.toNat)) ∗ R)

/-- The memory of the level loop: the frame at the current pair, the local at `rbp + 32` (`w32`), the free locals,
the fvar buffer at `rbx` (the cells made, then free bytes), the state at the image `y` and fuel `φ`, the area below
the buffer. -/
def LoopMem (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (g : BG) (lg : LG V) (w32 : SepProp)
    (s : MachineData) : SepProp :=
  Frame t ra s.regs.rbp.toBitVec x.a.d (tagB g.lam) lg.c1 lg.c2 ∗ w32 ∗
    memRegion (s.regs.rbp.toBitVec + 40#64) 8 ∗ memRegion (s.regs.rbp.toBitVec + 48#64) 8 ∗
    ConLecheX86.Prove.Store.pointsToWords32 s.regs.rbx.toBitVec lg.cs ∗
    memRegion (s.regs.rbx.toBitVec + BitVec.ofNat 64 (4 * lg.cs.length)) (szOf lg.L - 4 * lg.cs.length) ∗
    ((KCells V x.S x.B lg.y ∗ KnotWords x.S x.lim lg.φ x.e ∗
      memRegion x.lo (s.regs.rbx.toBitVec.toNat - x.lo.toNat)) ∗ R)

def OutMem (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (y : KImg V) (φ : Nat)
    (s : MachineData) : SepProp :=
  Pushed t ra s.regs.rbp.toBitVec ∗ memRegion s.regs.rbp.toBitVec 56 ∗
    ((KCells V x.S x.B y ∗ KnotWords x.S x.lim φ x.e ∗ memRegion x.lo (s.regs.rbp.toBitVec.toNat - x.lo.toNat)) ∗ R)

/-- The registers and facts of the level loop's cuts. -/
def LoopRegs (n : Nat) (x : KArgs V HHD) (t : MachineData) (g : BG) (lg : LG V) (s : MachineData) : Prop :=
  Fix V n x t g s ∧ s.regs.rsp = s.regs.rbx ∧
  s.regs.rbx.toBitVec.toNat + szOf lg.L = s.regs.rbp.toBitVec.toNat ∧
  x.lim.toNat ≤ s.regs.rbx.toBitVec.toNat ∧ s.regs.r12.toBitVec.toNat = lg.L ∧ lg.cs.length = lg.i ∧
  lg.L ≤ 2 ^ 32 ∧ KRep V x.fe lg.y lg.σ ∧ KGeom V x.x lg.y ∧ ExtC x.σ.store lg.σ.store ∧ lg.φ + lg.i ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store lg.σ.store x.x.img lg.y.img ∧
  (∀ c ∈ lg.cs, ShutE lg.σ.store c.toNat) ∧ x.a.d + lg.i < 2 ^ 64

/-- The model at a level: the current pair are binder nodes of the kind, `L - 1 - i` more pairs below, and the whole
run is `defeqBindersH` from this level on, with what stood open at the call open again behind it (`RunsTo`). -/
def AtLevel (n : Nat) (x : KArgs V HHD) (g : BG) (lg : LG V) (σl : RState) (T1 B1 T2 B2 : Nat) : Prop :=
  σl.store.viewE? lg.c1 = some (bv g.lam T1 B1) ∧ σl.store.viewE? lg.c2 = some (bv g.lam T2 B2) ∧
  Rest σl.store g.lam (lg.L - 1 - lg.i) B1 B2 ∧
  RunsTo x.σ.store.ctx (full V K n x)
    (defeqBindersHF2 (K x.fe n x.e) g.lam (bindersFuel - lg.i) (x.a.d + lg.i) (fvsOf lg.cs) T1 B1 T2 B2) σl

def cuts (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (g : BG) : Cuts (Cut V) where
  lab
    | .entry => "defeq_binders"
    | .count .. => "defeq_binders__count"
    | .level _ => "defeq_binders__inst_dom2"
    | .domcmp .. => "defeq_binders__dom_cmp"
    | .mkfv .. => "defeq_binders__mkfv"
    | .inner _ => "defeq_binders__inner"
    | .out .. => "defeq_binders__out"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        (bindersC V K n).args x s ∧ (bindersC V K n).acc x s ∧ Kraken.X64.Stack.EntryAligned s ∧
        x.σ.store.viewE? x.a.a = some (bv g.lam g.t1 g.b1) ∧ x.σ.store.viewE? x.a.b = some (bv g.lam g.t2 g.b2)
    | .count p q j => fun s => Fix V n x t g s ∧ s.regs.rsp = s.regs.rbp ∧ s.regs.rax.toBitVec.toNat = p ∧
        s.regs.rcx.toBitVec.toNat = q ∧ s.regs.rdi.toBitVec.toNat = x.a.a ∧ s.regs.rsi.toBitVec.toNat = x.a.b ∧
        s.regs.r12.toBitVec.toNat = j ∧
        s.regs.r8.toBitVec = BitVec.ofNat 64 (tagB g.lam) ∧ 1 ≤ j ∧ j + p ≤ x.a.a + 1 ∧
        ∃ tp bp tq bq : Nat, x.σ.store.viewE? p = some (bv g.lam tp bp) ∧ x.σ.store.viewE? q = some (bv g.lam tq bq) ∧
          ∀ m, Rest x.σ.store g.lam m bp bq → Rest x.σ.store g.lam (m + (j - 1)) g.b1 g.b2
    | .level lg => fun s => LoopRegs V n x t g lg s ∧ s.regs.r13.toBitVec.toNat = lg.i ∧ 1 ≤ lg.i ∧ lg.i < lg.L ∧
        ∃ T1 B1 T2 B2 : Nat, AtLevel V K n x g lg lg.σ T1 B1 T2 B2
    | .domcmp lg dom1 dom2 => fun s => LoopRegs V n x t g lg s ∧ s.regs.r13.toBitVec.toNat = lg.i ∧ lg.i < lg.L ∧
        s.regs.rdi.toBitVec.toNat = dom1 ∧ LiveE lg.σ.store dom1 ∧ LiveE lg.σ.store dom2 ∧
        ∃ (T1 B1 T2 B2 : Nat) (σl σ1 : RState), AtLevel V K n x g lg σl T1 B1 T2 B2 ∧ σl.store.Ext lg.σ.store ∧
          (Red.instRevF2 T2 (fvsOf lg.cs) : RM H) σl = .ok (dom2, σ1) ∧
          defeqDomainHF2 (K x.fe n x.e) (x.a.d + lg.i) (fvsOf lg.cs) T1 T2 dom2 σ1 =
            (K x.fe n x.e).defeq (x.a.d + lg.i) dom1 dom2 lg.σ
    | .mkfv lg dom2 => fun s => LoopRegs V n x t g lg s ∧ s.regs.r13.toBitVec.toNat = lg.i ∧ lg.i < lg.L ∧
        LiveE lg.σ.store dom2 ∧
        ∃ (T1 B1 T2 B2 : Nat) (σl σ1 : RState), AtLevel V K n x g lg σl T1 B1 T2 B2 ∧ σl.store.Ext lg.σ.store ∧
          (Red.instRevF2 T2 (fvsOf lg.cs) : RM H) σl = .ok (dom2, σ1) ∧
          defeqDomainHF2 (K x.fe n x.e) (x.a.d + lg.i) (fvsOf lg.cs) T1 T2 dom2 σ1 = .ok (true, lg.σ)
    | .inner lg => fun s => LoopRegs V n x t g lg s ∧ s.regs.rax.toBitVec.toNat = lg.L ∧ lg.i = lg.L ∧ 1 ≤ lg.L ∧
        ∃ T1 B1 T2 B2 : Nat, lg.σ.store.viewE? lg.c1 = some (bv g.lam T1 B1) ∧
          lg.σ.store.viewE? lg.c2 = some (bv g.lam T2 B2) ∧
          RunsTo x.σ.store.ctx (full V K n x) (Red.instRevF2 B1 (fvsOf lg.cs) >>= fun b₁ => Red.instRevF2 B2 (fvsOf lg.cs) >>= fun b₂ =>
            defeqBindersInnerH (K x.fe n x.e) g.lam (x.a.d + (lg.L - 1)) b₁ b₂ : RM Bool) lg.σ
    | .out v σ' y φ => fun s => Fix V n x t g s ∧ s.regs.rax.toBitVec.toNat = v.toNat ∧
        full V K n x = .ok (v, σ') ∧ KRep V x.fe y σ' ∧ KGeom V x.x y ∧ x.σ.store.Ext σ'.store ∧ φ ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img y.img
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
          (((bindersC V K n).pre x t.noMem) ∗ R))
    | .count .. => fun s => SepProp.Satisfies (CountMem V x R ra t g s)
    | .level lg => fun s => SepProp.Satisfies (LoopMem V x R ra t g lg (memRegion (s.regs.rbp.toBitVec + 32#64) 8) s)
    | .domcmp lg _ dom2 => fun s => SepProp.Satisfies
        (LoopMem V x R ra t g lg ((s.regs.rbp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 dom2) s)
    | .mkfv lg dom2 => fun s => SepProp.Satisfies
        (LoopMem V x R ra t g lg ((s.regs.rbp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 dom2) s)
    | .inner lg => fun s => SepProp.Satisfies (LoopMem V x R ra t g lg (memRegion (s.regs.rbp.toBitVec + 32#64) 8) s)
    | .out _ _ y φ => fun s => SepProp.Satisfies (OutMem V x R ra t y φ s)
  meas
    | .entry => fun _ => 2 ^ 64
    | .count p _ _ => fun _ => 2 ^ 63 + p
    | .level lg => fun _ => 8 * (lg.L - lg.i) + 4
    | .domcmp lg .. => fun _ => 8 * (lg.L - lg.i) + 3
    | .mkfv lg _ => fun _ => 8 * (lg.L - lg.i) + 2
    | .inner _ => fun _ => 1
    | .out .. => fun _ => 0

/-! ## Helpers of the regions -/

omit [XHost] in
theorem peel {lo r : BitVec 64} (n : Nat) (h : lo.toNat + n ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 n) n ∗ memRegion lo ((r - BitVec.ofNat 64 n).toNat - lo.toNat) := by
  have hr := r.isLt
  rw [memRegion_split_below h]
  congr 2
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem bvn {v : BitVec 64} {a : Nat} (h : v.toNat = a) : BitVec.ofNat 64 a = v := by
  subst h; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt v.isLt

omit [XHost] in
theorem meas_count {p : Nat} (h : p < 2 ^ 32) : 2 ^ 63 + p < 2 ^ 64 := by omega

omit [XHost] in
theorem tag64 (lam : Bool) : BitVec.ofNat 64 (tagB lam) = BitVec.setWidth 64 (BitVec.ofNat 32 (tagB lam)) := by
  cases lam <;> rfl

omit [XHost] in
theorem bv_word {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h t b : H} {lam : Bool}
    (hv : st.viewE? h = some (bv lam t b)) :
    us.getD (h + 1) 0#32 = BitVec.ofNat 32 t ∧ us.getD (h + 2) 0#32 = BitVec.ofNat 32 b := by
  have := fields_of_viewE har hv
  cases lam <;> exact this

omit [XHost] in
theorem lo32_pack' {t b : Nat} (ht : t < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (pack t b)) = BitVec.ofNat 64 t := by
  apply BitVec.eq_of_toNat_eq
  simp only [pack, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem land_m16 (n : Nat) (hn : n < 2 ^ 64) : n &&& 18446744073709551600 = n / 16 * 16 := by
  have hm : (18446744073709551600 : Nat) = (2 ^ 60 - 1) <<< 4 := by decide
  have hd : n / 16 * 16 = (n >>> 4) <<< 4 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [hm, hd]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one]
  by_cases h4 : 4 ≤ i
  · have e : 4 + (i - 4) = i := by omega
    rw [e]
    by_cases h64 : i < 64
    · simp [h4, show i - 4 < 60 by omega]
    · have : n.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  · simp [h4]

omit [XHost] in
/-- `leaq 15(,%r12,4), %rcx; andq $-16, %rcx`: the buffer's bytes. -/
theorem and16 {r : BitVec 64} {L : Nat} (h : r.toNat = L) (hL : L ≤ 2 ^ 32) :
    (r * 4#64 + 15#64 &&& 18446744073709551600#64) = BitVec.ofNat 64 (szOf L) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_mul, h]
  simp only [BitVec.toNat_ofNat]
  rw [show (L * 4 % 2 ^ 64 + 15) % 2 ^ 64 = 4 * L + 15 by omega, land_m16 _ (by omega)]
  unfold szOf; omega

omit [XHost] in
theorem r8_32 {r : BitVec 64} {lam : Bool} (h : r = BitVec.ofNat 64 (tagB lam)) :
    BitVec.setWidth 32 r = BitVec.ofNat 32 (tagB lam) := by
  subst h; cases lam <;> rfl

omit [XHost] in
theorem tagB_lt (lam : Bool) : tagB lam < 32 := by cases lam <;> decide

omit [XHost] in
theorem view_of_live {st : Store} {h : Nat} (hl : LiveE st h) : ∃ v, st.viewE? h = some v :=
  Option.isSome_iff_exists.mp hl

macro "xany2 " h:ident : tactic => `(tactic| (have h0 := any_frame $h; repeat (first | with_reducible exact h0 | replace h0 := any_absorb h0)))

omit [XHost] in
theorem meas_lt {a b : Nat} (h : a < b) : 2 ^ 63 + a < 2 ^ 63 + b := by omega

omit [XHost] in
theorem meas_lv {j p c : Nat} (h : j ≤ 2 ^ 32) (hc : c ≤ 4) : 8 * (j - 0) + c < 2 ^ 63 + p := by omega

/-! ## The regions -/

omit [XHost] in
theorem lo32p {t b : Nat} (ht : t < 2 ^ 32) : BitVec.setWidth 32 (pack t b) = BitVec.ofNat 32 t := by
  apply BitVec.eq_of_toNat_eq
  simp only [pack, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem ofNat32_eq {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 32 a = BitVec.ofNat 32 b ↔ a = b := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
  · intro h; rw [h]

/-- The frame facts at every cut after the entry. -/
theorem fix_facts {n : Nat} {x : KArgs V HHD} {t : MachineData} {g : BG} {s : MachineData} (h : Fix V n x t g s) :
    t.regs.rsp.toBitVec.toNat = s.regs.rbp.toBitVec.toNat + 88 ∧ x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧
      x.lim.toNat ≤ s.regs.rbp.toBitVec.toNat + 88 ∧ s.regs.rbp.toBitVec.toNat % 16 = 0 ∧
      X86WP.WrOK s.regs.rbp.toBitVec 96 := by
  obtain ⟨hrbp, -, -, -, -, -, -, hal, -, -, hlim, hge, harea, -⟩ := h
  have hsl : cStackSlack = 331776 := rfl
  have e := congrArg BitVec.toNat hrbp
  rw [BitVec.toNat_add] at e; simp only [BitVec.toNat_ofNat] at e
  have hb := s.regs.rbp.toBitVec.isLt
  have ht : t.regs.rsp.toBitVec.toNat = s.regs.rbp.toBitVec.toNat + 88 := by omega
  refine ⟨ht, hlim, by omega, by omega, ?_⟩
  have hw := harea.2.2
  refine hw.within ?_
  have hl := x.lo.isLt
  rw [BitVec.toNat_sub]; omega

/-- The buffer and stack facts at every cut of the level loop. -/
theorem loop_facts {n : Nat} {x : KArgs V HHD} {t : MachineData} {g : BG} {lg : LG V} {s : MachineData}
    (h : LoopRegs V n x t g lg s) :
    X86WP.WrOK s.regs.rbx.toBitVec (szOf lg.L) ∧ s.regs.rbx.toBitVec.toNat % 16 = 0 ∧
      StackArea x.lo (s.regs.rbx.toBitVec - 8#64) ∧ x.lo.toNat + calleeNeed + 8 ≤ s.regs.rbx.toBitVec.toNat ∧
      x.lo.toNat + cStackSlack ≤ s.regs.rbx.toBitVec.toNat := by
  obtain ⟨hfix, -, hbz, hlb, -⟩ := h
  obtain ⟨ht, hlim, -, h16, -⟩ := fix_facts V hfix
  have harea := hfix.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsl : cStackSlack = 331776 := rfl
  have hcn : calleeNeed = 4096 := rfl
  have hZ := szOf_ge lg.L
  have hl := x.lo.isLt
  have hb := s.regs.rbx.toBitVec.isLt
  refine ⟨harea.2.2.within ?_, by omega, ?_, by omega, by omega⟩
  · rw [BitVec.toNat_sub]; omega
  · have := harea.below (n := t.regs.rsp.toBitVec.toNat - s.regs.rbx.toBitVec.toNat + 8) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (t.regs.rsp.toBitVec.toNat - s.regs.rbx.toBitVec.toNat + 8) =
      s.regs.rbx.toBitVec - 8#64 from BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_sub, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega)] at this

omit [XHost] in
theorem sw64 {a : Nat} (h : a < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 a) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

omit [XHost] in
/-- The cells of the fvar buffer are owned bytes. -/
theorem words32_region (a : BitVec 64) : ∀ (cs : List (BitVec 32)), 4 * cs.length ≤ 2 ^ 64 →
    ((ConLecheX86.Prove.Store.pointsToWords32 a cs) ⊢ memRegion a (4 * cs.length))
  | [], _ => by
    rw [ConLecheX86.Prove.Store.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact entails_refl _
  | v :: vs, h => by
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons, List.length_cons,
      show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega,
      memRegion_split a 4 (4 * vs.length) (by simp only [List.length_cons] at h; omega)]
    refine sepConj_mono ?_ (words32_region (a + 4#64) vs (by simp only [List.length_cons] at h; omega))
    have := pointsToBytes_memRegion a (unpack32 v)
    rw [← pointsTo32_eq_pointsToBytes, unpack32_length] at this
    exact this

omit [XHost] in
theorem region_step (r : BitVec 64) (k j : Nat) (hj : 8 + j ≤ 2 ^ 64) :
    memRegion (r + BitVec.ofNat 64 k) (8 + j) =
      memRegion (r + BitVec.ofNat 64 k) 8 ∗ memRegion (r + BitVec.ofNat 64 (k + 8)) j := by
  rw [memRegion_split _ 8 j hj, BitVec.add_assoc, ← BitVec.ofNat_add]

omit [XHost] in
/-- The seven locals' bytes. -/
theorem region56 (r : BitVec 64) :
    memRegion r 56 = memRegion r 8 ∗ memRegion (r + 8#64) 8 ∗ memRegion (r + 16#64) 8 ∗
      memRegion (r + 24#64) 8 ∗ memRegion (r + 32#64) 8 ∗ memRegion (r + 40#64) 8 ∗ memRegion (r + 48#64) 8 := by
  have e : memRegion r 56 = memRegion (r + BitVec.ofNat 64 0) (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  rw [e, region_step _ 0 _ (by decide), region_step _ (0 + 8) _ (by decide), region_step _ (0 + 8 + 8) _ (by decide),
    region_step _ (0 + 8 + 8 + 8) _ (by decide), region_step _ (0 + 8 + 8 + 8 + 8) _ (by decide),
    region_step _ (0 + 8 + 8 + 8 + 8 + 8) _ (by decide), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

omit [XHost] in
theorem loop_out {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t : MachineData} {g : BG} {lg : LG V}
    {w : SepProp} {s : MachineData} {m : DataMem} (hw : w ⊢ memRegion (s.regs.rbp.toBitVec + 32#64) 8)
    (hbz : s.regs.rbx.toBitVec.toNat + szOf lg.L = s.regs.rbp.toBitVec.toNat)
    (hcs : 4 * lg.cs.length ≤ szOf lg.L) (hlo : x.lo.toNat ≤ s.regs.rbx.toBitVec.toNat)
    (hm : m ⊨ LoopMem V x R ra t g lg w s) : m ⊨ OutMem V x R ra t lg.y lg.φ s := by
  have hrb := s.regs.rbp.toBitVec.isLt
  have e1 : memRegion x.lo (s.regs.rbp.toBitVec.toNat - x.lo.toNat) =
      memRegion x.lo (s.regs.rbx.toBitVec.toNat - x.lo.toNat) ∗
        (memRegion s.regs.rbx.toBitVec (4 * lg.cs.length) ∗
          memRegion (s.regs.rbx.toBitVec + BitVec.ofNat 64 (4 * lg.cs.length)) (szOf lg.L - 4 * lg.cs.length)) := by
    rw [← memRegion_split _ _ _ (by omega), show 4 * lg.cs.length + (szOf lg.L - 4 * lg.cs.length) = szOf lg.L by omega]
    have := memRegion_split x.lo (s.regs.rbx.toBitVec.toNat - x.lo.toNat) (szOf lg.L) (by omega)
    rw [show s.regs.rbx.toBitVec.toNat - x.lo.toNat + szOf lg.L = s.regs.rbp.toBitVec.toNat - x.lo.toNat by omega]
      at this
    rw [this]
    congr 2
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hW := words32_region s.regs.rbx.toBitVec lg.cs (by omega)
  have hm' := Satisfies.mono (sepConj_mono
    (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _)))))
    (sepConj_mono hw (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hW))))) hm
  simp only [OutMem]
  rw [e1, region56]
  xsep hm'

omit [XHost] in
/-- The free bytes of the fvar buffer: the next cell's 4 bytes, then the rest. -/
theorem buf_split (b : BitVec 64) (c L : Nat) (h : 4 * c + 4 ≤ szOf L) (hL : szOf L < 2 ^ 64) :
    memRegion (b + BitVec.ofNat 64 (4 * c)) (szOf L - 4 * c) =
      memRegion (b + BitVec.ofNat 64 (4 * c)) 4 ∗ memRegion (b + BitVec.ofNat 64 (4 * c + 4)) (szOf L - 4 * c - 4) := by
  rw [show szOf L - 4 * c = 4 + (szOf L - 4 * c - 4) by omega, memRegion_split _ 4 _ (by omega),
    BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 4 + (szOf L - 4 * c - 4) - 4 = szOf L - 4 * c - 4 by omega]

omit [XHost] in
theorem sw32 (a : Nat) : BitVec.setWidth 32 (BitVec.ofNat 64 a) = BitVec.ofNat 32 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

omit [XHost] in
/-- **The memory after a level's cell is stored** is the next level's: the cell joins the made cells, the local at
`rbp + 32` is bytes again. -/
theorem mkfv_mem {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t : MachineData} {g : BG} {s : MachineData}
    {m : DataMem} {L i c1 c2 : Nat} {σ : RState} {y : KImg V} {φ : Nat} {cs : List (BitVec 32)} {v : BitVec 32}
    {u : BitVec 64}
    (hm : m ⊨ (Frame t ra s.regs.rbp.toBitVec x.a.d (tagB g.lam) c1 c2 ∗ ((s.regs.rbp.toBitVec + 32#64) ↦₆₄ u) ∗
      memRegion (s.regs.rbp.toBitVec + 40#64) 8 ∗ memRegion (s.regs.rbp.toBitVec + 48#64) 8 ∗
      ConLecheX86.Prove.Store.pointsToWords32 s.regs.rbx.toBitVec cs ∗
      ((s.regs.rbx.toBitVec + BitVec.ofNat 64 (4 * cs.length)) ↦₃₂ v) ∗
      memRegion (s.regs.rbx.toBitVec + BitVec.ofNat 64 (4 * cs.length + 4)) (szOf L - 4 * cs.length - 4) ∗
      ((KCells V x.S x.B y ∗ KnotWords x.S x.lim φ x.e ∗
        memRegion x.lo (s.regs.rbx.toBitVec.toNat - x.lo.toNat)) ∗ R))) :
    m ⊨ LoopMem V x R ra t g ⟨L, i, c1, c2, σ, y, φ, cs ++ [v]⟩ (memRegion (s.regs.rbp.toBitVec + 32#64) 8) s := by
  have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _))) hm
  simp only [LoopMem, ConLecheX86.Prove.Store.pointsToWords32_append, ConLecheX86.Prove.Store.pointsToWords32_cons,
    ConLecheX86.Prove.Store.pointsToWords32_nil, sepConj_emp, List.length_append, List.length_cons, List.length_nil]
  rw [show 4 * (cs.length + (0 + 1)) = 4 * cs.length + 4 by omega,
    show szOf L - (4 * cs.length + 4) = szOf L - 4 * cs.length - 4 by omega]
  xsep hm'

omit [XHost] in
/-- `loop_out` with the local at `rbp + 40` written too (the inner step's second body). -/
theorem inner_out {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t : MachineData} {g : BG} {lg : LG V}
    {w w40 : SepProp} {s : MachineData} {m : DataMem} (hw : w ⊢ memRegion (s.regs.rbp.toBitVec + 32#64) 8)
    (hw40 : w40 ⊢ memRegion (s.regs.rbp.toBitVec + 40#64) 8)
    (hbz : s.regs.rbx.toBitVec.toNat + szOf lg.L = s.regs.rbp.toBitVec.toNat)
    (hcs : 4 * lg.cs.length ≤ szOf lg.L) (hlo : x.lo.toNat ≤ s.regs.rbx.toBitVec.toNat)
    (hm : m ⊨ (Frame t ra s.regs.rbp.toBitVec x.a.d (tagB g.lam) lg.c1 lg.c2 ∗ w ∗ w40 ∗
      memRegion (s.regs.rbp.toBitVec + 48#64) 8 ∗
      ConLecheX86.Prove.Store.pointsToWords32 s.regs.rbx.toBitVec lg.cs ∗
      memRegion (s.regs.rbx.toBitVec + BitVec.ofNat 64 (4 * lg.cs.length)) (szOf lg.L - 4 * lg.cs.length) ∗
      ((KCells V x.S x.B lg.y ∗ KnotWords x.S x.lim lg.φ x.e ∗
        memRegion x.lo (s.regs.rbx.toBitVec.toNat - x.lo.toNat)) ∗ R))) :
    m ⊨ OutMem V x R ra t lg.y lg.φ s :=
  loop_out V (g := g) hw hbz hcs hlo
    (Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hw40))) hm)

end ConLecheX86.F2.Prove.F7.Binders
