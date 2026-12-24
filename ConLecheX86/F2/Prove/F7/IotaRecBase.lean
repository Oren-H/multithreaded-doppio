-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F5.SpineC2
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.IotaRecBase
open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.Red ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName BufOK BufCells BufAcc hs)

namespace ConLecheX86.F2.Prove.F7.IotaRec
open_if_ns ConLecheX86.Prove.F7.IotaRec
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaRec

open_if_ns ConLecheX86.F2.Prove.F7

def b0 : Program := ⸨prog|
iota_rec:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $216, %rsp
    movq %rsp, %rbp
    movq %rdi, 0(%rbp)
    movq %rsi, 8(%rbp)
    movq %rdx, 16(%rbp)
    movq %rcx, 24(%rbp)
    movq %r9, 40(%rbp)
    movl 24(%rdi), %eax
    movq %rax, 48(%rbp)
    movl 28(%rdi), %eax
    movq %rax, 56(%rbp)
    xorl %eax, %eax
    testl $256, 0(%rdi)
    setne %al
    movq %rax, 192(%rbp)
    movl 16(%rdi), %eax
    movq 48(%rbp), %rcx
    addq $1, %rcx⸩

def b1 : Program := ⸨prog|
iota_rec__peel:
    cmpb $7, 0(%r15,%rax,4)
    jne iota_rec__none
    movl 8(%r15,%rax,4), %eax
    subq $1, %rcx
    jne iota_rec__peel
    movq 48(%rbp), %rax
    movq 24(%rbp), %rcx
    movl (%rcx,%rax,4), %edx
    movq 0(%rbp), %rdi
    movq 8(%rbp), %rsi
    movq 40(%rbp), %rcx
    callq prepare_major
    testq %rdx, %rdx
    je iota_rec__none
    movl %eax, %eax
    movq %rax, 64(%rbp)
    movq %rdx, 72(%rbp)
    movq %rcx, 80(%rbp)
    movl 24(%rdx), %ecx
    movq %rcx, 104(%rbp)
    movl %eax, %edi
    callq spine_len
    movq %rax, 128(%rbp)
    movq %rdx, 88(%rbp)
    movl 8(%r15,%rdx,4), %edx
    movq 0(%rbp), %rax
    movl 32(%rax), %ecx
    movl 36(%rax), %esi
    movq 8(%rbp), %rdi
    leaq (%rdi,%rsi,8), %rsi⸩

def b4 : Program := ⸨prog|
iota_rec__room1:
    cmpq %rcx, %rax
    jb cl_exhausted
    subq %rcx, %rsp
    movq %rsp, 120(%rbp)
    movl 64(%rbp), %edi
    movq %rsp, %rsi
    movq 128(%rbp), %rdx
    callq spine_fill
    movq 96(%rbp), %rsi
    movl 12(%rsi), %eax
    xorl %r10d, %r10d
    testl %eax, %eax
    je iota_rec__fire0
    movq 8(%rbp), %r10
    leaq (%r10,%rax,8), %r10⸩

def b5 : Program := ⸨prog|
iota_rec__fire0:
    testq %r10, %r10
    jne iota_rec__nlev
    movq 72(%rbp), %rax
    movl 12(%rax), %eax
    movq 80(%rbp), %rcx
    movl (%rcx,%rax,8), %r12d
    jmp iota_rec__nocert⸩

def b6 : Program := ⸨prog|
iota_rec__nlev:
    movl 4(%r10), %r12d⸩

def b8 : Program := ⸨prog|
iota_rec__case3:
    movq %r10, 136(%rbp)
    movq (%rbp), %rax
    movl 12(%rax), %eax
    movq 8(%rbp), %rcx
    leaq 4(%rcx,%rax,8), %rax
    movq %rax, 200(%rbp)
    movq 16(%rbp), %rax
    movl 8(%r15,%rax,4), %eax
    movq %rax, 208(%rbp)
    movq %r12, 152(%rbp)
    leaq 15(,%r12,4), %rcx
    andq $-16, %rcx
    movq %rsp, %rax
    subq 56(%r14), %rax
    jb cl_exhausted⸩

def b13 : Program := ⸨prog|
iota_rec__sub:
    cmpq %r12, %rbx
    je iota_rec__case
    movq 200(%rbp), %rdi
    movq 16(%rbp), %rax
    leaq 16(%r15,%rax,4), %rsi
    movq 208(%rbp), %rdx
    movq 144(%rbp), %rcx
    movl (%rcx,%rbx,4), %ecx
    callq lvl_subst
    movq 144(%rbp), %rcx
    movl %eax, (%rcx,%rbx,4)
    addq $1, %rbx
    jmp iota_rec__sub⸩

/-- `iota_rec__case:`, up to the block CC (9 instructions). -/
def b14 : Program := ⸨prog|
iota_rec__case:
    xorl %edi, %edi
    movq 72(%rbp), %rax
    movl 20(%rax), %esi
    movq 144(%rbp), %rdx
    movq %r12, %rcx
    movq 40(%rbp), %r8
    callq asks_case_at
    testl %eax, %eax
    je iota_rec__ok⸩
/-- The block CC starts (no label: it follows `je iota_rec__ok` after `callq iota_case_at`). -/
def b14c : Program := ⸨prog|
    movq 88(%rbp), %rax
    movl 12(%r15,%rax,4), %r13d
    movl 8(%r15,%r13,4), %eax
    movq %rax, 184(%rbp)
    xorl %ebx, %ebx⸩

def b15 : Program := ⸨prog|
iota_rec__leq:
    cmpq %r12, %rbx
    je iota_rec__leqend
    cmpq 184(%rbp), %rbx
    je iota_rec__leqend
    leaq 16(%r15,%r13,4), %rax
    movl (%rax,%rbx,4), %edi
    movq 144(%rbp), %rax
    movl (%rax,%rbx,4), %esi
    callq lvl_equiv
    cmpl $2, %eax
    je cl_decline
    testl %eax, %eax
    je iota_rec__none
    addq $1, %rbx
    jmp iota_rec__leq⸩

def b18 : Program := ⸨prog|
iota_rec__pin:
    cmpq 168(%rbp), %rbx
    je iota_rec__deq
    movq 200(%rbp), %rdi
    movq 16(%rbp), %rax
    leaq 16(%r15,%rax,4), %rsi
    movq 208(%rbp), %rdx
    movl 4(%r13,%rbx,4), %ecx
    callq inst_lparams
    movl %eax, %edi
    movq 24(%rbp), %rsi
    movq 56(%rbp), %rdx
    movq 48(%rbp), %rcx
    addq $1, %rcx
    cmpq %rcx, %rdx
    jbe iota_rec__pinmin
    movq %rcx, %rdx⸩

def b26 : Program := ⸨prog|
iota_rec__ok:
    movq 0(%rbp), %rax
    movl 8(%rax), %edi
    movq 88(%rbp), %rcx
    movl 8(%r15,%rcx,4), %esi
    movq 16(%rbp), %rdx
    callq rule_body_at
    movl %eax, %eax
    movq %rax, 184(%rbp)
    movq 56(%rbp), %r12
    movq 48(%rbp), %rax
    addq $1, %rax
    cmpq %rax, %r12
    jbe iota_rec__pmin
    movq %rax, %r12⸩

def b28 : Program := ⸨prog|
iota_rec__room4:
    cmpq %rcx, %rax
    jb cl_exhausted
    subq %rcx, %rsp
    xorl %ebx, %ebx
    movq 24(%rbp), %rsi
    cmpq %r12, %rbx
    je iota_rec__vm⸩

def b29 : Program := ⸨prog|
iota_rec__va:
    movl (%rsi,%rbx,4), %eax
    movl %eax, (%rsp,%rbx,4)
    addq $1, %rbx
    cmpq %r12, %rbx
    jne iota_rec__va⸩

def b30 : Program := ⸨prog|
iota_rec__vm:
    movq 120(%rbp), %rsi
    movq 104(%rbp), %rax
    leaq (%rsi,%rax,4), %rsi
    leaq (%rsp,%r12,4), %rdi
    xorl %ebx, %ebx
    cmpq %r13, %rbx
    je iota_rec__go⸩

def b31 : Program := ⸨prog|
iota_rec__vb:
    movl (%rsi,%rbx,4), %eax
    movl %eax, (%rdi,%rbx,4)
    addq $1, %rbx
    cmpq %r13, %rbx
    jne iota_rec__vb⸩

def code : Program := b0 ++ b1 ++ ConLecheX86.Prove.F7.IotaRec.b2 ++ ConLecheX86.Prove.F7.IotaRec.b3 ++ b4 ++ b5 ++ b6 ++ ConLecheX86.Prove.F7.IotaRec.b7 ++ b8 ++ ConLecheX86.Prove.F7.IotaRec.b9 ++ ConLecheX86.Prove.F7.IotaRec.b10 ++ ConLecheX86.Prove.F7.IotaRec.b11 ++ ConLecheX86.Prove.F7.IotaRec.b12 ++ b13 ++ b14 ++ b14c ++ b15 ++ ConLecheX86.Prove.F7.IotaRec.b16 ++ ConLecheX86.Prove.F7.IotaRec.b17 ++ b18 ++ ConLecheX86.Prove.F7.IotaRec.b19 ++ ConLecheX86.Prove.F7.IotaRec.b20 ++ ConLecheX86.Prove.F7.IotaRec.b21 ++ ConLecheX86.Prove.F7.IotaRec.b22 ++ ConLecheX86.Prove.F7.IotaRec.b23 ++ ConLecheX86.Prove.F7.IotaRec.b24 ++ ConLecheX86.Prove.F7.IotaRec.b25 ++ b26 ++ ConLecheX86.Prove.F7.IotaRec.b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ ConLecheX86.Prove.F7.IotaRec.b32 ++ ConLecheX86.Prove.F7.IotaRec.b33 ++ ConLecheX86.Prove.F7.IotaRec.b34

/-- The directives before the CC block `b14c`. -/
def ccOff : Nat := (b0 ++ b1 ++ ConLecheX86.Prove.F7.IotaRec.b2 ++ ConLecheX86.Prove.F7.IotaRec.b3 ++ b4 ++ b5 ++ b6 ++ ConLecheX86.Prove.F7.IotaRec.b7 ++ b8 ++ ConLecheX86.Prove.F7.IotaRec.b9 ++ ConLecheX86.Prove.F7.IotaRec.b10 ++ ConLecheX86.Prove.F7.IotaRec.b11 ++ ConLecheX86.Prove.F7.IotaRec.b12 ++ b13 ++ b14).length

section Model

variable (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (c us : Handle) (cv : CValH) (mI rP : Nat) (isK : Bool)
  (args : Array Handle)

/-- **From CD** (`iota_rec__ok`): the rule's body at the levels `us`, instantiated with the values. -/
noncomputable def restD (cj : Handle) (margs : Array Handle) (cnP : Nat) : RM (Option Handle) := do
  let body ← ruleBodyAtH fe (ruleBodyComputeF2 fe) (c, cj, us)
  let r ← instRevF2 body (iotaValsH args (min rP (mI + 1)) margs cnP)
  pure (some r)

/-- The certificate from CC on (after `iotaCase3H` answered `true`): the level comparison, the parameters, the
telescope and index checks. `usL` = `lsView us`. -/
noncomputable def okC (cj usj : Handle) (cnP : Nat) (rl : RecRuleH) (margs : Array Handle) (usL cmpLvls : List Handle) :
    RM Bool := do
  let oL ← isEquivListLHF2 (← lsView usj) cmpLvls
  if ← fueled oL then do
    let argsL := args.toList.take (mI + 1)
    let margsL := margs.toList
    let cmpArgs : List Handle ←
      match rl.fire with
      | .nested _ pins => pinArgsHF2 cv.lps usL (argsL.take rP) (rP - 1) pins
      | .plain => pure (argsL.take cnP)
      | .levels _ => pure (argsL.take cnP)
    if ← defEqListH fe eager k d (margsL.take cnP) cmpArgs then do
      let tyCtor ← constTyAtFH fe (constTyComputeF2 fe) (← Red.mkEF2 (.const cj usj))
      if ← iotaCertsFullHF2 fe eager k d tyCtor margsL then
        iotaIndexOkHF2 fe eager k d mI rP cnP tyCtor margsL ((argsL.take mI).drop rP)
      else pure false
    else pure false
  else pure false

/-- The certificate from CB on (`iota_rec__nocert`): `iotaNoCertH`, else the comparand levels and case 3. -/
noncomputable def okB (cj usj : Handle) (cvj : CValH) (cnP : Nat) (induct : Handle) (rl : RecRuleH) (margs : Array Handle) :
    RM Bool := do
  if ← iotaNoCertH fe isK induct (recFireLevelCountH rl cvj.lps) then
    pure true
  else do
    let usL ← lsView us
    let cmpLvls : List Handle ←
      match rl.fire with
      | .nested lvls _ => substLsHF2 cv.lps usL lvls
      | .plain => do substLsHF2 cv.lps usL (← paramLsF2 cvj.lps)
      | .levels lvls => substLsHF2 cv.lps usL lvls
    if ← asks (iotaCase3HF2 fe eager k d isK induct cmpLvls) then
      okC fe eager k d cv mI rP args cj usj cnP rl margs usL cmpLvls
    else pure true

/-- **From CB**: the certificate, then the reduct or `none`. -/
noncomputable def restB (cj usj : Handle) (cvj : CValH) (cnP : Nat) (induct : Handle) (rl : RecRuleH) (margs : Array Handle) :
    RM (Option Handle) := do
  let ok ← okB fe eager k d us cv mI rP isK args cj usj cvj cnP induct rl margs
  if ok then restD fe c us mI rP args cj margs cnP else pure none

/-- **From CC**: the rest of the certificate, then the reduct or `none`. -/
noncomputable def restC (cj usj : Handle) (cnP : Nat) (rl : RecRuleH) (margs : Array Handle) (usL cmpLvls : List Handle) :
    RM (Option Handle) := do
  let ok ← okC fe eager k d cv mI rP args cj usj cnP rl margs usL cmpLvls
  if ok then restD fe c us mI rP args cj margs cnP else pure none

end Model

section ModelRuns

variable {fe : EnvV} {eager : Bool} {k : KnotH} {d : Nat} {c us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool}
  {args : Array Handle} {cj usj : Handle} {cvj : CValH} {cnP : Nat} {induct : Handle} {rl : RecRuleH}
  {margs : Array Handle} {usL cmpLvls : List Handle} {σ σ' : RState}

/-- `restB` after the certificate answered `b`. -/
theorem restB_run {b : Bool} (h : okB fe eager k d us cv mI rP isK args cj usj cvj cnP induct rl margs σ = .ok (b, σ')) :
    restB fe eager k d c us cv mI rP isK args cj usj cvj cnP induct rl margs σ =
      (if b then restD fe c us mI rP args cj margs cnP else pure none) σ' :=
  RM.bind_ok h

/-- The certificate by the stored facts (case 2, or a K recursor): `okB` answers `true`. -/
theorem okB_nocert (h : iotaNoCertH fe isK induct (recFireLevelCountH rl cvj.lps) σ = .ok (true, σ')) :
    okB fe eager k d us cv mI rP isK args cj usj cvj cnP induct rl margs σ = .ok (true, σ') :=
  RM.ite_true h

end ModelRuns

/-! ## The model's runs of the front part (region A's exits): `none`, or `restB` -/

section FrontRuns

variable {fe : EnvV} {eager : Bool} {k : KnotH} {d : Nat} {c us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool}
  {rules : List RecRuleH} {args : Array Handle} {σ σ₁ : RState}

theorem get_run : (get : RM RState) σ = .ok (σ, σ) := rfl

theorem readS_run' {α : Type} {f : Store → Option α} {a : α} (h : f σ.store = some a) :
    Red.readS f σ = .ok (a, σ) := by
  simp [Red.readS, h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
    StateT.pure, Except.pure, Except.bind]

theorem spineArg_run (h : mI < args.size) : spineArgHF2 args mI σ = .ok (args.getD mI 0, σ) := by
  unfold spineArgHF2; rw [dif_pos h]; simp [Array.getD, h]; rfl

theorem appArgsArr_run {e : Handle} {L : List Handle} (h : Red.appArgsAccS σ.store e [] = some L) :
    appArgsArr e σ = .ok (L.toArray, σ) := by
  show (Red.appArgs e >>= fun a => pure a.toArray) σ = _
  rw [RM.bind_ok (show Red.appArgs e σ = .ok (L, σ) from readS_run' (f := fun st => Red.appArgsAccS st e []) h)]
  rfl

/-- The peel fails: `none`, the state unchanged. -/
theorem run_peel_fail (hpeel : (Red.peelPisS σ.store (mI + 1) cv.type).isSome = false) :
    iotaRecHF2 fe eager k d c us cv mI rP isK rules args σ = .ok (none, σ) := by
  unfold iotaRecHF2
  rw [RM.bind_ok get_run]
  simp only [hpeel, Bool.false_eq_true, ite_false]
  rfl

/-- The major stays stuck: `none`. -/
theorem run_stuck {e : Handle} (hpeel : (Red.peelPisS σ.store (mI + 1) cv.type).isSome = true)
    (hmI : mI < args.size)
    (hpm : prepareMajorHF2 fe eager k d c isK rules (args.getD mI 0) σ = .ok (.stuck e, σ₁)) :
    iotaRecHF2 fe eager k d c us cv mI rP isK rules args σ = .ok (none, σ₁) := by
  unfold iotaRecHF2
  rw [RM.bind_ok get_run]
  simp only [hpeel, ite_true]
  rw [RM.bind_ok (spineArg_run hmI), RM.bind_ok hpm]
  rfl

/-- No rule for the constructor: `none`. -/
theorem run_norule {major cj usj : Handle} {cvj : CValH} {cnP nF : Nat} {induct : Handle}
    (hpeel : (Red.peelPisS σ.store (mI + 1) cv.type).isSome = true) (hmI : mI < args.size)
    (hpm : prepareMajorHF2 fe eager k d c isK rules (args.getD mI 0) σ =
      .ok (.ctor major cj usj cvj cnP nF induct, σ₁))
    (hf : rules.find? (fun r' => r'.ctor == cj) = none) :
    iotaRecHF2 fe eager k d c us cv mI rP isK rules args σ = .ok (none, σ₁) := by
  unfold iotaRecHF2
  rw [RM.bind_ok get_run]
  simp only [hpeel, ite_true]
  rw [RM.bind_ok (spineArg_run hmI), RM.bind_ok hpm]
  simp only [hf]
  rfl

/-- The major's argument count is not `cnP + nfields`: `none`. -/
theorem run_km {major cj usj : Handle} {cvj : CValH} {cnP nF : Nat} {induct : Handle} {rl : RecRuleH}
    {L : List Handle}
    (hpeel : (Red.peelPisS σ.store (mI + 1) cv.type).isSome = true) (hmI : mI < args.size)
    (hpm : prepareMajorHF2 fe eager k d c isK rules (args.getD mI 0) σ =
      .ok (.ctor major cj usj cvj cnP nF induct, σ₁))
    (hf : rules.find? (fun r' => r'.ctor == cj) = some rl)
    (ha : Red.appArgsAccS σ₁.store major [] = some L) (hsz : L.length ≠ cnP + rl.nfields) :
    iotaRecHF2 fe eager k d c us cv mI rP isK rules args σ = .ok (none, σ₁) := by
  unfold iotaRecHF2
  rw [RM.bind_ok get_run]
  simp only [hpeel, ite_true]
  rw [RM.bind_ok (spineArg_run hmI), RM.bind_ok hpm]
  simp only [hf]
  rw [RM.bind_ok (appArgsArr_run ha)]
  simp only [List.size_toArray, hsz, ite_false]
  rfl

theorem run_cb {major cj usj : Handle} {cvj : CValH} {cnP nF : Nat} {induct : Handle} {rl : RecRuleH}
    {L : List Handle}
    (hpeel : (Red.peelPisS σ.store (mI + 1) cv.type).isSome = true) (hmI : mI < args.size)
    (hpm : prepareMajorHF2 fe eager k d c isK rules (args.getD mI 0) σ =
      .ok (.ctor major cj usj cvj cnP nF induct, σ₁))
    (hf : rules.find? (fun r' => r'.ctor == cj) = some rl)
    (ha : Red.appArgsAccS σ₁.store major [] = some L) (hsz : L.length = cnP + rl.nfields) :
    iotaRecHF2 fe eager k d c us cv mI rP isK rules args σ =
      restB fe eager k d c us cv mI rP isK args cj usj cvj cnP induct rl L.toArray σ₁ := by
  unfold iotaRecHF2
  rw [RM.bind_ok get_run]
  simp only [hpeel, ite_true]
  rw [RM.bind_ok (spineArg_run hmI), RM.bind_ok hpm]
  simp only [hf]
  rw [RM.bind_ok (appArgsArr_run ha)]
  simp only [List.size_toArray, hsz, ite_true]
  rfl

end FrontRuns

/-! ## The ghost record, the frame, the buffers -/

/-- **The values a run has fixed at a cut** (the arguments are `x.a`'s: `R base us buf vs d c cv mI rP isK rules`).
A field a cut does not constrain is free there. -/
structure IRG (V : KView) where
  /-- the image, the model state and the fuel at the cut -/
  xc : KImg V
  σc : RState
  φc : Nat
  /-- the frame's 27 words (at `rbp`) and `rsp` -/
  fr : List (BitVec 64)
  sp : BitVec 64
  /-- the model state after `prepare_major` -/
  σ₁ : RState
  /-- the recursor's CREC: its word offset `ro` in its environment area, the area's words and word count -/
  ro : Nat
  aws : List (BitVec 64)
  alim : Nat
  /-- the major's view `.ctor major cj usj cvj cnP nF induct` (prepare_major's answer) -/
  major : Handle
  cj : Handle
  usj : Handle
  cvj : CValH
  cnP : Nat
  nF : Nat
  induct : Handle
  /-- the constructor's CREC and its list base (prepare_major's `rdx`, `rcx`) -/
  Cj : BitVec 64
  baseJ : BitVec 64
  /-- the major's head, the const node `cj usj` (spine_len's `rdx`) -/
  H : Handle
  /-- the rule found and its word index in the recursor's area (`base + 8 rw`) -/
  rl : RecRuleH
  rw : Nat
  /-- the major's arguments (model) and the margs buffer: its address and cells -/
  margs : List Handle
  mb : BitVec 64
  mvs : List (BitVec 32)
  /-- `lsView us`, the comparand levels (model) and their buffer: its address and cells -/
  usL : List Handle
  cmpLvls : List Handle
  lb : BitVec 64
  lvs : List (BitVec 32)

/-- The frame base (`rbp`): the entry `rsp` less the four pushes and the 216-byte frame. -/
def fb (t : MachineData) : BitVec 64 := t.regs.rsp.toBitVec - 248#64

/-- Frame word `i` (byte offset `8 i` from `rbp`). -/
def slot (fr : List (BitVec 64)) (i : Nat) : BitVec 64 := fr.getD i 0#64

/-- The recursor's CREC unpacked (`CRecAt` of the call's `xi`): at word `ro` of the area at `base`; its level names
are the u32 list cells behind the offset in word `ro + 1`. -/
def RecA {V : KView} (a : IRA) (en : EnvImg) (g : IRG V) : Prop :=
  ConLecheX86.Prove.F7.IotaRec.RecArea en a.base g.aws g.alim ∧ a.R = a.base + BitVec.ofNat 64 (8 * g.ro) ∧
    CRecOK g.aws g.alim g.ro (.recInfo a.cv a.mI a.rP a.isK a.rules) ∧
    ∀ img : StoreImg2, ConLecheX86.F2.Prove.F7.KLoc.Holds img en a.cv.lps.length a.cv.lps
      (KLoc.env a.base (2 * fld (g.aws.getD (g.ro + 1) 0) 32 32 + 1))

section Frame

variable [XHost]

/-- The return cell and the four pushed words (`rbx`, `rbp`, `r12`, `r13` of the call). -/
def Saved (t : MachineData) (ra : Int64) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec)

/-- The 27 frame words at `rbp`. -/
def Frame (t : MachineData) (fr : List (BitVec 64)) : SepProp := fb t ↦₆₄* fr

end Frame

def FrE (a : IRA) (fr : List (BitVec 64)) : Prop :=
  slot fr 0 = a.R ∧ slot fr 1 = a.base ∧ (slot fr 2).toNat = a.us ∧ slot fr 3 = a.buf ∧
    (slot fr 5).toNat = a.d ∧ (slot fr 6).toNat = a.mI ∧ (slot fr 7).toNat = a.rP ∧
    (slot fr 24).toNat = a.isK.toNat

/-- The frame words written before the rule loop (CA2 on): `major' Cj base_j H` at 64..88, `cnP` at 104, `km` (the
major's argument count, spine_len's) at 128. -/
def FrA {V : KView} (g : IRG V) : Prop :=
  (slot g.fr 8).toNat = g.major ∧ slot g.fr 9 = g.Cj ∧ slot g.fr 10 = g.baseJ ∧ (slot g.fr 11).toNat = g.H ∧
    (slot g.fr 13).toNat = g.cnP ∧ Red.numArgsS g.σ₁.store g.major 0 = some (slot g.fr 16).toNat

/-- The frame words region A writes (CB on): `major' Cj base_j H rl cnP nfields margs km` at 64..128. -/
def FrB {V : KView} (a : IRA) (g : IRG V) : Prop :=
  (slot g.fr 8).toNat = g.major ∧ slot g.fr 9 = g.Cj ∧ slot g.fr 10 = g.baseJ ∧ (slot g.fr 11).toNat = g.H ∧
    slot g.fr 12 = a.base + BitVec.ofNat 64 (8 * g.rw) ∧ (slot g.fr 13).toNat = g.cnP ∧
    (slot g.fr 14).toNat = g.rl.nfields ∧ slot g.fr 15 = g.mb ∧ (slot g.fr 16).toNat = g.margs.length

def fireOf {V : KView} (a : IRA) (g : IRG V) : BitVec 64 :=
  ConLecheX86.Prove.F7.IotaRec.fireAddr a.base (fld (g.aws.getD (g.rw + 1) 0) 32 32)

def FrF [XHost] {V : KView} (a : IRA) (img : StoreImg2) (en : EnvImg) (g : IRG V) : Prop :=
  FrB a g ∧ slot g.fr 17 = fireOf a g ∧
    (∃ q, slot g.fr 25 = a.base + BitVec.ofNat 64 (4 * q) ∧
      ConLecheX86.F2.Prove.F7.KLoc.Holds img en a.cv.lps.length a.cv.lps (KLoc.env a.base q)) ∧
    (slot g.fr 26).toNat = a.cv.lps.length

/-- The facts of the major's view (CA2 on): the constructor's CREC (prepare_major's `rdx`, `rcx`), the major is
live, its head is the const node `H` = `cj usj` (at `σ₁`). -/
def MA {V : KView} (en : EnvImg) (g : IRG V) : Prop :=
  CRecAt en (.ctorInfo g.cvj g.cnP g.nF g.induct) g.Cj g.baseJ ∧ LiveE g.σ₁.store g.major ∧
    Red.appFnS g.σ₁.store g.major = some g.H ∧ g.σ₁.store.viewE? g.H = some (.const g.cj g.usj)

/-- The names of the major's view (CA2 on; MajorRes): `cj` is a u32 handle (the const node's name word: `H` is live
in the store of `σ₁`, whose image's word count is at most `2^32`, `StoreImgOK` = `KRep`'s first conjunct), the
inductive and the constructor's level names are name nodes (at `σ₁`; `isName_ext` carries them to a later store). -/
def MN {V : KView} (g : IRG V) : Prop :=
  g.cj < 2 ^ 32 ∧ IsName g.σ₁.store g.induct ∧ ∀ p ∈ g.cvj.lps, IsName g.σ₁.store p

/-- The facts of the major's view, the rule and the margs buffer (CB on): the constructor's CREC, the rule's
record, the rule is the first with constructor `cj`, `km = cnP + nfields`, the buffer's cells are the major's
arguments, the store facts at `σ₁` (prepare_major's state; `Ext` to the cut's), the buffer ends at the frame. -/
def MB [XHost] {V : KView} (a : IRA) (en : EnvImg) (t : MachineData) (g : IRG V) : Prop :=
  CRecAt en (.ctorInfo g.cvj g.cnP g.nF g.induct) g.Cj g.baseJ ∧
    RuleAt g.aws g.alim g.rw g.rl ∧
    a.rules.find? (fun r' => r'.ctor == g.cj) = some g.rl ∧
    g.margs.length = g.cnP + g.rl.nfields ∧ g.mvs.length = g.margs.length ∧ hs g.mvs = g.margs ∧
    LiveE g.σ₁.store g.major ∧ Red.appFnS g.σ₁.store g.major = some g.H ∧
    g.σ₁.store.viewE? g.H = some (.const g.cj g.usj) ∧ Red.appArgsAccS g.σ₁.store g.major [] = some g.margs ∧
    g.σ₁.store.Ext g.σc.store ∧
    g.mb.toNat + ConLecheX86.Prove.F7.IotaRec.rnd16 g.mvs.length = (fb t).toNat

/-- Every argument of the major is a live expression node (at `σ₁`; `LiveE.ext` carries it to the cut's state). -/
def MB2 {V : KView} (g : IRG V) : Prop := ∀ v ∈ g.margs, LiveE g.σ₁.store v

/-! ## The cuts -/

section Cuts

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (n : Nat)
  (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData)

/-- The contract's outcome: what every run from every cut reaches. -/
def Post : MachineState → Prop := (iotaRecC W K n).Outcome 0 x R ra t

/-- The model's argument array. -/
abbrev argsA (a : IRA) : Array Handle := (hs a.vs).toArray

/-- The model's run the contract names. -/
noncomputable def theRun : RM (Option Handle) :=
  iotaRecHF2 x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.us x.a.cv x.a.mI x.a.rP x.a.isK x.a.rules (argsA x.a)

/-- `restB` at the arguments and the ghosts. -/
noncomputable def RB (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) : RM (Option Handle) :=
  restB x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.us x.a.cv x.a.mI x.a.rP x.a.isK (argsA x.a)
    g.cj g.usj g.cvj g.cnP g.induct g.rl g.margs.toArray

/-- `restC` at the arguments and the ghosts. -/
noncomputable def RC (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) : RM (Option Handle) :=
  restC x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.us x.a.cv x.a.mI x.a.rP (argsA x.a)
    g.cj g.usj g.cnP g.rl g.margs.toArray g.usL g.cmpLvls

/-- `restD` at the arguments and the ghosts. -/
noncomputable def RD (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) : RM (Option Handle) :=
  restD x.fe x.a.c x.a.us x.a.mI x.a.rP (argsA x.a) g.cj g.margs.toArray g.cnP

/-- **The function's entry** (`iota_rec`): the call's registers and memory (the contract's pre, its knot words
folded). -/
def Entry (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (iotaRecC W K n).args x s ∧ (iotaRecC W K n).acc x s ∧
    s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ BufCells x.a.buf x.a.vs ∗
        memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)

/-- What holds of the call at every inner cut: its alignment, DF, the contract's argument and access facts at the
call, the entry guard passed. -/
def EntryT : Prop :=
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ t.df = false ∧ (iotaRecC W K n).args x t ∧ (iotaRecC W K n).acc x t ∧
    x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat

/-- **The registers and the image at every inner cut**: `rbp` the frame base, `rsp` = `g.sp` (16-aligned, between
the stack area's bottom and the frame), `r14`/`r15`, DF and `Kept` as at the call; the image `g.xc` stands for
`g.σc` and keeps the call's geometry; the frame has 27 words, those of the entry block as written. -/
def InPre (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (s : MachineData) : Prop :=
  EntryT W K n x t ∧
    s.regs.rbp.toBitVec = fb t ∧ s.regs.rsp.toBitVec = g.sp ∧ s.regs.r14 = t.regs.r14 ∧
    s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    g.sp.toNat % 16 = 0 ∧ x.lo.toNat ≤ g.sp.toNat ∧ g.sp.toNat ≤ (fb t).toNat ∧
    KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe g.xc g.σc ∧ KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x g.xc ∧ x.σ.store.Ext g.σc.store ∧
    g.φc ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store g.σc.store x.x.img g.xc.img ∧
    g.fr.length = 27 ∧ FrE x.a g.fr ∧ RecA x.a x.x.env g

/-- **The memory at every inner cut**: the image's cells, the knot words, the argument buffer, the stack area below
`rsp`, then the buffers `Bufs` (between `rsp` and the frame), the frame, the pushed words and the return cell, the
caller's frame `R`. -/
def InMem (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (Bufs : SepProp) : SepProp :=
  KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B g.xc ∗ KnotWords x.S x.lim g.φc x.e ∗ BufCells x.a.buf x.a.vs ∗
    memRegion x.lo (g.sp.toNat - x.lo.toNat) ∗ (Bufs ∗ Frame t g.fr ∗ Saved t ra ∗ R)

/-- **CA2, at `iota_rec__rule`** (the rule loop's head; `i` rules scanned, none of them for `cj`): the peel held,
prepare_major answered `.ctor major cj usj cvj cnP nF induct` with the state `σ₁` (= the cut's), spine_len gave
`km` and `H`; `rcx` = the rules left, `rsi` = the next rule's address, `rdx` = `cj`; `rsp` = the frame base (no
buffer yet). -/
def XA2 (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (i : Nat) (s : MachineData) : Prop :=
  InPre W K n x t g s ∧ FrA g ∧ MA x.x.env g ∧ MN g ∧ g.sp = fb t ∧ g.σc = g.σ₁ ∧
    (Red.peelPisS x.σ.store (x.a.mI + 1) x.a.cv.type).isSome = true ∧
    prepareMajorHF2 x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.isK x.a.rules ((argsA x.a).getD x.a.mI 0) x.σ =
      .ok (.ctor g.major g.cj g.usj g.cvj g.cnP g.nF g.induct, g.σ₁) ∧
    i ≤ x.a.rules.length ∧ s.regs.rcx.toBitVec.toNat = x.a.rules.length - i ∧
    s.regs.rsi.toBitVec = x.a.base + BitVec.ofNat 64 (8 * (ConLecheX86.Prove.F7.IotaRec.rulesOff g.aws g.ro + 2 * i)) ∧
    s.regs.rdx.toBitVec.toNat = g.cj ∧ (∀ rl ∈ x.a.rules.take i, rl.ctor ≠ g.cj) ∧
    s.dmem ⊨ InMem W x R ra t g emp

def XB (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (s : MachineData) : Prop :=
  InPre W K n x t g s ∧ FrB x.a g ∧ MB x.a x.x.env t g ∧ MB2 g ∧ MN g ∧ g.sp = g.mb ∧ x.lim.toNat ≤ g.sp.toNat ∧
    s.regs.r12.toBitVec.toNat = recFireLevelCountH g.rl g.cvj.lps ∧ s.regs.r10.toBitVec = fireOf x.a g ∧
    theRun W K n x x.σ = RB W K n x g g.σc ∧
    s.dmem ⊨ InMem W x R ra t g (ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs)

/-- The address of CC (the block `b14c`, after `je iota_rec__ok` in `iota_rec__case`) for the code at `k`. -/
def ccAddr (k : Nat) : Int64 := Host.addrOf (k + ccOff)

/-- **CC, at `b14c`**: CB's facts, and `iota_case_at` answered `true` on the comparand levels `cmpLvls` (`n` level
nodes in the buffer at `lb` = `rsp`, just below the margs buffer; `lb` at 144, `n` at 152, `r12` = `n`); `usL` =
`lsView us`; the model's run is `restC` from the cut's state. -/
def XC (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (s : MachineData) : Prop :=
  InPre W K n x t g s ∧ FrF x.a x.x.img x.x.env g ∧ MB x.a x.x.env t g ∧ MB2 g ∧ MN g ∧ g.sp = g.lb ∧ x.lim.toNat ≤ g.sp.toNat ∧
    s.regs.r12.toBitVec.toNat = recFireLevelCountH g.rl g.cvj.lps ∧
    slot g.fr 18 = g.lb ∧ (slot g.fr 19).toNat = recFireLevelCountH g.rl g.cvj.lps ∧
    g.lvs.length = recFireLevelCountH g.rl g.cvj.lps ∧ hs g.lvs = g.cmpLvls ∧
    (∀ v ∈ g.cmpLvls, (g.σc.store.viewL? v).isSome) ∧ g.σc.store.viewLs? x.a.us = some g.usL ∧
    g.usL.length = x.a.cv.lps.length ∧
    g.lb.toNat + ConLecheX86.Prove.F7.IotaRec.rnd16 g.lvs.length = g.mb.toNat ∧
    theRun W K n x x.σ = RC W K n x g g.σc ∧
    s.dmem ⊨ InMem W x R ra t g (ConLecheX86.Prove.F7.IotaRec.Buf g.lb g.lvs ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs)

/-- **CD, at `iota_rec__ok`**: CB's facts, the certificate held; between `rsp` and the margs buffer the bytes of
the buffers of B and C (free); the model's run is `restD` from the cut's state. -/
def XD (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (s : MachineData) : Prop :=
  InPre W K n x t g s ∧ FrB x.a g ∧ MB x.a x.x.env t g ∧ MB2 g ∧ MN g ∧ g.sp.toNat ≤ g.mb.toNat ∧
    x.lim.toNat ≤ g.sp.toNat ∧
    theRun W K n x x.σ = RD W x g g.σc ∧
    s.dmem ⊨ InMem W x R ra t g (memRegion g.sp (g.mb.toNat - g.sp.toNat) ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs)

/-- **none, at `iota_rec__none`**: the model's run answered `none` with the cut's state; the bytes between `rsp`
and the frame are free. -/
def XN (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (s : MachineData) : Prop :=
  InPre W K n x t g s ∧
    theRun W K n x x.σ = .ok (none, g.σc) ∧
    s.dmem ⊨ InMem W x R ra t g (memRegion g.sp ((fb t).toNat - g.sp.toNat))

/-- The caller's name facts at the cut's store (from the call's `IRA.regs` and `Ext`): the recursor's name (= `c`),
every rule's constructor, every rule's fire record (`FireLive`). -/
theorem InPre.live {g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {s : MachineData} (h : InPre W K n x t g s) :
    IsName g.σc.store x.a.cv.name ∧ IsName g.σc.store x.a.c ∧ (∀ rl ∈ x.a.rules, IsName g.σc.store rl.ctor) ∧
      ∀ rl ∈ x.a.rules, FireLive g.σc.store rl.fire := by
  obtain ⟨⟨-, -, ⟨⟨-, -, hregs, -⟩, -⟩, -⟩, -, -, -, -, -, -, -, -, -, -, -, hX, -⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, hc, -, hrn, hnm, hfl⟩ := hregs
  refine ⟨ConLecheX86.Prove.F7.IotaRec.isName_ext hX hnm, hc ▸ ConLecheX86.Prove.F7.IotaRec.isName_ext hX hnm, fun rl hr => ConLecheX86.Prove.F7.IotaRec.isName_ext hX (hrn rl hr),
    fun rl hr => ConLecheX86.Prove.F7.IotaRec.fireLive_ext hX (hfl rl hr)⟩

end Cuts

end ConLecheX86.F2.Prove.F7.IotaRec
