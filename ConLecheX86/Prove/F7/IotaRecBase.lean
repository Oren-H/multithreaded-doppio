import ConLecheX86.Prove.F7.MajorC
import ConLecheX86.Prove.F7.KCallX
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F7.KWalk
import ConLecheX86.Prove.F5.SpineC
import AsmRead
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.Red ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName BufOK BufCells BufAcc hs)

namespace ConLecheX86.Prove.F7.IotaRec

open ConLecheX86.Prove.F7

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
    movq %r8, 32(%rbp)
    movq %r9, 40(%rbp)
    movl 24(%rdi), %eax
    movq %rax, 48(%rbp)
    movl 28(%rdi), %eax
    movq %rax, 56(%rbp)
    xorl %eax, %eax
    testl $256, 0(%rdi)
    setne %al
    movq %rax, 192(%rbp)
    movl 12(%rdi), %eax
    leaq 4(%rsi,%rax,8), %rax
    movq %rax, 200(%rbp)
    movl 8(%r15,%rdx,8), %eax
    movq %rax, 208(%rbp)
    movl 16(%rdi), %eax
    movq 48(%rbp), %rcx
    addq $1, %rcx⸩

def b1 : Program := ⸨prog|
iota_rec__peel:
    cmpb $7, 0(%r15,%rax,8)
    jne iota_rec__none
    movl 12(%r15,%rax,8), %eax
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
    movl 8(%r15,%rdx,8), %edx
    movq 0(%rbp), %rax
    movl 32(%rax), %ecx
    movl 36(%rax), %esi
    movq 8(%rbp), %rdi
    leaq (%rdi,%rsi,8), %rsi⸩

def b2 : Program := ⸨prog|
iota_rec__rule:
    testq %rcx, %rcx
    je iota_rec__none
    cmpl 0(%rsi), %edx
    je iota_rec__found
    addq $16, %rsi
    subq $1, %rcx
    jmp iota_rec__rule⸩

def b3 : Program := ⸨prog|
iota_rec__found:
    movq %rsi, 96(%rbp)
    movl 4(%rsi), %eax
    movq %rax, 112(%rbp)
    addq 104(%rbp), %rax
    cmpq 128(%rbp), %rax
    jne iota_rec__none
    movq 128(%rbp), %rcx
    leaq 15(,%rcx,4), %rcx
    andq $-16, %rcx
    movq %rsp, %rax
    subq 56(%r14), %rax
    jb cl_exhausted⸩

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
    xorl %ecx, %ecx
    testl %eax, %eax
    je iota_rec__fire0
    movq 8(%rbp), %rcx
    leaq (%rcx,%rax,8), %rcx⸩

def b5 : Program := ⸨prog|
iota_rec__fire0:
    movq %rcx, 136(%rbp)
    testq %rcx, %rcx
    jne iota_rec__nlev
    movq 72(%rbp), %rax
    movl 12(%rax), %eax
    movq 80(%rbp), %rcx
    movl (%rcx,%rax,8), %r12d
    jmp iota_rec__nocert⸩

def b6 : Program := ⸨prog|
iota_rec__nlev:
    movl 4(%rcx), %r12d⸩

def b7 : Program := ⸨prog|
iota_rec__nocert:
    cmpq $0, 192(%rbp)
    jne iota_rec__ok
    movq 72(%rbp), %rax
    movl 20(%rax), %edi
    callq env_find
    testq %rax, %rax
    je iota_rec__case3
    cmpb $4, 0(%rax)
    jne iota_rec__case3
    testl $131072, 0(%rax)
    je iota_rec__case3
    movl 12(%rax), %ecx
    movl (%rdx,%rcx,8), %ecx
    cmpq %r12, %rcx
    je iota_rec__ok⸩

def b8 : Program := ⸨prog|
iota_rec__case3:
    movq %r12, 152(%rbp)
    leaq 15(,%r12,4), %rcx
    andq $-16, %rcx
    movq %rsp, %rax
    subq 56(%r14), %rax
    jb cl_exhausted⸩

def b9 : Program := ⸨prog|
iota_rec__room2:
    cmpq %rcx, %rax
    jb cl_exhausted
    subq %rcx, %rsp
    movq %rsp, 144(%rbp)
    xorl %ebx, %ebx
    movq 136(%rbp), %rax
    testq %rax, %rax
    jne iota_rec__cp⸩

def b10 : Program := ⸨prog|
iota_rec__lp:
    cmpq %r12, %rbx
    je iota_rec__subst
    movq 72(%rbp), %rax
    movl 12(%rax), %eax
    movq 80(%rbp), %rcx
    leaq (%rcx,%rax,8), %rcx
    movl 4(%rcx,%rbx,4), %edi
    callq st_mk_lparam
    movq 144(%rbp), %rcx
    movl %eax, (%rcx,%rbx,4)
    addq $1, %rbx
    jmp iota_rec__lp⸩

def b11 : Program := ⸨prog|
iota_rec__cp:
    cmpq %r12, %rbx
    je iota_rec__subst
    movl 8(%rax,%rbx,4), %edx
    movq 144(%rbp), %rcx
    movl %edx, (%rcx,%rbx,4)
    addq $1, %rbx
    jmp iota_rec__cp⸩

def b12 : Program := ⸨prog|
iota_rec__subst:
    xorl %ebx, %ebx⸩

def b13 : Program := ⸨prog|
iota_rec__sub:
    cmpq %r12, %rbx
    je iota_rec__case
    movq 200(%rbp), %rdi
    movq 16(%rbp), %rax
    leaq 16(%r15,%rax,8), %rsi
    movq 208(%rbp), %rdx
    movq 144(%rbp), %rcx
    movl (%rcx,%rbx,4), %ecx
    callq lvl_subst
    movq 144(%rbp), %rcx
    movl %eax, (%rcx,%rbx,4)
    addq $1, %rbx
    jmp iota_rec__sub⸩

def b14 : Program := ⸨prog|
iota_rec__case:
    xorl %edi, %edi
    movq 72(%rbp), %rax
    movl 20(%rax), %esi
    movq 144(%rbp), %rdx
    movq %r12, %rcx
    callq iota_case_at
    testl %eax, %eax
    je iota_rec__ok⸩

/-- The block CC starts (no label: it follows `je iota_rec__ok` after `callq iota_case_at`). -/
def b14c : Program := ⸨prog|
    movq 88(%rbp), %rax
    movl 12(%r15,%rax,8), %r13d
    movl 8(%r15,%r13,8), %eax
    movq %rax, 184(%rbp)
    xorl %ebx, %ebx⸩

def b15 : Program := ⸨prog|
iota_rec__leq:
    cmpq %r12, %rbx
    je iota_rec__leqend
    cmpq 184(%rbp), %rbx
    je iota_rec__leqend
    leaq 16(%r15,%r13,8), %rax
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

def b16 : Program := ⸨prog|
iota_rec__leqend:
    cmpq 184(%rbp), %r12
    jne iota_rec__none
    movq 136(%rbp), %rax
    testq %rax, %rax
    je iota_rec__cplain
    cmpb $1, 0(%rax)
    jne iota_rec__cplain
    movl 4(%rax), %ecx
    leaq 7(,%rcx,4), %rcx
    andq $-8, %rcx
    leaq 8(%rax,%rcx), %r13
    movl (%r13), %ecx
    movq %rcx, 168(%rbp)
    leaq 15(,%rcx,4), %rcx
    andq $-16, %rcx
    movq %rsp, %rax
    subq 56(%r14), %rax
    jb cl_exhausted⸩

def b17 : Program := ⸨prog|
iota_rec__room3:
    cmpq %rcx, %rax
    jb cl_exhausted
    subq %rcx, %rsp
    movq %rsp, 160(%rbp)
    xorl %ebx, %ebx⸩

def b18 : Program := ⸨prog|
iota_rec__pin:
    cmpq 168(%rbp), %rbx
    je iota_rec__deq
    movq 200(%rbp), %rdi
    movq 16(%rbp), %rax
    leaq 16(%r15,%rax,8), %rsi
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

def b19 : Program := ⸨prog|
iota_rec__pinmin:
    movq 56(%rbp), %rcx
    testq %rcx, %rcx
    je iota_rec__pint
    subq $1, %rcx⸩

def b20 : Program := ⸨prog|
iota_rec__pint:
    callq inst_spine
    movq 160(%rbp), %rcx
    movl %eax, (%rcx,%rbx,4)
    addq $1, %rbx
    jmp iota_rec__pin⸩

def b21 : Program := ⸨prog|
iota_rec__cplain:
    movq 24(%rbp), %rax
    movq %rax, 160(%rbp)
    movq 104(%rbp), %rax
    movq 48(%rbp), %rcx
    addq $1, %rcx
    cmpq %rcx, %rax
    jbe iota_rec__cpmin
    movq %rcx, %rax⸩

def b22 : Program := ⸨prog|
iota_rec__cpmin:
    movq %rax, 168(%rbp)⸩

def b23 : Program := ⸨prog|
iota_rec__deq:
    movq 120(%rbp), %rdi
    movq 160(%rbp), %rsi
    movq 104(%rbp), %rdx
    cmpq 168(%rbp), %rdx
    jbe iota_rec__deqmin
    movq 168(%rbp), %rdx⸩

def b24 : Program := ⸨prog|
iota_rec__deqmin:
    movq 40(%rbp), %rcx
    callq defeq_list
    testl %eax, %eax
    je iota_rec__none
    movq 104(%rbp), %rax
    cmpq 168(%rbp), %rax
    jne iota_rec__none
    movl 88(%rbp), %edi
    callq const_ty_at
    movl %eax, %eax
    movq %rax, 176(%rbp)
    movl %eax, %edi
    movq 120(%rbp), %rsi
    movq 128(%rbp), %rdx
    movq 40(%rbp), %rcx
    callq iota_certs_full
    testl %eax, %eax
    je iota_rec__none
    movq 48(%rbp), %rax
    cmpq 56(%rbp), %rax
    je iota_rec__ok
    movq 176(%rbp), %rdi
    movq 120(%rbp), %rsi
    movq 104(%rbp), %rdx
    shlq $32, %rdx
    orq 128(%rbp), %rdx
    movq 56(%rbp), %rax
    movq 24(%rbp), %rcx
    leaq (%rcx,%rax,4), %rcx
    movq 48(%rbp), %r8
    subq %rax, %r8
    jae iota_rec__nidx
    xorl %r8d, %r8d⸩

def b25 : Program := ⸨prog|
iota_rec__nidx:
    movq 40(%rbp), %r9
    callq iota_index_ok
    testl %eax, %eax
    je iota_rec__none⸩

def b26 : Program := ⸨prog|
iota_rec__ok:
    movq 0(%rbp), %rax
    movl 8(%rax), %edi
    movq 88(%rbp), %rcx
    movl 8(%r15,%rcx,8), %esi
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

def b27 : Program := ⸨prog|
iota_rec__pmin:
    movq 112(%rbp), %r13
    leaq (%r12,%r13), %rcx
    leaq 15(,%rcx,4), %rcx
    andq $-16, %rcx
    movq %rsp, %rax
    subq 56(%r14), %rax
    jb cl_exhausted⸩

def b28 : Program := ⸨prog|
iota_rec__room4:
    cmpq %rcx, %rax
    jb cl_exhausted
    subq %rcx, %rsp
    xorl %ebx, %ebx
    movq 24(%rbp), %rsi⸩

def b29 : Program := ⸨prog|
iota_rec__va:
    cmpq %r12, %rbx
    je iota_rec__vm
    movl (%rsi,%rbx,4), %eax
    movl %eax, (%rsp,%rbx,4)
    addq $1, %rbx
    jmp iota_rec__va⸩

def b30 : Program := ⸨prog|
iota_rec__vm:
    movq 120(%rbp), %rsi
    movq 104(%rbp), %rax
    leaq (%rsi,%rax,4), %rsi
    leaq (%rsp,%r12,4), %rdi
    xorl %ebx, %ebx⸩

def b31 : Program := ⸨prog|
iota_rec__vb:
    cmpq %r13, %rbx
    je iota_rec__go
    movl (%rsi,%rbx,4), %eax
    movl %eax, (%rdi,%rbx,4)
    addq $1, %rbx
    jmp iota_rec__vb⸩

def b32 : Program := ⸨prog|
iota_rec__go:
    movl 184(%rbp), %edi
    leaq (%r12,%r13), %rdx
    leaq (%rsp,%rdx,4), %rsi
    xorl %ecx, %ecx
    callq inst_rev_range_m
    movl %eax, %eax
    jmp iota_rec__ret⸩

def b33 : Program := ⸨prog|
iota_rec__none:
    xorl %eax, %eax⸩

def b34 : Program := ⸨prog|
iota_rec__ret:
    movq %rbp, %rsp
    addq $216, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b14c ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34

section Model

variable (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (c us : Handle) (cv : CValH) (mI rP : Nat) (isK : Bool)
  (args : Array Handle)

/-- **From CD** (`iota_rec__ok`): the rule's body at the levels `us`, instantiated with the values. -/
def restD (cj : Handle) (margs : Array Handle) (cnP : Nat) : RM (Option Handle) := do
  let body ← ruleBodyAtH fe (ruleBodyCompute fe) (c, cj, us)
  let r ← instRev body (iotaValsH args (min rP (mI + 1)) margs cnP)
  pure (some r)

/-- The certificate from CC on (after `iotaCase3H` answered `true`): the level comparison, the parameters, the
telescope and index checks. `usL` = `lsView us`. -/
def okC (cj usj : Handle) (cnP : Nat) (rl : RecRuleH) (margs : Array Handle) (usL cmpLvls : List Handle) :
    RM Bool := do
  let oL ← isEquivListLH (← lsView usj) cmpLvls
  if ← fueled oL then do
    let argsL := args.toList.take (mI + 1)
    let margsL := margs.toList
    let cmpArgs : List Handle ←
      match rl.fire with
      | .nested _ pins => pinArgsH cv.lps usL (argsL.take rP) (rP - 1) pins
      | .plain => pure (argsL.take cnP)
      | .levels _ => pure (argsL.take cnP)
    if ← defEqListH fe eager k d (margsL.take cnP) cmpArgs then do
      let tyCtor ← constTyAtFH fe (constTyCompute fe) (← Red.mkE (.const cj usj))
      if ← iotaCertsFullH fe eager k d tyCtor margsL then
        iotaIndexOkH fe eager k d mI rP cnP tyCtor margsL ((argsL.take mI).drop rP)
      else pure false
    else pure false
  else pure false

/-- The certificate from CB on (`iota_rec__nocert`): `iotaNoCertH`, else the comparand levels and case 3. -/
def okB (cj usj : Handle) (cvj : CValH) (cnP : Nat) (induct : Handle) (rl : RecRuleH) (margs : Array Handle) :
    RM Bool := do
  if ← iotaNoCertH fe isK induct (recFireLevelCountH rl cvj.lps) then
    pure true
  else do
    let usL ← lsView us
    let cmpLvls : List Handle ←
      match rl.fire with
      | .nested lvls _ => substLsH cv.lps usL lvls
      | .plain => do substLsH cv.lps usL (← paramLs cvj.lps)
      | .levels lvls => substLsH cv.lps usL lvls
    if ← iotaCase3H fe eager k isK induct cmpLvls then
      okC fe eager k d cv mI rP args cj usj cnP rl margs usL cmpLvls
    else pure true

/-- **From CB**: the certificate, then the reduct or `none`. -/
def restB (cj usj : Handle) (cvj : CValH) (cnP : Nat) (induct : Handle) (rl : RecRuleH) (margs : Array Handle) :
    RM (Option Handle) := do
  let ok ← okB fe eager k d us cv mI rP isK args cj usj cvj cnP induct rl margs
  if ok then restD fe c us mI rP args cj margs cnP else pure none

end Model

section ModelRuns

variable {fe : EnvV} {eager : Bool} {k : KnotH} {d : Nat} {c us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool}
  {args : Array Handle} {cj usj : Handle} {cvj : CValH} {cnP : Nat} {induct : Handle} {rl : RecRuleH}
  {margs : Array Handle} {usL cmpLvls : List Handle} {σ σ' : RState}

end ModelRuns

/-! ## The model's runs of the front part (region A's exits): `none`, or `restB` -/

section FrontRuns

variable {fe : EnvV} {eager : Bool} {k : KnotH} {d : Nat} {c us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool}
  {rules : List RecRuleH} {args : Array Handle} {σ σ₁ : RState}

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

/-- The bytes of a buffer of `m` u32 cells (`leaq 15(,%rcx,4), %rcx; andq $-16, %rcx`). -/
def rnd16 (m : Nat) : Nat := (4 * m + 15) / 16 * 16

/-- Frame word `i` (byte offset `8 i` from `rbp`). -/
def slot (fr : List (BitVec 64)) (i : Nat) : BitVec 64 := fr.getD i 0#64

def fireAddr (base : BitVec 64) (f : Nat) : BitVec 64 := if f = 0 then 0#64 else base + BitVec.ofNat 64 (8 * f)

def RecArea (e : EnvImg) (base : BitVec 64) (ws : List (BitVec 64)) (lim : Nat) : Prop :=
  (base = e.eb ∧ ws = e.ews ∧ lim = e.et) ∨ (base = e.rb ∧ ws = e.rws ∧ lim = e.rt)

/-- The recursor's CREC unpacked (`CRecAt` of the call's `xi`): at word `ro` of the area at `base`. -/
def RecA {V : KView} (a : IRA) (en : EnvImg) (g : IRG V) : Prop :=
  RecArea en a.base g.aws g.alim ∧ a.R = a.base + BitVec.ofNat 64 (8 * g.ro) ∧
    CRecOK g.aws g.alim g.ro (.recInfo a.cv a.mI a.rP a.isK a.rules)

/-- The word index of the recursor's first rule (c4's high half). -/
def rulesOff (ws : List (BitVec 64)) (o : Nat) : Nat := fld (ws.getD (o + 4) 0) 32 32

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

/-- A buffer of u32 cells at `a` with its padding to `rnd16`. -/
def Buf (a : BitVec 64) (cs : List (BitVec 32)) : SepProp :=
  BufCells a cs ∗ memRegion (a + BitVec.ofNat 64 (4 * cs.length)) (rnd16 cs.length - 4 * cs.length)

end Frame

/-- The frame words the entry block writes (every cut): `R base us args nargs d mI rP` at 0..56, `isK` at 192, `ks`
(the recursor's level names: the u32 list cells `q, q+1, ..` of its area) at 200, `nus` at 208. -/
def FrE [XHost] (a : IRA) (img : StoreImg) (en : EnvImg) (fr : List (BitVec 64)) : Prop :=
  slot fr 0 = a.R ∧ slot fr 1 = a.base ∧ (slot fr 2).toNat = a.us ∧ slot fr 3 = a.buf ∧
    (slot fr 4).toNat = a.vs.length ∧ (slot fr 5).toNat = a.d ∧ (slot fr 6).toNat = a.mI ∧
    (slot fr 7).toNat = a.rP ∧ (slot fr 24).toNat = a.isK.toNat ∧
    (∃ q, slot fr 25 = a.base + BitVec.ofNat 64 (4 * q) ∧
      (KLoc.env a.base q).Holds img en a.cv.lps.length a.cv.lps) ∧
    (slot fr 26).toNat = a.cv.lps.length

/-- The frame words region A writes (CB on): `major' Cj base_j H rl cnP nfields margs km F` at 64..136. -/
def FrB {V : KView} (a : IRA) (_en : EnvImg) (g : IRG V) : Prop :=
  (slot g.fr 8).toNat = g.major ∧ slot g.fr 9 = g.Cj ∧ slot g.fr 10 = g.baseJ ∧ (slot g.fr 11).toNat = g.H ∧
    slot g.fr 12 = a.base + BitVec.ofNat 64 (8 * g.rw) ∧ (slot g.fr 13).toNat = g.cnP ∧
    (slot g.fr 14).toNat = g.rl.nfields ∧ slot g.fr 15 = g.mb ∧ (slot g.fr 16).toNat = g.margs.length ∧
    slot g.fr 17 = fireAddr a.base (fld (g.aws.getD (g.rw + 1) 0) 32 32)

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
    g.mb.toNat + rnd16 g.mvs.length = (fb t).toNat

/-- Every argument of the major is a live expression node (at `σ₁`; `LiveE.ext` carries it to the cut's state). -/
def MB2 {V : KView} (g : IRG V) : Prop := ∀ v ∈ g.margs, LiveE g.σ₁.store v

/-- A name node stays one in a larger store. -/
theorem isName_ext {st st' : Store} (hx : st.Ext st') {h : Handle} (hn : IsName st h) : IsName st' h := by
  obtain ⟨v, hv⟩ := hn
  exact ⟨v, hx.node? hv⟩

theorem fireLive_ext {st st' : Store} (hx : st.Ext st') : ∀ {f : RecRuleFireH}, FireLive st f → FireLive st' f
  | .plain, _ => trivial
  | .nested _ _, ⟨h1, h2⟩ => ⟨fun l hl => ConLecheX86.Link.isSome_decodeL_ext hx (h1 l hl),
      fun p hp => ConLecheX86.Link.isSome_decodeE_ext hx (h2 p hp)⟩
  | .levels _, h1 => fun l hl => ConLecheX86.Link.isSome_decodeL_ext hx (h1 l hl)

/-! ## The cuts -/

section Cuts

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (n : Nat)
  (x : KArgs (KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData)

/-- The contract's outcome: what every run from every cut reaches. -/
def Post : MachineState → Prop := (iotaRecC W K n).Outcome 0 x R ra t

/-- The model's argument array. -/
abbrev argsA (a : IRA) : Array Handle := (hs a.vs).toArray

/-- The model's run the contract names. -/
def theRun : RM (Option Handle) :=
  iotaRecH x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.us x.a.cv x.a.mI x.a.rP x.a.isK x.a.rules (argsA x.a)

/-- `restB` at the arguments and the ghosts. -/
def RB (g : IRG (KView.withEnv W)) : RM (Option Handle) :=
  restB x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.us x.a.cv x.a.mI x.a.rP x.a.isK (argsA x.a)
    g.cj g.usj g.cvj g.cnP g.induct g.rl g.margs.toArray

/-- What holds of the call at every inner cut: its alignment, DF, the contract's argument and access facts at the
call, the entry guard passed. -/
def EntryT : Prop :=
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ t.df = false ∧ (iotaRecC W K n).args x t ∧ (iotaRecC W K n).acc x t ∧
    x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat

/-- **The registers and the image at every inner cut**: `rbp` the frame base, `rsp` = `g.sp` (16-aligned, between
the stack area's bottom and the frame), `r14`/`r15`, DF and `Kept` as at the call; the image `g.xc` stands for
`g.σc` and keeps the call's geometry; the frame has 27 words, those of the entry block as written. -/
def InPre (g : IRG (KView.withEnv W)) (s : MachineData) : Prop :=
  EntryT W K n x t ∧
    s.regs.rbp.toBitVec = fb t ∧ s.regs.rsp.toBitVec = g.sp ∧ s.regs.r14 = t.regs.r14 ∧
    s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    g.sp.toNat % 16 = 0 ∧ x.lo.toNat ≤ g.sp.toNat ∧ g.sp.toNat ≤ (fb t).toNat ∧
    KRep (KView.withEnv W) x.fe g.xc g.σc ∧ KGeom (KView.withEnv W) x.x g.xc ∧ x.σ.store.Ext g.σc.store ∧
    g.φc ≤ x.φ ∧
    g.fr.length = 27 ∧ FrE x.a x.x.img x.x.env g.fr ∧ RecA x.a x.x.env g

/-- **The memory at every inner cut**: the image's cells, the knot words, the argument buffer, the stack area below
`rsp`, then the buffers `Bufs` (between `rsp` and the frame), the frame, the pushed words and the return cell, the
caller's frame `R`. -/
def InMem (g : IRG (KView.withEnv W)) (Bufs : SepProp) : SepProp :=
  KCells (KView.withEnv W) x.S x.B g.xc ∗ KnotWords x.S x.lim g.φc x.e ∗ BufCells x.a.buf x.a.vs ∗
    memRegion x.lo (g.sp.toNat - x.lo.toNat) ∗ (Bufs ∗ Frame t g.fr ∗ Saved t ra ∗ R)

end Cuts

end ConLecheX86.Prove.F7.IotaRec
