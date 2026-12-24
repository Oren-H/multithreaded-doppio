import ConLecheX86.Prove.F7.MajorC
import ConLecheX86.Prove.F7.KCallX
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F7.KWalk
import ConLecheX86.Prove.Store.Acc
import ConLecheX86.M3a.RedBase
import X86WP.Heap.Store
import X86WP.Mech.Contract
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

def b27 : Program := ⸨prog|
iota_rec__pmin:
    movq 112(%rbp), %r13
    leaq (%r12,%r13), %rcx
    leaq 15(,%rcx,4), %rcx
    andq $-16, %rcx
    movq %rsp, %rax
    subq 56(%r14), %rax
    jb cl_exhausted⸩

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

section Model

variable (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (c us : Handle) (cv : CValH) (mI rP : Nat) (isK : Bool)
  (args : Array Handle)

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

/-- The bytes of a buffer of `m` u32 cells (`leaq 15(,%rcx,4), %rcx; andq $-16, %rcx`). -/
def rnd16 (m : Nat) : Nat := (4 * m + 15) / 16 * 16

def fireAddr (base : BitVec 64) (f : Nat) : BitVec 64 := if f = 0 then 0#64 else base + BitVec.ofNat 64 (8 * f)

def RecArea (e : EnvImg) (base : BitVec 64) (ws : List (BitVec 64)) (lim : Nat) : Prop :=
  (base = e.eb ∧ ws = e.ews ∧ lim = e.et) ∨ (base = e.rb ∧ ws = e.rws ∧ lim = e.rt)

/-- The word index of the recursor's first rule (c4's high half). -/
def rulesOff (ws : List (BitVec 64)) (o : Nat) : Nat := fld (ws.getD (o + 4) 0) 32 32

section Frame

variable [XHost]

/-- A buffer of u32 cells at `a` with its padding to `rnd16`. -/
def Buf (a : BitVec 64) (cs : List (BitVec 32)) : SepProp :=
  BufCells a cs ∗ memRegion (a + BitVec.ofNat 64 (4 * cs.length)) (rnd16 cs.length - 4 * cs.length)

end Frame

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

end Cuts

end ConLecheX86.Prove.F7.IotaRec
