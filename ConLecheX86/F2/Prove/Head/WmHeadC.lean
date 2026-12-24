import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCallF
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.CtxF2
import ConLecheX86.F2.Prove.F7.CtxK
import ConLecheX86.F2.Prove.F7.Infer.BindCuts
import ConLecheX86.F2.Gen.OpenIf
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE resOH)
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Infer.Body.Bind (FvN)

namespace ConLecheX86.F2.Prove.Head.WmHead

def h0 : Program := ⸨prog|
wm_head:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $104, %rsp
  movq %rsp, %rbp
  movq %rsi, 0(%rbp)
  movq $8, 8(%rbp)
  movl $4, %eax
  cmpq %rax, %rdx
  cmovaq %rax, %rdx
  movq %rdx, 88(%rbp)
  movq $1, 3848(%r14)
  movq %rsi, %rdx
  xorl %esi, %esi
  callq whnf_core
  movl %eax, %ebx
  movl %eax, %r12d
  cmpb $6, (%r15,%rbx,4)
  jne wm_head__none
  testl $-65280, (%r15,%rbx,4)
  jne wm_head__none
  xorl %r13d, %r13d⸩

def h1 : Program := ⸨prog|
wm_head__bind:
  movl 4(%r15,%r12,4), %edi
  movl %edi, 16(%rbp,%r13,4)
  movl 8(%r15,%r12,4), %r12d
  leaq 32(%rbp,%r13,4), %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_c
  movq 0(%rbp), %rdi
  addq %r13, %rdi
  movl %eax, %esi
  movq %r13, %rdx
  callq ctx_open
  movl %eax, 32(%rbp,%r13,4)
  addq $1, %r13
  cmpb $6, (%r15,%r12,4)
  jne wm_head__body
  cmpq 88(%rbp), %r13
  jb wm_head__bind⸩

def h2 : Program := ⸨prog|
wm_head__body:
  movq %r13, 80(%rbp)
  movl %r12d, %edi
  leaq 32(%rbp,%r13,4), %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_c
  movl %eax, %r12d⸩

def h3 : Program := ⸨prog|
wm_head__loop:
  cmpw $0, 2(%r15,%r12,4)
  jne wm_head__whole
  subq $1, 8(%rbp)
  jb wm_head__close
  movl %r12d, %eax
  xorl %ecx, %ecx
  xorl %r8d, %r8d
  leaq 80(%rbp), %r13⸩

def h4 : Program := ⸨prog|
wm_head__arg:
  cmpb $5, (%r15,%rax,4)
  jne wm_head__head
  cmpq $8, %rcx
  jae wm_head__close
  movzbl 1(%r15,%rax,4), %edx
  andl $1, %edx
  addq %rdx, %r8
  movl 8(%r15,%rax,4), %edx
  subq $4, %r13
  movl %edx, (%r13)
  movl 4(%r15,%rax,4), %eax
  addq $1, %rcx
  jmp wm_head__arg⸩

def h5 : Program := ⸨prog|
wm_head__head:
  movq %r8, 88(%rbp)
  testq %rcx, %rcx
  je wm_head__close
  cmpb $4, (%r15,%rax,4)
  jne wm_head__close
  movl 8(%r15,%rax,4), %edx
  testb $24, 20(%r15,%rdx,4)
  jne wm_head__close
  movl 16(%r15,%rdx,4), %edx
  testl %edx, %edx
  je wm_head__close
  movq 1248(%r14), %r8
  leaq (%r8,%rdx,8), %r9
  cmpb $2, (%r9)
  jne wm_head__close
  movl 12(%r15,%rax,4), %r10d
  movl 12(%r9), %edx
  movl (%r8,%rdx,8), %edx
  cmpq %rdx, 8(%r15,%r10,4)
  jne wm_head__close
  movl %eax, %edi
  callq const_val_at
  cmpw $0, 2(%r15,%rax,4)
  jne wm_head__close
  movl %eax, %edi
  movq %r13, %rsi
  xorl %edx, %edx
  leaq 80(%rbp), %rcx
  subq %r13, %rcx
  shrq $2, %rcx
  subq 88(%rbp), %rcx
  callq mk_app_n
  movl %eax, %edi
  xorl %esi, %esi
  movq 0(%rbp), %rdx
  addq 80(%rbp), %rdx
  callq whnf_core
  cmpw $0, 2(%r15,%rax,4)
  jne wm_head__close
  movl %eax, %r12d
  movq 88(%rbp), %rcx
  leaq 80(%rbp), %r13
  shlq $2, %rcx
  subq %rcx, %r13
  movq %r13, %rsi⸩

def h6 : Program := ⸨prog|
wm_head__take:
  leaq 80(%rbp), %rax
  cmpq %rax, %rsi
  je wm_head__put
  cmpb $6, (%r15,%r12,4)
  jne wm_head__put
  movl 8(%r15,%r12,4), %r12d
  addq $4, %rsi
  jmp wm_head__take⸩

def h7 : Program := ⸨prog|
wm_head__put:
  movq %rsi, %rdx
  subq %r13, %rdx
  movq %rsi, %r13
  shrq $2, %rdx
  movl %r12d, %edi
  xorl %ecx, %ecx
  callq inst_rev_range_c
  movl %eax, %edi
  movq %r13, %rsi
  xorl %edx, %edx
  leaq 80(%rbp), %rcx
  subq %r13, %rcx
  shrq $2, %rcx
  callq mk_app_n
  movl %eax, %r12d
  jmp wm_head__loop⸩

def h8 : Program := ⸨prog|
wm_head__close:
  movl %r12d, %edi
  movq 0(%rbp), %rsi
  movq 80(%rbp), %rdx
  callq ctx_close
  movq 80(%rbp), %r12⸩

def h9 : Program := ⸨prog|
wm_head__lams:
  movl %eax, %esi
  movl 12(%rbp,%r12,4), %edi
  callq st_mk_lam
  subq $1, %r12
  jne wm_head__lams
  testl $-65280, (%r15,%rax,4)
  je wm_head__ret⸩

def h10 : Program := ⸨prog|
wm_head__whole:
  movl %ebx, %eax
  jmp wm_head__ret⸩

def h11 : Program := ⸨prog|
wm_head__none:
  xorl %eax, %eax⸩

def h12 : Program := ⸨prog|
wm_head__ret:
  movq $0, 3848(%r14)
  addq $104, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := h0 ++ h1 ++ h2 ++ h3 ++ h4 ++ h5 ++ h6 ++ h7 ++ h8 ++ h9 ++ h10 ++ h11 ++ h12

/-! ## The contract -/

/-- The arguments: the application, the depth, how many arguments wait behind it. -/
structure HA where
  P : Handle
  d : Nat
  nk : Nat

def HA.regs (σ : RState) (x : HA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.P ∧ t.regs.rsi.toBitVec.toNat = x.d ∧ t.regs.rdx.toBitVec.toNat = x.nk ∧ 1 ≤ x.nk ∧ LiveE σ.store x.P

/-- The bytes that the callees may use below the frame. -/
def hNeed : Nat := 131072

section

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (num : EnvV → Handle → Nat)

/-- **`wm_head` at rank `n`.** -/
noncomputable def wmHeadC (n : Nat) : Contract (KArgs (KView.withEnv W) HA) :=
  rmC (KView.withEnv W) { regs := HA.regs, res := resOH, need := hNeed } (fun x fe e => wmHeadHF2 fe (num fe) (K fe n e) x.P x.d x.nk) n

/-- What the text reads of a name beside its link: the flags of the operations on numbers. -/
def NumOK : Prop :=
  ∀ {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState}, KRep (KView.withEnv W) fe x σ → ∀ (c : Handle) (v : NodeN), σ.store.node? c = some (.n v) →
    (8 ≤ (x.img.us.getD (c + 5) 0#32).toNat % 32 ↔ 8 ≤ num fe c)

/-! ## The state at a cut -/

/-- The state, its image, the fuel, the frame's words: the binders' types, the variables, the spine's arguments, the steps left, the binders open, the word at 88. -/
structure HG where
  σ : RState
  x : KImg (KView.withEnv W)
  φ : Nat
  L16 : List (BitVec 32)
  L32 : List (BitVec 32)
  L48 : List (BitVec 32)
  w8 : BitVec 64
  w80 : BitVec 64
  w88 : BitVec 64

variable {W}

/-- The frame's own words, `b` its lowest byte. -/
def Loc (b : BitVec 64) (d : Nat) (g : HG W) : SepProp :=
  (b ↦₆₄ BitVec.ofNat 64 d) ∗ ((b + 8#64) ↦₆₄ g.w8) ∗ X86WP.Heap.pointsToWords32 (b + 16#64) g.L16 ∗ X86WP.Heap.pointsToWords32 (b + 32#64) g.L32 ∗
    X86WP.Heap.pointsToWords32 (b + 48#64) g.L48 ∗ ((b + 80#64) ↦₆₄ g.w80) ∗ ((b + 88#64) ↦₆₄ g.w88) ∗ memRegion (b + 96#64) 8

/-- The saved registers and the return cell. -/
def Saved (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec)

/-- **The memory at a cut.** -/
def HMem (y : KArgs (KView.withEnv W) HA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (g : HG W) : SepProp :=
  KCells (KView.withEnv W) y.S y.B g.x ∗ KnotWords y.S y.lim g.φ y.e ∗ memRegion y.lo (b.toNat - y.lo.toNat) ∗ Loc b y.a.d g ∗ Saved ra t ∗ R

/-- What the call gives: the registers and the stack at the entry. -/
structure Ent (n : Nat) (y : KArgs (KView.withEnv W) HA) (t : MachineData) : Prop where
  h14 : t.regs.r14.toBitVec = y.S
  h15 : t.regs.r15.toBitVec = y.B
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  area : StackArea y.lo t.regs.rsp.toBitVec
  slack : y.lo.toNat + cStackSlack ≤ y.lim.toNat
  need : y.lo.toNat + hNeed ≤ t.regs.rsp.toBitVec.toNat
  rank : y.φ ≤ n
  top : y.φ ≤ fuelTop
  acc : KAcc (KView.withEnv W) y.S y.B y.x
  nk : 1 ≤ y.a.nk
  d64 : y.a.d < 2 ^ 64

/-- **What every cut keeps**: the registers that no region moves, the state's image, its growth over the call's; `b` is the frame's lowest byte. -/
structure Core (n : Nat) (y : KArgs (KView.withEnv W) HA) (t : MachineData) (b : BitVec 64) (g : HG W) (s : MachineData) : Prop where
  ent : Ent n y t
  rsp : s.regs.rsp.toBitVec = b
  rbp : s.regs.rbp.toBitVec = b
  fr : b = t.regs.rsp.toBitVec - 136#64
  df : s.df = false
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  rep : KRep (KView.withEnv W) y.fe g.x g.σ
  geom : KGeom (KView.withEnv W) y.x g.x
  ext : ExtC y.σ.store g.σ.store
  fuel : g.φ ≤ y.φ
  pads : KPadsKept y.σ.store g.σ.store y.x.img g.x.img
  l16 : g.L16.length = 4
  l32 : g.L32.length = 4
  l48 : g.L48.length = 8

/-- What was open at the call put back: the image says nothing of it. -/
theorem Core.back (hcf : CtxFree (KView.withEnv W)) {n : Nat} {y : KArgs (KView.withEnv W) HA} {t : MachineData} {b : BitVec 64} {g : HG W} {s : MachineData}
    (h : Core n y t b g s) : Core n y t b { g with σ := putCtx g.σ y.σ.store.ctx } s ∧ y.σ.store.Ext (putCtx g.σ y.σ.store.ctx).store :=
  ⟨{ h with rep := hcf.rep _ h.rep, ext := h.ext.withCtx _ }, h.ext.back⟩

/-- `rest` under the variables `vs`: what was open at the call, `G`, stands open again behind it. With no variable `G` is open already. -/
def goM (vs : List Handle) (G : List Handle) (rest : RM Handle) : RM Handle := if vs = [] then rest else under G rest

/-- **The model from the first question on.** -/
noncomputable def core (n : Nat) (y : KArgs (KView.withEnv W) HA) : RM Handle := headFormHF2 y.fe (num y.fe) (K y.fe n y.e) y.a.d y.a.P y.a.nk

/-- What is left behind a step, `j` more allowed. -/
noncomputable def stepsM (n : Nat) (y : KArgs (KView.withEnv W) HA) (R : Handle) (ts vs : List Handle) (j : Nat) (E : Handle) : RM Handle :=
  headLoopHF2 y.fe (num y.fe) (K y.fe n y.e) (y.a.d + vs.length) j E >>= headEndHF2 y.a.d R ts vs

structure Binds (y : KArgs (KView.withEnv W) HA) (g : HG W) (R : Handle) (ts vs : List Handle) : Prop where
  liveR : LiveE g.σ.store R
  tlen : ts.length = vs.length
  le4 : vs.length ≤ 4
  tw : g.L16.take vs.length = ts.map (BitVec.ofNat 32)
  vw : g.L32.take vs.length = vs.map (BitVec.ofNat 32)
  tlive : ∀ a ∈ ts, LiveE g.σ.store a
  vlive : ∀ a ∈ vs, LiveE g.σ.store a
  nest : FvN g.σ y.a.d vs
  ctx0 : vs = [] → g.σ.store.ctx = y.σ.store.ctx

/-- The binders all open: `n ≥ 1` of them, the word at 80; `rbx` holds `R`, `r12` the term under way. -/
structure Open (y : KArgs (KView.withEnv W) HA) (g : HG W) (R : Handle) (ts vs : List Handle) (E : Handle) (s : MachineData) : Prop where
  binds : Binds y g R ts vs
  pos : vs ≠ []
  w80 : g.w80 = BitVec.ofNat 64 vs.length
  rbx : s.regs.rbx.toBitVec.toNat = R
  r12 : s.regs.r12.toBitVec.toNat = E
  liveE : LiveE g.σ.store E

/-- The spine's arguments `as`, in the last places of the frame's array; none has a loose variable (`inst_rev_range_c` asks it of them). -/
structure Args (b : BitVec 64) (g : HG W) (as : List Handle) : Prop where
  le8 : as.length ≤ 8
  aw : g.L48.drop (8 - as.length) = as.map (BitVec.ofNat 32)
  live : ∀ a ∈ as, LiveE g.σ.store a
  rng : ∀ a ∈ as, g.σ.store.lbr a = 0

/-- The place of the array's end less `k` units. -/
def argAt (b : BitVec 64) (k : Nat) : BitVec 64 := b + BitVec.ofNat 64 (80 - 4 * k)

/-! ## The cuts -/

/-- The labels with the values that the text holds there. -/
inductive Cut (W : KView) where
  | bind (g : HG W) (R b : Handle) (ts vs : List Handle)
  /-- all are open, `b` stands under them -/
  | body (g : HG W) (R b : Handle) (ts vs : List Handle)
  /-- `j` steps left from `E` -/
  | loop (g : HG W) (R E : Handle) (ts vs : List Handle) (j : Nat)
  /-- the spine of `E`: `e` is next, `as` passed, `m` of the applications passed hold a variable; `j` steps left behind this one -/
  | arg (g : HG W) (R E : Handle) (ts vs : List Handle) (j : Nat) (e : Handle) (as : List Handle) (m : Nat)
  /-- the spine's end: the head `h` -/
  | head (g : HG W) (R E : Handle) (ts vs : List Handle) (j : Nat) (h : Handle) (as : List Handle) (m : Nat)
  /-- the answer `w₀` of the piece; `i` of its lambdas have taken an argument of `bs`, `w` stands under them -/
  | take (g : HG W) (R : Handle) (ts vs : List Handle) (j : Nat) (w₀ : Handle) (bs : List Handle) (i : Nat) (w : Handle)
  /-- no more is taken -/
  | put (g : HG W) (R : Handle) (ts vs : List Handle) (j : Nat) (w₀ : Handle) (bs : List Handle) (i : Nat) (w : Handle)
  /-- the steps are over -/
  | close (g : HG W) (R E : Handle) (ts vs : List Handle)
  /-- `i` lambdas are to be made over `c` -/
  | lams (g : HG W) (R : Handle) (ts vs : List Handle) (i : Nat) (c : Handle)
  /-- the answer is `whnfCore`'s, `R` -/
  | whole (g : HG W) (R : Handle)
  /-- there is no form -/
  | none (g : HG W)
  /-- the answer `v` -/
  | ret (g : HG W) (v : Handle)

/-- **The cut table**, behind the first question: `y` is the call with the word at `3848` set. -/
def cuts (n : Nat) (y : KArgs (KView.withEnv W) HA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) : Cuts (Cut W) where
  lab
    | .bind .. => "wm_head__bind" | .body .. => "wm_head__body" | .loop .. => "wm_head__loop" | .arg .. => "wm_head__arg"
    | .head .. => "wm_head__head" | .take .. => "wm_head__take" | .put .. => "wm_head__put" | .close .. => "wm_head__close" | .lams .. => "wm_head__lams"
    | .whole .. => "wm_head__whole" | .none .. => "wm_head__none" | .ret .. => "wm_head__ret"
  pre
    | .bind g Q e ts vs => fun s => Core n y t b g s ∧ Binds y g Q ts vs ∧ (∃ ty e', g.σ.store.viewE? e = some (.lam ty e')) ∧ vs.length < min y.a.nk 4 ∧
        s.regs.rbx.toBitVec.toNat = Q ∧ s.regs.r12.toBitVec.toNat = e ∧ s.regs.r13.toBitVec.toNat = vs.length ∧ g.w8 = 8#64 ∧ g.w88 = BitVec.ofNat 64 (min y.a.nk 4) ∧
        core K num n y y.σ = goM vs y.σ.store.ctx (headOpenHF2 y.fe (num y.fe) (K y.fe n y.e) y.a.d Q (min y.a.nk 4 - vs.length) e ts vs) g.σ
    | .body g Q e ts vs => fun s => Core n y t b g s ∧ Binds y g Q ts vs ∧ vs ≠ [] ∧ LiveE g.σ.store e ∧
        s.regs.rbx.toBitVec.toNat = Q ∧ s.regs.r12.toBitVec.toNat = e ∧ s.regs.r13.toBitVec.toNat = vs.length ∧ g.w8 = 8#64 ∧
        core K num n y y.σ = under y.σ.store.ctx (headBodyHF2 y.fe (num y.fe) (K y.fe n y.e) y.a.d Q e ts vs) g.σ
    | .loop g Q E ts vs j => fun s => Core n y t b g s ∧ Open y g Q ts vs E s ∧ j ≤ 8 ∧ g.w8 = BitVec.ofNat 64 j ∧
        core K num n y y.σ = under y.σ.store.ctx (stepsM K num n y Q ts vs j E) g.σ
    | .arg g Q E ts vs j e as m => fun s => Core n y t b g s ∧ Open y g Q ts vs E s ∧ j < 8 ∧ g.w8 = BitVec.ofNat 64 j ∧ Args b g as ∧ LiveE g.σ.store e ∧
        g.σ.store.lbr E = 0 ∧ g.σ.store.lbr e = 0 ∧ m ≤ as.length ∧ headSpine g.σ.store 8 E [] 0 = headSpine g.σ.store (8 - as.length) e as m ∧
        s.regs.rax.toBitVec.toNat = e ∧ s.regs.rcx.toBitVec.toNat = as.length ∧ s.regs.r8.toBitVec.toNat = m ∧ s.regs.r13.toBitVec = argAt b as.length ∧
        core K num n y y.σ = under y.σ.store.ctx (stepsM K num n y Q ts vs (j + 1) E) g.σ
    | .head g Q E ts vs j h as m => fun s => Core n y t b g s ∧ Open y g Q ts vs E s ∧ j < 8 ∧ g.w8 = BitVec.ofNat 64 j ∧ Args b g as ∧ LiveE g.σ.store h ∧
        g.σ.store.lbr E = 0 ∧ m ≤ as.length ∧ headSpine g.σ.store 8 E [] 0 = some (h, as, m) ∧
        s.regs.rax.toBitVec.toNat = h ∧ s.regs.rcx.toBitVec.toNat = as.length ∧ s.regs.r8.toBitVec.toNat = m ∧ s.regs.r13.toBitVec = argAt b as.length ∧
        core K num n y y.σ = under y.σ.store.ctx (stepsM K num n y Q ts vs (j + 1) E) g.σ
    | .take g Q ts vs j w₀ bs i w => fun s => Core n y t b g s ∧ Open y g Q ts vs w s ∧ j < 8 ∧ g.w8 = BitVec.ofNat 64 j ∧ Args b g bs ∧ i ≤ bs.length ∧
        takeLams g.σ.store bs.length w₀ = ((takeLams g.σ.store (bs.length - i) w).1, (takeLams g.σ.store (bs.length - i) w).2 + i) ∧
        s.regs.r13.toBitVec = argAt b bs.length ∧ s.regs.rsi.toBitVec = argAt b (bs.length - i) ∧
        core K num n y y.σ = under y.σ.store.ctx (headTakeHF2 w₀ bs >>= stepsM K num n y Q ts vs j) g.σ
    | .put g Q ts vs j w₀ bs i w => fun s => Core n y t b g s ∧ Open y g Q ts vs w s ∧ j < 8 ∧ g.w8 = BitVec.ofNat 64 j ∧ Args b g bs ∧ i ≤ bs.length ∧
        takeLams g.σ.store bs.length w₀ = (w, i) ∧ s.regs.r13.toBitVec = argAt b bs.length ∧ s.regs.rsi.toBitVec = argAt b (bs.length - i) ∧
        core K num n y y.σ = under y.σ.store.ctx (headTakeHF2 w₀ bs >>= stepsM K num n y Q ts vs j) g.σ
    | .close g Q E ts vs => fun s => Core n y t b g s ∧ Open y g Q ts vs E s ∧
        core K num n y y.σ = under y.σ.store.ctx (headEndHF2 y.a.d Q ts vs (some E)) g.σ
    | .lams g Q ts vs i c => fun s => Core n y t b g s ∧ Binds y g Q ts vs ∧ 1 ≤ i ∧ i ≤ ts.length ∧ LiveE g.σ.store c ∧
        s.regs.rbx.toBitVec.toNat = Q ∧ s.regs.r12.toBitVec.toNat = i ∧ s.regs.rax.toBitVec.toNat = c ∧
        core K num n y y.σ = under y.σ.store.ctx (headFormOfF2 Q (ts.take i) c) g.σ
    | .whole g Q => fun s => Core n y t b g s ∧ core K num n y y.σ = .ok (Q, g.σ) ∧ y.σ.store.Ext g.σ.store ∧ s.regs.rbx.toBitVec.toNat = Q ∧ LiveE g.σ.store Q
    | .none g => fun s => Core n y t b g s ∧ core K num n y y.σ = .ok (0, g.σ) ∧ y.σ.store.Ext g.σ.store
    | .ret g v => fun s => Core n y t b g s ∧ core K num n y y.σ = .ok (v, g.σ) ∧ y.σ.store.Ext g.σ.store ∧ s.regs.rax.toBitVec.toNat = v ∧ (v = 0 ∨ LiveE g.σ.store v)
  mem
    | .bind g .. => fun _ => SepProp.Satisfies (HMem y R ra t b g)
    | .body g .. => fun _ => SepProp.Satisfies (HMem y R ra t b g)
    | .loop g .. => fun _ => SepProp.Satisfies (HMem y R ra t b g)
    | .arg g .. => fun _ => SepProp.Satisfies (HMem y R ra t b g)
    | .head g .. => fun _ => SepProp.Satisfies (HMem y R ra t b g)
    | .take g .. => fun _ => SepProp.Satisfies (HMem y R ra t b g)
    | .put g .. => fun _ => SepProp.Satisfies (HMem y R ra t b g)
    | .close g .. => fun _ => SepProp.Satisfies (HMem y R ra t b g)
    | .lams g .. => fun _ => SepProp.Satisfies (HMem y R ra t b g)
    | .whole g _ => fun _ => SepProp.Satisfies (HMem y R ra t b g)
    | .none g => fun _ => SepProp.Satisfies (HMem y R ra t b g)
    | .ret g _ => fun _ => SepProp.Satisfies (HMem y R ra t b g)
  meas
    | .bind _ _ _ _ vs => fun _ => 900 - vs.length
    | .body .. => fun _ => 800
    | .loop _ _ _ _ _ j => fun _ => 100 + 32 * j
    | .arg _ _ _ _ _ j _ as _ => fun _ => 100 + 32 * j + 31 - as.length
    | .head _ _ _ _ _ j .. => fun _ => 100 + 32 * j + 20
    | .take _ _ _ _ j _ bs i _ => fun _ => 100 + 32 * j + 10 + (bs.length - i)
    | .put _ _ _ _ j .. => fun _ => 100 + 32 * j + 1
    | .close .. => fun _ => 50
    | .lams _ _ _ _ i _ => fun _ => 10 + i
    | .whole .. => fun _ => 1
    | .none .. => fun _ => 1
    | .ret .. => fun _ => 0

end

end ConLecheX86.F2.Prove.Head.WmHead
