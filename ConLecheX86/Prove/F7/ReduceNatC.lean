import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.Prove.F7.OffCycle
import Kraken.X64.Parser

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLeche.Cached
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F7.ReduceNat

open ConLecheX86.Prove.F7

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

/-- The entry, the guard, the views of `e` and its head; the binary arm up to the first operand's literal. -/
def b0 : Program := ⸨prog|
reduce_nat:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    cmpb $5, (%r15,%rdi,8)
    jne reduce_nat__none0
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rsi, %r12
    movl 8(%r15,%rdi,8), %eax
    movl 12(%r15,%rdi,8), %ebp
    movzbl (%r15,%rax,8), %ecx
    cmpl $4, %ecx
    je reduce_nat__one
    cmpl $5, %ecx
    jne reduce_nat__none
    movl 8(%r15,%rax,8), %ecx
    movl 12(%r15,%rax,8), %ebx
    cmpb $4, (%r15,%rcx,8)
    jne reduce_nat__none
    movl 12(%r15,%rcx,8), %edx
    cmpq $0, 8(%r15,%rdx,8)
    jne reduce_nat__none
    movl 8(%r15,%rcx,8), %edx
    movzbl 20(%r15,%rdx,8), %eax
    andl $31, %eax
    subl $8, %eax
    jbe reduce_nat__none
    cmpl $14, %eax
    ja reduce_nat__none
    subl $1, %eax
    movl %ebx, %edi
    movl %eax, %ebx
    movq %r12, %rsi
    callq whnf
    cmpb $9, (%r15,%rax,8)
    je reduce_nat__a_lit
    cmpl 8472(%r14), %eax
    jne reduce_nat__none
    xorl %edi, %edi
    callq st_mk_natlit⸩

/-- The second operand. -/
def b1 : Program := ⸨prog|
reduce_nat__a_lit:
    shlq $32, %rax
    orq %rax, %rbx
    movl %ebp, %edi
    movq %r12, %rsi
    callq whnf
    cmpb $9, (%r15,%rax,8)
    je reduce_nat__b_lit
    cmpl 8472(%r14), %eax
    jne reduce_nat__none
    xorl %edi, %edi
    callq st_mk_natlit⸩

/-- The operation. -/
def b2 : Program := ⸨prog|
reduce_nat__b_lit:
    movl %eax, %edx
    movq %rbx, %rsi
    shrq $32, %rsi
    movl %ebx, %edi
    callq nat_binop
    jmp reduce_nat__ret⸩

/-- The `succ` arm up to its operand's literal. -/
def b3 : Program := ⸨prog|
reduce_nat__one:
    movl 12(%r15,%rax,8), %edx
    cmpq $0, 8(%r15,%rdx,8)
    jne reduce_nat__none
    movl 8(%r15,%rax,8), %edx
    cmpl 8212(%r14), %edx
    jne reduce_nat__none
    movl $1, %edi
    callq lit_ok
    testl %eax, %eax
    je reduce_nat__none
    movl %ebp, %edi
    movq %r12, %rsi
    callq whnf
    cmpb $9, (%r15,%rax,8)
    je reduce_nat__s_lit
    cmpl 8472(%r14), %eax
    jne reduce_nat__none
    xorl %edi, %edi
    callq st_mk_natlit⸩

def b4 : Program := ⸨prog|
reduce_nat__s_lit:
    movl %eax, %edi
    callq nat_succ
    jmp reduce_nat__ret⸩

def b5 : Program := ⸨prog|
reduce_nat__none:
    xorl %eax, %eax⸩

def b6 : Program := ⸨prog|
reduce_nat__ret:
    popq %r12
    popq %rbp
    popq %rbx
    retq⸩

def b7 : Program := ⸨prog|
reduce_nat__none0:
    xorl %eax, %eax
    retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7

/-! ## The callees off the cycle, in the knot form at `fuelTop` -/

/-- `lit_ok(edi 1)`: the mask `LIT_NAT_BIT`. -/
def litNat.regs (_ : RState) (_ : Unit) (t : MachineData) : Prop := t.regs.rdi.toBitVec.toNat % 2 ^ 32 = 1

/-- `nat_succ(rdi h)`: a literal node of the value `n`. -/
structure HN where
  h : Handle
  n : Nat

def HN.regs (σ : RState) (x : HN) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.h ∧ σ.store.node? x.h = some (.e (.natLit x.n))

/-- `nat_binop(rdi op, rsi h1, rdx h2)`: the operation's code (`NatBinOp`'s constructor order, as `nat_binop.s`),
two literal nodes. -/
structure BinA where
  op : NatBinOp
  h1 : Handle
  n1 : Nat
  h2 : Handle
  n2 : Nat

def BinA.regs (σ : RState) (x : BinA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.op.ctorIdx ∧ t.regs.rsi.toBitVec.toNat = x.h1 ∧
    t.regs.rdx.toBitVec.toNat = x.h2 ∧ σ.store.node? x.h1 = some (.e (.natLit x.n1)) ∧
    σ.store.node? x.h2 = some (.e (.natLit x.n2))

/-- `nat_succ`'s model: the `succ` arm's tail of `reduceNatH`, verbatim. -/
def succM (x : HN) (_ : EnvV) (_ : Bool) : RM H := do
  let maxNatSize ← maxNatSizeH
  if natSizeBytes (x.n + 1) > maxNatSize then failE natNumeralTooBig
  mkNatLitH (x.n + 1)

/-- `nat_binop`'s model: the binary arm's tail of `reduceNatH`, verbatim. -/
def binM (x : BinA) (fe : EnvV) (_ : Bool) : RM H := do
  let maxNatSize ← maxNatSizeH
  match natOpRefusal maxNatSize x.op x.n1 x.n2 with
  | some err => failE err
  | none =>
    match natBinOpValue x.op x.n1 x.n2 with
    | .inl v =>
      if natResultRefused maxNatSize x.op (.lit (.natVal v)) then
        failE natNumeralTooBig
      mkNatLitH v
    | .inr t => mkConstWk fe (if t then .boolTrueName else .boolFalseName) (← lsNil)

variable (V : KView) [XHost]

/-- **`lit_ok(edi 1)`** in the knot form: `eax` = M3c's `natLitV fe` (con-leche `natLitStoredBy`, a read). -/
def litNatK (nd : Nat) : Contract (KArgs V Unit) :=
  rmC V { regs := litNat.regs, res := resB, need := nd } (fun _ fe _ => natLitV fe) fuelTop

/-- **`nat_succ(rdi h)`** in the knot form: `rax` = the literal `n + 1` (or the model's refusal: a give-up). -/
def succK (nd : Nat) : Contract (KArgs V HN) :=
  rmC V { regs := HN.regs, res := resH, need := nd } succM fuelTop

/-- **`nat_binop(rdi op, rsi h1, rdx h2)`** in the knot form: `rax` = the result node (or a give-up). -/
def binopK (nd : Nat) : Contract (KArgs V BinA) :=
  rmC V { regs := BinA.regs, res := resH, need := nd } binM fuelTop

/-! ## What the text reads besides the nodes: one hypothesis on the view -/

/-- The H area's two slots and the name-flag bytes, at the view `fe`, the store `st`, the arena words `ws`, the H
cells `hs` (slot `i` at `S + 8192 + 4 i`). -/
def RnFacts (fe : EnvV) (st : Store) (ws : List (BitVec 64)) (hs : List (BitVec 32)) : Prop :=
  (hs.getD 5 0).toNat = fe.wk.get .natSuccName ∧
  (∃ us0, st.node? (hs.getD 70 0).toNat = some (.e (.const (fe.wk.get .natZeroName) us0)) ∧
    st.node? us0 = some (.ls [])) ∧
  ∀ (c : Handle) (v : NodeN), st.node? c = some (.n v) → ∀ op : NatBinOp,
    natBinOpOfH? fe c = some op ↔ (ws.getD (c + 2) 0 >>> 32).toNat % 32 = op.ctorIdx + 9

/-- **The view gives them at every image that stands for a model state.** -/
def RnView : Prop := ∀ (fe : EnvV) (x : KImg V) (σ : RState), KRep V fe x σ → RnFacts fe σ.store x.img.ws x.hs

variable (K : EnvV → Nat → Bool → KnotH)

/-- **What is to be proved**: at every placement of the code, under the view's facts,
for callee needs `nd ≤ 65536`, `reduce_nat` meets `rnC V K 0 f` at every rank `f` whenever the family below
`f + 1` meets its contracts and `lit_ok`, `nat_succ`, `nat_binop`, `st_mk_natlit` meet theirs. -/
def Statement : Prop :=
  ∀ {k : Nat}, XInfixAt code k → RnView V → ∀ (nd : Nat), nd ≤ 65536 →
    (litNatK V nd).Meets 0 (Kraken.Labels.label! "lit_ok") →
    (succK V nd).Meets 0 (Kraken.Labels.label! "nat_succ") →
    (binopK V nd).Meets 0 (Kraken.Labels.label! "nat_binop") →
    (mkNatLitK V nd).Meets 0 (Kraken.Labels.label! "st_mk_natlit") →
    ∀ f, KnotBelow V K (f + 1) → (Whnf.rnC V K 0 f).Meets 0 (Kraken.Labels.label! "reduce_nat")

/-- The text is the pinned one. -/
theorem code_eq_text : code = ConLecheX86.Text.G7c1.fn.reduce_nat := by rfl

end ConLecheX86.Prove.F7.ReduceNat
