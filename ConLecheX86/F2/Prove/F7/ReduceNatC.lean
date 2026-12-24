import ConLecheX86.F2.Prove.F7.ByteLitC
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.OffCycle
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.ReduceNatC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLeche.Cached
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7.ReduceNat
noncomputable section
open_if_ns ConLecheX86.Prove.F7.ReduceNat
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.ReduceNat

open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

/-- `reduce_nat:` (10 instructions): the guard, the application test, and the test of the head's head (an
application whose head's head is not a constant answers `none` before the frame). -/
def b0 : Program := ⸨prog|
reduce_nat:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  cmpb $5, (%r15,%rdi,4)
  jne reduce_nat__none0
  movl 4(%r15,%rdi,4), %eax
  cmpb $5, (%r15,%rax,4)
  jne reduce_nat__full
  movl 4(%r15,%rax,4), %ecx
  cmpb $4, (%r15,%rcx,4)
  jne reduce_nat__none0⸩

/-- `reduce_nat__full:` (36 instructions). -/
def b0f : Program := ⸨prog|
reduce_nat__full:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rsi, %r12
  movl 4(%r15,%rdi,4), %eax
  movl 8(%r15,%rdi,4), %ebp
  movzbl (%r15,%rax,4), %ecx
  cmpl $4, %ecx
  je reduce_nat__one
  cmpl $5, %ecx
  jne reduce_nat__none
  movl 4(%r15,%rax,4), %ecx
  movl 8(%r15,%rax,4), %ebx
  cmpb $4, (%r15,%rcx,4)
  jne reduce_nat__none
reduce_nat__two:
  movl 12(%r15,%rcx,4), %edx
  cmpq $0, 8(%r15,%rdx,4)
  jne reduce_nat__none
  movl 8(%r15,%rcx,4), %edx
  movzbl 20(%r15,%rdx,4), %eax
  andl $31, %eax
  subl $8, %eax
  jbe reduce_nat__none
  cmpl $14, %eax
  ja reduce_nat__byte
  subl $1, %eax
  movl %ebx, %edi
  movl %eax, %ebx
  movq %r12, %rsi
  callq whnf
  cmpb $9, (%r15,%rax,4)
  je reduce_nat__a_lit
  cmpl 8472(%r14), %eax
  jne reduce_nat__none
  xorl %edi, %edi
  callq st_mk_natlit⸩

/-- `reduce_nat__a_lit:` (11 instructions). -/
def b1 : Program := ⸨prog|
reduce_nat__a_lit:
  shlq $32, %rax
  orq %rax, %rbx
  movl %ebp, %edi
  movq %r12, %rsi
  callq whnf
  cmpb $9, (%r15,%rax,4)
  je reduce_nat__b_lit
  cmpl 8472(%r14), %eax
  jne reduce_nat__none
  xorl %edi, %edi
  callq st_mk_natlit⸩

/-- `reduce_nat__one:` (19 instructions). -/
def b3 : Program := ⸨prog|
reduce_nat__one:
  movl 12(%r15,%rax,4), %edx
  cmpq $0, 8(%r15,%rdx,4)
  jne reduce_nat__none
  movl 8(%r15,%rax,4), %edx
  cmpl 8212(%r14), %edx
  jne reduce_nat__byte
  movl $1, %edi
  callq lit_ok
  testl %eax, %eax
  je reduce_nat__none
  movl %ebp, %edi
  movq %r12, %rsi
  callq whnf
  cmpb $9, (%r15,%rax,4)
  je reduce_nat__s_lit
  cmpl 8472(%r14), %eax
  jne reduce_nat__none
  xorl %edi, %edi
  callq st_mk_natlit⸩

/-- `reduce_nat__s_lit:` (3 instructions). -/
def b4 : Program := ⸨prog|
reduce_nat__s_lit:
  movl %eax, %edi
  callq nat_succ
  jmp reduce_nat__ret⸩

/-- `reduce_nat__none:` (1 instructions). -/
def b5 : Program := ⸨prog|
reduce_nat__none:
  xorl %eax, %eax⸩

/-- `reduce_nat__ret:` (4 instructions). -/
def b6 : Program := ⸨prog|
reduce_nat__ret:
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `reduce_nat__none0:` (2 instructions). -/
def b7 : Program := ⸨prog|
reduce_nat__none0:
  xorl %eax, %eax
  retq⸩

/-- `reduce_nat__byte:` (5 instructions): the frame is given back and `reduce_byte` entered in this call's place. -/
def b8 : Program := ⸨prog|
reduce_nat__byte:
  movq %r12, %rsi
  popq %r12
  popq %rbp
  popq %rbx
  jmp reduce_byte⸩

/-- `reduce_nat2:` (10 instructions): the second entry, at a constant and two arguments. -/
def b9 : Program := ⸨prog|
reduce_nat2:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rcx, %r12
  movl %esi, %ebx
  movl %edx, %ebp
  movl %edi, %ecx
  jmp reduce_nat__two⸩

/-- The text's blocks, in order. -/
def code : Program := b0 ++ b0f ++ b1 ++ ConLecheX86.Prove.F7.ReduceNat.b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9

/-! ## The callees off the cycle, in the knot form at `fuelTop` -/

/-- `nat_succ`'s model: the `succ` arm's tail of `reduceNatHMkF2`, verbatim: the version's text makes the successor literal through the chunk maker
(`nat_make.s:42`), so the literal is made by the pad-first `mkNatLitHMkF2`. -/
def succM (x : ConLecheX86.Prove.F7.ReduceNat.HN) (_ : EnvV) (_ : Bool) : RM H := do
  let maxNatSize ← maxNatSizeH
  if natSizeBytes (x.n + 1) > maxNatSize then failE natNumeralTooBig
  mkNatLitHMkF2 (x.n + 1)

/-- `nat_binop`'s model: the binary arm's tail of `reduceNatHMkF2`, verbatim:
the literal result is made by the pad-first `mkNatLitHMkF2`, except `x % 0`, which the version's text does not make
(`natModZero`: the plain `mkNatLitHF2`, a hit on the handle it was given). -/
def binM (x : ConLecheX86.Prove.F7.ReduceNat.BinA) (fe : EnvV) (_ : Bool) : RM H := do
  let maxNatSize ← maxNatSizeH
  match natOpRefusal maxNatSize x.op x.n1 x.n2 with
  | some err => failE err
  | none =>
    match natBinOpValue x.op x.n1 x.n2 with
    | .inl v =>
      if natResultRefused maxNatSize x.op (.lit (.natVal v)) then
        failE natNumeralTooBig
      if natModZero x.op x.n2 then mkNatLitHF2 v else mkNatLitHMkF2 v
    | .inr t => mkConstWkF2 fe (if t then .boolTrueName else .boolFalseName) (← lsNilF2)

variable (V : KView) [XHost]

/-- **`lit_ok(edi 1)`** in the knot form: `eax` = M3c's `natLitV fe` (con-leche `natLitStoredBy`, a read). -/
def litNatK (nd : Nat) : Contract (KArgs V Unit) :=
  rmC V { regs := ConLecheX86.Prove.F7.ReduceNat.litNat.regs, res := resB, need := nd } (fun _ fe _ => natLitV fe) fuelTop

/-- **`nat_succ(rdi h)`** in the knot form: `rax` = the literal `n + 1` (or the model's refusal: a give-up). -/
def succK (nd : Nat) : Contract (KArgs V ConLecheX86.Prove.F7.ReduceNat.HN) :=
  rmC V { regs := ConLecheX86.Prove.F7.ReduceNat.HN.regs, res := resH, need := nd } succM fuelTop

/-- **`nat_binop(rdi op, rsi h1, rdx h2)`** in the knot form: `rax` = the result node (or a give-up). -/
def binopK (nd : Nat) : Contract (KArgs V ConLecheX86.Prove.F7.ReduceNat.BinA) :=
  rmC V { regs := ConLecheX86.Prove.F7.ReduceNat.BinA.regs, res := resH, need := nd } binM fuelTop

/-! ## What the text reads besides the nodes: one hypothesis on the view -/

def RnFacts (fe : EnvV) (st : Store) (us : List (BitVec 32)) (hs : List (BitVec 32)) : Prop :=
  (hs.getD 5 0).toNat = fe.wk.get .natSuccName ∧
  (∃ us0, st.node? (hs.getD 70 0).toNat = some (.e (.const (fe.wk.get .natZeroName) us0)) ∧
    st.node? us0 = some (.ls [])) ∧
  (∀ (c : Handle) (v : NodeN), st.node? c = some (.n v) → ∀ op : NatBinOp,
    natBinOpOfH? fe c = some op ↔ (u64At us (c + 4) >>> 32).toNat % 32 = op.ctorIdx + 9) ∧
  (∀ (c : Handle) (v : NodeN), st.node? c = some (.n v) →
    ((u64At us (c + 4) >>> 32).toNat % 32 = 23 ↔ c = fe.wk.get .byteArraySizeName) ∧
    ((u64At us (c + 4) >>> 32).toNat % 32 = 24 ↔ c = fe.wk.get .byteArrayGetAsNatName)) ∧
  (hs.getD 101 0).toNat = fe.wk.get .byteArraySizeName ∧ 101 < hs.length
/-- **The view gives them at every image that stands for a model state.** -/
def RnView : Prop := ∀ (fe : EnvV) (x : KImg V) (σ : RState), KRep V fe x σ → RnFacts fe σ.store x.img.us x.hs

variable (K : EnvV → Nat → Bool → KnotH)

def Statement : Prop :=
  ∀ {k : Nat}, XInfixAt code k → RnView V → ∀ (nd : Nat), nd ≤ 65536 →
    (litNatK V nd).Meets 0 (Kraken.Labels.label! "lit_ok") →
    (succK V nd).Meets 0 (Kraken.Labels.label! "nat_succ") →
    (binopK V nd).Meets 0 (Kraken.Labels.label! "nat_binop") →
    (mkNatLitK V nd).Meets 0 (Kraken.Labels.label! "st_mk_natlit") →
    ∀ f, KnotBelow V K (f + 1) → (reduceByteC V K f).Meets 0 (Kraken.Labels.label! "reduce_byte") →
    (ConLecheX86.F2.Prove.F7.Whnf.rnC V K 0 f).Meets 0 (Kraken.Labels.label! "reduce_nat")

end
end ConLecheX86.F2.Prove.F7.ReduceNat
