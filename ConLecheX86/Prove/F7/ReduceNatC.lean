import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.Prove.F7.OffCycle
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLeche.Cached
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F7.ReduceNat

open ConLecheX86.Prove.F7

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

/-- The operation. -/
def b2 : Program := ⸨prog|
reduce_nat__b_lit:
    movl %eax, %edx
    movq %rbx, %rsi
    shrq $32, %rsi
    movl %ebx, %edi
    callq nat_binop
    jmp reduce_nat__ret⸩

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

variable (V : KView) [XHost]

/-! ## What the text reads besides the nodes: one hypothesis on the view -/

variable (K : EnvV → Nat → Bool → KnotH)

end ConLecheX86.Prove.F7.ReduceNat
