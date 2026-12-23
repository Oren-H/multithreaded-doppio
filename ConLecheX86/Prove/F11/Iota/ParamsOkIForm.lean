import ConLecheX86.Prove.F11.Blk.ReadBlockC
import ConLecheX86.M4b.Route

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Iota.ParamsOkI

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Blk

variable [XHost]

/-- The signature of `ib_params_ok`: `ib_read_block`'s ghost and registers (the same two arguments, read from the
same DECL words), a 0/1 answer, BLOCK and the `S_BLOCK_BASE` word read only, nothing made in the room. -/
def poSig (nd : Nat) : ISig RbA Bool where
  regs := RbA.regs
  res := resB
  xcells x := x.b.cells ∗ ((x.S + 1112#64) ↦₆₄ᵣ x.b.bb)
  xacc x := x.b.acc ∧ RdOK (x.S + 1112#64) 8
  out _ _ _ rt rt' := ⌜rt' = rt⌝
  need := nd

/-- **`ib_params_ok(rdi o, rsi nP) → eax`** in the F11 form: M4b's `indParamsOk nPd block` at the tier; the state unchanged, the room given back. -/
def paramsOkIC (T : TierI) (nd : Nat) : Contract (IArgs T RbA) :=
  ibC T (poSig nd) (fun x _ => @indParamsOk RState T.I x.nPd x.block)

def poSig32 (nd : Nat) : ISig RbA Bool where
  regs σ x t := RbA.regs σ x t ∧ x.o < 2 ^ 32
  res := resB
  xcells x := x.b.cells ∗ ((x.S + 1112#64) ↦₆₄ᵣ x.b.bb)
  xacc x := x.b.acc ∧ RdOK (x.S + 1112#64) 8
  out _ _ _ rt rt' := ⌜rt' = rt⌝
  need := nd

def paramsOkIC32 (T : TierI) (nd : Nat) : Contract (IArgs T RbA) :=
  ibC T (poSig32 nd) (fun x _ => @indParamsOk RState T.I x.nPd x.block)

end ConLecheX86.Prove.F11.Iota.ParamsOkI
