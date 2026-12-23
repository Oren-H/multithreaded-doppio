import ConLecheX86.F2.Prove.F11.Blk.ReadBlockC2
import ConLecheX86.M4b.Route
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (resB)
open ConLecheX86.Prove.F11 (ISig)

namespace ConLecheX86.F2.Prove.F11.Iota.ParamsOkI

open ConLecheX86.F2.Prove.F11 (TierI IArgs ibC)
open ConLecheX86.F2.Prove.F11.Blk (RbA RbA.regs)

variable [XHost]

/-- The signature with the offset below 2^32 (the text zero-extends `edi`). -/
def poSig32 (nd : Nat) : ISig RbA Bool where
  regs σ x t := RbA.regs σ x t ∧ x.o < 2 ^ 32
  res := resB
  xcells x := x.b.cells ∗ ((x.S + 1112#64) ↦₆₄ᵣ x.b.bb)
  xacc x := x.b.acc ∧ RdOK (x.S + 1112#64) 8
  out _ _ _ rt rt' := ⌜rt' = rt⌝
  need := nd

def paramsOkIC32 (T : TierI) (nd : Nat) : Contract (IArgs T RbA) :=
  ibC T (poSig32 nd) (fun x _ => @indParamsOk RState T.I x.nPd x.block)

end ConLecheX86.F2.Prove.F11.Iota.ParamsOkI
