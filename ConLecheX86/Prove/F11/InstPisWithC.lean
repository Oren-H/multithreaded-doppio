import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.M4b.Positivity

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.InstPis

open ConLecheX86.Prove.F11

/-- The ghost arguments of `ib_inst_pis_with`: the list's address and handles, the term. -/
structure IPA where
  p : BitVec 64
  as : List Handle
  e : Handle

variable [XHost]

/-- The signature of `ib_inst_pis_with` at `inst1_m`'s stack need `nd`: `rdi` = the list, `rsi` = its length
(64-bit), `rdx` = the term (zero-extended); the term and every argument a live expression node; the answer
`resOH` (0 = none). -/
def ipSig (nd : Nat) : ISig IPA (Option Handle) where
  regs σ x t := t.regs.rdi.toBitVec = x.p ∧ t.regs.rsi.toBitVec.toNat = x.as.length ∧
    t.regs.rdx.toBitVec.toNat = x.e ∧ LiveE σ.store x.e ∧ ∀ a ∈ x.as, LiveE σ.store a
  res v σ' s := resOH v σ' s
  xcells x := HsRO x.p x.as
  need := nd + 48

variable (T : TierI)

/-- **The contract of `ib_inst_pis_with`**: M4b's `instPisWith as e` at the tier's context. -/
def ipwC (nd : Nat) : Contract (IArgs T IPA) :=
  ibC T (ipSig nd) (fun x _ => @instPisWith RState T.I x.as x.e)

end ConLecheX86.Prove.F11.InstPis
