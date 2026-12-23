import ConLecheX86.Prove.F11.InstPisWith
import X86WP.Heap.Store

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Crest

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.InstPis

variable [XHost]

/-- The signature of `ib_inst_pis_with` with the list OWNED (`ipSig` with the owned cells and their facts). -/
def ipSigO (nd : Nat) : ISig IPA (Option Handle) where
  regs σ x t := t.regs.rdi.toBitVec = x.p ∧ t.regs.rsi.toBitVec.toNat = x.as.length ∧
    t.regs.rdx.toBitVec.toNat = x.e ∧ LiveE σ.store x.e ∧ (∀ a ∈ x.as, LiveE σ.store a) ∧
    (∀ a ∈ x.as, a < 2 ^ 32) ∧ RdOK x.p (4 * x.as.length)
  res v σ' s := resOH v σ' s
  xcells x := X86WP.Heap.pointsToWords32 x.p (x.as.map (BitVec.ofNat 32))
  need := nd + 48

variable (T : TierI)

namespace IpwO

/-! ## The cuts (C's, with the list owned) -/

end IpwO

end ConLecheX86.Prove.F11.Crest
