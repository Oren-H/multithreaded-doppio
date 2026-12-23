import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.StreamRecs
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Compose.Bridge.B17
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.Prove.F11.G0.Strip

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G2.SumCtor

open ConLecheX86.F2.Prove.F11 (TierI ibEC)

variable [XHost] (T : TierI)

def ccvEC (nc : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.CcvA) :=
  ibEC T (ConLecheX86.Prove.F11.ccvSig nc) (fun x fe => T.I.checkConstantVal fe x.cv x.aO x.aR x.aS)
    (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)

def stripPisBodyEC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.NE) :=
  ibEC T { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.n ∧ t.regs.rsi.toBitVec.toNat = x.e ∧
             ConLecheX86.Prove.F7.LiveE σ.store x.e,
           res := ConLecheX86.Prove.F7.resOH, need := nd }
    (fun x _ => do
      let r ← @stripPis RState T.I x.n x.e
      pure (r.map (·.2)))
    (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)

end ConLecheX86.F2.Prove.F11.G2.SumCtor
