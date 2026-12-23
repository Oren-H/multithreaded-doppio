import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.Prove.F11.Iota.PartsOfForms
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.PartsOf

open ConLecheX86.F2.Prove.F7 (KArgs rmC)
open ConLecheX86.F2.Prove.F11 (TierI)
open ConLecheX86.Prove.F11.Iota.PartsOf (LLA DVA)

variable [XHost] (T : TierI)

def liftLooseCK (nd : Nat) : Contract (KArgs T.V LLA) :=
  rmC T.V { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.e ∧ t.regs.rsi.toBitVec.toNat = x.n ∧
              t.regs.rdx.toBitVec.toNat = x.c ∧ ConLecheX86.Prove.F7.LiveE σ.store x.e,
            res := ConLecheX86.Prove.F7.resH, need := nd }
    (fun x _ _ => @liftLooseBVarsFastF2 RState T.I coreWalkFuel x.n x.c x.e) fuelTop

def dropVarsK (nd : Nat) : Contract (KArgs T.V DVA) :=
  rmC T.V { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.n ∧ t.regs.rsi.toBitVec.toNat = x.e ∧
              ConLecheX86.Prove.F7.LiveE σ.store x.e,
            res := ConLecheX86.Prove.F7.resH, need := nd }
    (fun x _ _ => @exprDropVarsF2 RState T.I x.n x.e) fuelTop

end ConLecheX86.F2.Prove.F11.Iota.PartsOf
