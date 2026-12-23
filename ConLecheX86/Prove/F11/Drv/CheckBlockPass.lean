import ConLecheX86.Prove.F11.Drv.PassRec
import ConLecheX86.Prove.F11.Drv.PassRecR
import ConLecheX86.Prove.F11.Drv.PassMonoPL
import ConLecheX86.Prove.F11.G4.P4BlockSpecX
import ConLecheX86.Prove.F11.Drv.CheckBlockPassCode
import ConLecheX86.Prove.F11.Drv.CheckBlockPassShape
import ConLecheX86.Prove.F11.Drv.CheckBlockPassModel
import ConLecheX86.Prove.F11.Drv.ROCoh
import ConLecheX86.M4b.Proof.Rerun
import ConLecheX86.Prove.F11.NestState.Contracts
import ConLecheX86.Prove.F11.NestState.Freeze
import ConLecheX86.Prove.F11.NestN.NctxForms
import ConLecheX86.Prove.F11.G4.P4BlockSpec
import ConLecheX86.Prove.F11.G4.P3SpecSF
import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86.Prove.F11.G2.Ctors
import ConLecheX86.Prove.F11.TierCall
import X86WP.Loop.Tactic

open Kraken.X64

set_option autoImplicit false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv.Pass

open ConLecheX86.Prove.F11.Drv
open ConLecheX86.Prove.F11.Drv.CheckBlockPassCode
open ConLecheX86.Prove.F11.Drv.PassShape (HdrCopy)

variable [XHost]

/-! ## Small facts -/

/-! ## The cut, the regions' states -/

variable (T : TierI)

def NctxP (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64)) : Prop :=
  cw.length = 11 ∧ (lo32 cw 0).toNat = ctx.names.length ∧ (hi32 cw 0).toNat = ctx.nP ∧
    ctx.params.length = ctx.nP ∧ ctx.nIdxs.length = ctx.names.length ∧
    ctx.formers.length = ctx.names.length ∧ holes.length = ctx.names.length ∧
    (cw.getD 3 0#64).toNat = ctx.lps.length ∧ (lo32 cw 7).toNat = ctx.sort ∧ (hi32 cw 7).toNat = ctx.lvls ∧
    cw.getD 8 0#64 = (if ctx.bound then 1#64 else 0#64) ∧ cw.getD 10 0#64 = 0#64 ∧ RdOK C 88

/-- **The NCTX's cells at its words `cw`** (`Nest.NctxFix`'s spatial part). -/
def NctxBody (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64)) : SepProp :=
  (C ↦₆₄ᵣ* cw) ∗ HsRO (cw.getD 1 0#64) ctx.names ∗ LpsRO (cw.getD 2 0#64) ctx.lps ∗
    HsRO (cw.getD 4 0#64) ctx.params ∗ Nest.NsRO (cw.getD 5 0#64) ctx.nIdxs ∗
    HsRO (cw.getD 6 0#64) (ctx.formers.map (·.type)) ∗ HsRO (cw.getD 9 0#64) holes

/-! ## Region 1: the prologue and `ib_check_inds` -/

variable {L : Leaf.EnvLink T.V}

/-! ## Region 2: `ib_check_ctors` -/

/-! ## Region 3: `ib_block_nest_ctx` -/

/-! ## The contract from the regions -/

end ConLecheX86.Prove.F11.Drv.Pass
