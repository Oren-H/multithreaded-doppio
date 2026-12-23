import ConLecheX86.Compose.Views
import ConLecheX86.Prove.F9.ArmsIface
import ConLecheX86.Compose.TierF11
import ConLecheX86.Prove.F11.Iota.FlagsAtForms
import ConLecheX86.Prove.F11.G0.Contracts2
import ConLecheX86.Prove.F11.Drv.PushersSpec
import ConLecheX86.Prove.F11.Blk.ReadBlockC
import ConLecheX86.Prove.F11.Iota.ParamsOkIForm
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import AsmRead
import ConLecheX86.Prove.F11.NestN.NctxForms
import ConLecheX86.Prove.F11.MentionsC
import ConLecheX86.Prove.F11.NestOccForms
import ConLecheX86Text.F11Nest2
import ConLecheX86.Prove.F11.RfvC
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.Prove.Walk.Wrap
import X86WP.Loop.Tactic
import X86WP.Mech.Conseq
import ConLecheX86.Prove.F11.RfvGoCuts
import ConLecheX86.Prove.Walk.LiftModel
import ConLecheX86.Prove.F11.RfvGoArm
import ConLecheX86.Prove.F11.RfvGoArm2
import ConLecheX86.Prove.F11.HoleM
import ConLecheX86.Prove.F11.RappC
import ConLecheX86.Prove.F11.RappsCode
import ConLecheX86.Prove.F11.RappGoREntry
import ConLecheX86.Prove.F11.PhCsM
import ConLecheX86.Prove.F11.DepthC
import ConLecheX86Text.F11Nroot1
import ConLecheX86Text.F11Nest1
import ConLecheX86Text.F11G0_1
import ConLecheX86Text.F11G2_1
import ConLecheX86.Prove.F11.NestState.Contracts
import ConLecheX86.Prove.F11.G4.P4BlockSpec
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR10
import ConLecheX86.Prove.F11.Nest.Keeps158
import ConLecheX86.F2.Compose.Bridge.RfvG4
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.Nest.EFormKeep
import ConLecheX86.F2.Compose.Bridge.KWofRm
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option autoImplicit false

namespace ConLecheX86.F2.Compose.F11Edges.PartRfv

open Kraken.X64.Parser X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F11 (TierI)

variable [XHost]

/-- **`ib_replace_fvars` at the caller's `ibEC` form**: the knot form re-wrapped
through `ibKW`, which keeps the environment image, instead of weakening to `ibC`. -/
theorem g4ReplaceFVarsEC_of_replaceFVarsRK (T : TierI) {nd : Nat} {entry : Int64}
    (h : (ConLecheX86.F2.Compose.Bridge.RfvG4.replaceFVarsRK T nd).Meets 0 entry) :
    (ConLecheX86.F2.Prove.F11.G4.P3.replaceFVarsEC T nd).Meets 0 entry :=
  ConLecheX86.F2.Prove.F11.ibEC_of_ibKW T
    (ConLecheX86.F2.Compose.Bridge.B70.ibKW_of_rmC_def T ConLecheX86.Prove.F11.G4.RfA.regs resH
      (fun x => ConLecheX86.Prove.F11.G4.FvmRO x.mA x.mws x.f) (fun _ => True) nd
      (fun x _ => @replaceFVarsF2 RState T.I x.f x.e) (fun _ => True) h)

end ConLecheX86.F2.Compose.F11Edges.PartRfv
