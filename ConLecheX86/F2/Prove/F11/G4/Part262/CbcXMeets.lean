import ConLecheX86.F2.Prove.F11.G4.Part262.CbcXRegions
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P4BlockSpec
import ConLecheX86.F2.Prove.F11.G4.P4BlockSpecX
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.EFormX
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamClosed
import ConLecheX86.F2.Prove.F11.StreamClosedCode
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F11.Tbl.SpbCuts
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.Part262.CbcX
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4

open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G4.P4
open_if_ns ConLecheX86.F2.Prove.F11.G4.P4
open ConLecheX86.F2.Prove.F11.G4.Part144.Cbc (Cut cuts code)

variable (T : TierI) [XHost] (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

theorem cbc_meetsX_code {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (halloc : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hread : (ConLecheX86.F2.Prove.F11.Dread.readC T nd).Meets 0 (Kraken.Labels.label! "ib_class_read"))
    (hrep : (ConLecheX86.F2.Prove.F11.G4.replaceFVarsIC T nd).Meets 0 (Kraken.Labels.label! "ib_replace_fvars"))
    (hlb : (hasLooseBVarInK T nd).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hfr : (ConLecheX86.F2.Prove.F11.G4.fvarRangeIC T nd).Meets 0 (Kraken.Labels.label! "ib_fvar_range"))
    (hmj : (mjEC T L nd).Meets 0 (Kraken.Labels.label! "ib_class_majors")) :
    (cbcXC T L (nd + 96)).Meets 0 (Kraken.Labels.label! "ib_check_block_classes") :=
  cbc_meetsX_of_regions T L nd
    (fun a R ra t => r_entryX T L hk nd halloc hread a R ra t)
    (fun a R ra t g => r_slotX T L hk nd halloc hmj a R ra t g)
    (fun a R ra t g => r_canonX T L hk nd hrep a R ra t g)
    (fun a R ra t g => r_closedX T L hk nd hlb hfr a R ra t g)
    (fun a R ra t g => r_memberX T L hk nd a R ra t g)
    (fun a R ra t g => r_countX T L hk nd a R ra t g)

end ConLecheX86.F2.Prove.F11.G4.Part262.CbcX
