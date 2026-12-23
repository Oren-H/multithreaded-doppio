import ConLecheX86.F2.Prove.F11.G4.P0bAssembly
import ConLecheX86.F2.Prove.F11.G4.P0bCLLams150
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bCuts
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F7.MajorIsProof
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.P0bCLFacts
import ConLecheX86.Prove.F11.G4.P0bREccLib
import ConLecheX86.Prove.F11.G4.P0bRCallsMain
import ConLecheX86.Prove.F11.G4.P0bCLLams150

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P0bCLLams150
open_if_ns ConLecheX86.Prove.F11.G4.P0bCLLams150
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4

open_if_ns ConLecheX86.Prove.F11.G4.P0b
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P0b
open ConLecheX86.F2.Prove.F11.G4.P0bCode (code code_eq_text)

set_option linter.unusedSectionVars false

variable [XHost] (T : TierI)

/-- **`ib_close_lams` meets `closeLamsC T nd`**: every region of its cut table is proved. -/
theorem cl_meets {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (har : (absRangeK T nd).Meets 0 (Kraken.Labels.label! "abs_range"))
    (hlam : (mkLamK T.V nd).Meets 0 (Kraken.Labels.label! "st_mk_lam")) :
    (closeLamsC T nd).Meets 0 (Kraken.Labels.label! "ib_close_lams") :=
  ConLecheX86.F2.Prove.F11.G4.P0bCuts.cl_meets_of T hk nd hal har (fun a R ra t g acc => cl_lams_pf T hk nd hlam a R ra t g acc)

end ConLecheX86.F2.Prove.F11.G4.P0bCLLams150
