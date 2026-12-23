import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Values.HpaApply
import ConLeche.Verify.Scan.Proof.Objects
import ConLecheX86.F2.Compose.FrPost.HEPay
import ConLecheX86.F2.Compose.Supply.PayHcellsF2
import ConLecheX86.F2.Compose.SketchA
import ConLecheX86.F2.Compose.TblF2
import ConLecheX86.F2.FlushCone.Cap16.HtFrontAtGArms
import ConLecheX86.F2.Compose.Supply.TwinApplySmall
import ConLecheX86.F2.Compose.Supply.HtFullAt
import ConLecheX86.F2.Compose.Supply.AcceptIdAt
import ConLecheX86.F2.Compose.Supply.FoldTieAt
import ConLecheX86.F2.Compose.Supply.PayHstepB
import ConLecheX86.F2.Compose.Supply.DeclStepClosed
import ConLecheX86.F2.Compose.Closed.HkindIMc
import ConLecheX86.F2.Compose.Supply.FValueG
import ConLecheX86.F2.FlushCone.Cap16.FlushAllDF
import ConLecheX86.F2.Compose.ValueFamilyFlushDF
import ConLecheX86.F2.Compose.Supply.BelowAll
import ConLecheX86.F2.Compose.ClosedF2
import ConLecheX86.Isa.LinkV2
import ConLecheX86.F2.Compose.Supply.PinListX
import ConLecheX86.F2.Compose.Supply.PayRo
import ConLecheX86.F2.Compose.Supply.PayCallees
import ConLecheX86.F2.Compose.Supply.PayStream
import ConLecheX86.F2.Compose.Supply.FrontMakers
import ConLecheX86.F2.Compose.Bridge.FrPreJ5Closed
import ConLecheX86.F2.Compose.Supply.RestIMcDefeq
import ConLecheX86.F2.Compose.Supply.PayHppK
import ConLecheX86.F2.Compose.Supply.InferBridgeAt
import ConLecheX86.F2.Compose.Supply.MkLZeroAt
import ConLecheX86.F2.Compose.Supply.LvlEquivBridge
import ConLecheX86.F2.Compose.Supply.SuppliedC16
import ConLecheX86.F2.Compose.Supply.ReducePinAt
import ConLecheX86.F2.Compose.Supply.NatOpAt
import ConLecheX86.F2.Compose.Supply.DivModAtE
import ConLecheX86.F2.Prove.F0.EntryLayoutJoin
import ConLecheX86.F2.Compose.Supply.GClosedKC
import ConLecheX86.F2.Flush.Below.LeavesT0
import ConLecheX86.F2.Flush.Below.HkU5
import ConLecheX86.F2.Prove.F11.BelowKeep.NatPins.HypsH2
import ConLecheX86.F2.Flush.Below.IndRouteWI
import ConLecheX86.F2.Compose.Values.KeepsDeclClosedA
import ConLecheX86.Hand.Own.Top
import ConLecheX86.Hand.F2.Compose.BelowTop.HCBR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.F2.Prove.F9.FlushIfaceR

open Kraken.X64

set_option autoImplicit false
open X86WP X86WP.Heap SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs Code)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Model (DeclH Lim2)
open ConLecheX86.Prove.F9.Pin (PinsOK)
open ConLecheX86.Prove.F9.Decl (basisC)
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer DG St St.rs fvW RecLiveW IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.F2.Prove.F9.ClCheckCap (topRoom)
open ConLecheX86.F2.Prove.F9.ClCheckJoin (FrSideTJE)
open ConLecheX86.F2.Compose.ValueM (mapAtOf)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.Supply.TwinApply (LAt)
open ConLecheX86.F2.Prove.F9.FlushInst (theFlushCM DeclFacts2)
open ConLecheX86.F2.Prove.Cap16.PartStep (promoteCM)
open ConLecheX86.F2.Prove.Cap16.BvarCM (bvarViewCM)
open ConLecheX86.F2.Prove.Cap16.DataCM (dataCM)
open ConLecheX86.F2.Prove.Cap16.LawsT (scanT)
open ConLecheX86.F2.Prove.Cap16.FlushAll (Ma L2a F11a Fronta Lwa La PadsAt RVa TRelCM DeclCM LowCM AfterCM)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.Knot ConLecheX86.Prove.F11.BelowKeep.DKA
open ConLecheX86.Prove.F11.BelowKeep.NatPinsX (CoreExt CExt)
open ConLecheX86.F2.Compose.BelowTop.DeclStep (T0R)
open ConLecheX86.F2.Compose.ValueM (MapAt)
open ConLecheX86.F2.Compose.Supply.ArmsAtMap (armsAt)
open ConLecheX86.F2.Compose.Closed.HkindIMc (RO)

namespace ConLecheX86.F2.Compose.ATop

/-- **`DF` at a host** (`ValueM.dfAt` of `belowHyps2_all`). -/
theorem dfOfH [XHost] : ∀ a : CallArgs, DeclFacts2 (L2a a) :=
  ConLecheX86.F2.Compose.ValueM.dfAt ConLecheX86.F2.Compose.Supply.BelowAll.belowHyps2_all

theorem aH :
    System.Platform.numBits = 64 → ∀ [XHost] (a : CallArgs),
      ConLecheX86.F2.Compose.BelowTop.DeclStep.BelowHyps2 ((mapAtOf a).M.lim2 a.b.size) := by
  intro _ _ a
  exact ConLecheX86.F2.Compose.Supply.BelowAll.belowHyps2_all a

/-- **`DF` of both tops**: `dfOfH` at `H`'s producers (B's binder `DF`). -/
theorem aDF :
    System.Platform.numBits = 64 → ∀ [XHost] (a : CallArgs), DeclFacts2 ((mapAtOf a).M.lim2 a.b.size) := by
  intro _ _
  exact dfOfH

/-- **`hstep` of both tops**: `decl_step` at every call, closed (`DeclStepClosed.hstep_closed`; B's binder `hstep`). -/
theorem aHstep :
    ∀ (_ : System.Platform.numBits = 64) (a : CallArgs) [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata],
      (ConLecheX86.Prove.F9.ArmX.stepXC (ConLecheX86.F2.Compose.ValueM.IM a)).Meets 0
        (Kraken.Labels.label! "decl_step") := by
  intro h64 a _ _
  exact ConLecheX86.F2.Compose.Supply.DeclStepClosed.hstep_closed h64 a

theorem aHflush
    (hpads : ∀ [XHost] a, PadsAt dfOfH a) :
    ∀ (h64 : System.Platform.numBits = 64) (a : CallArgs) [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata],
      (ConLecheX86.F2.Prove.F9.FlushR.flushCR (ConLecheX86.F2.Compose.ValueM.IMc a)
        (ConLecheX86.F2.Compose.ValueM.LMc (fun a => aDF h64 a) a)).Meets 0 (Kraken.Labels.label! "cap_flush") := by
  intro _ a _ _
  exact ConLecheX86.F2.Prove.Cap16.FlushAll.flushC_meets_capFlush_DF dfOfH hpads a

end ConLecheX86.F2.Compose.ATop
