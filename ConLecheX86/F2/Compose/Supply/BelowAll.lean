import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Compose.ValueFamilyFlushDF
import ConLecheX86.F2.Prove.F11.BelowKeep.NatPins.Tier
import ConLecheX86.F2.Prove.F11.BelowKeep.NatPins.HypsH2
import ConLecheX86.F2.Flush.Below.HkU5
import ConLecheX86.F2.Flush.Below.IndRouteWI
import ConLecheX86.F2.Flush.Below.LeavesT0
import ConLecheX86.F2.Flush.Below.QuotAt2
import ConLecheX86.Hand.F2.Compose.BelowTop.HCBR
import ConLecheX86.Hand.F2.Flush.Below.IndRouteAt2R

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)
open ConLecheX86.Model (Lim2)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Compose.BelowTop.DeclStep (BelowHyps2 T0R T0_IR leaves_T0 hk_U5)
open ConLecheX86.F2.Prove.F11.BelowKeep.NatPinsX

namespace ConLecheX86.F2.Compose.Supply.BelowAll

/-- **The ten model facts at the limits `L2`.** -/
theorem belowHyps2 [XHost] (L2 : Lim2) : BelowHyps2 L2 where
  leaves := leaves_T0 L2
  hk := hk_U5 L2
  hN := fun h => natOpArmH_extTop (mkB := ConLecheX86.Model.knotBodiesF2 L2) (hk_U5 L2) hWN_H2 h
  hD := fun h => divModPinH_extTop (mkB := ConLecheX86.Model.knotBodiesF2 L2) (hk_U5 L2) hWD_H2 h
  hBy := fun h => byteOpArmH_extTop (mkB := ConLecheX86.Model.knotBodiesF2 L2) (hk_U5 L2) hWBy_H2 h
  hOf := fun h => ofListGateH_extTop (mkB := ConLecheX86.Model.knotBodiesF2 L2) (hk_U5 L2) hWOf_H2 h
  hGb := fun h => strGateBeforeH_extTop (mkB := ConLecheX86.Model.knotBodiesF2 L2) (hk_U5 L2) hWGb_H2 h
  hR := fun h => reducePinH_extTop (mkB := ConLecheX86.Model.knotBodiesF2 L2) (hk_U5 L2) hWR_H2 h
  hq := fun st k cv c st' h => ConLecheX86.F2.Prove.F11.BelowKeep.QuotAtX.quotAtH_extTop st k cv c st' h
  hIR := ConLecheX86.F2.Compose.BelowTop.DeclStep.hIR_of_tierR (mkB := ConLecheX86.Model.knotBodiesF2 L2) (T0R L2)
    (T0_IR L2) ConLecheX86.F2.Flush.Below.IndRouteWI.hWI_closed

/-- **The ten model facts at every call's limits** (the argument of `ValueM.dfAt` and `ValueM.dfaAt`). -/
theorem belowHyps2_all [XHost] :
    ∀ a : CallArgs, BelowHyps2 ((ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.lim2 a.b.size) :=
  fun _ => belowHyps2 _

end ConLecheX86.F2.Compose.Supply.BelowAll
