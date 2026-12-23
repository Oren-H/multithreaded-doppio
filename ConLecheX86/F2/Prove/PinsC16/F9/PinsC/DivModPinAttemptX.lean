import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinAttemptW
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.F9.PinsC.DmGuardsIface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.PinsV
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.PinsC16.Spec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.Hand.F2.Prove.PinsC16.F9.PinsC.PinsVR

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Model.NatPins
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin
namespace ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinG

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.C16

variable [XHost] {A : ArmsIR}

section Regions

variable {T : Tables2} {W : BitVec 64} {k : Nat} (hk : XInfixAt code k)
  (x : AArgsR A RecK) (cv : CValH) (v : Handle) (hh : ReducibilityHint)
  (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (divModCR A).args x t) (hacc : (divModCR A).acc x t)
  (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)

include hk hargs hacc hal in
/-- **The attempt** over `dm_tp_check`'s own contract `dmTpCheckC A W` (stack need `ConLecheX86.Prove.F9.PinsC.C16.dmNeed`). -/
theorem r_attempt_x (hP : PinsCIR A T) (hV : PinsVIR A T W) (hFL : FvLift A) (hGE : GrowsExt A)
    (hDTC : (dmTpCheckCR A W).Meets 0 (Kraken.Labels.label! "dm_tp_check"))
    (hD : (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq"))
    (N : Name) (f : Nat) (σ : DS A.C) (g : A.G) (stS : List (List Handle × Handle)) (kr : Nat)
    (q : Pins.PinSetH) (sps : List Handle) (stw spw : List (BitVec 32)) :
    (cuts A T W x cv v hh R ra t).Region ((divModCR A).Outcome 0 x R ra t)
      (.attempt N f σ g stS kr q sps stw spw) :=
  r_attempt hk x cv v hh R ra t hargs hacc hal hP hV hFL hGE ConLecheX86.Prove.F9.PinsC.C16.dmNeed (by decide)
    hDTC hD N f σ g stS kr q sps stw spw

end Regions

end

end ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinG
