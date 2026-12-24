import ConLecheX86.F2.Prove.F9.PinsC.NatOpCertify
import ConLecheX86.F2.Prove.F9.PinsC.NatOpGuardSt
import ConLecheX86.F2.Prove.F9.PinsC.NatOpGuardModel
import ConLecheX86.F2.Prove.F9.PinsC.NatShape
import ConLecheX86.F2.Prove.F9.PinsC.SubstConst0
import ConLecheX86.F2.Prove.F9.PinsC.DmTpGuard
import ConLecheX86.F2.Prove.F9.PinsC.DmCertGuard
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DmCertCheck
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.MkQAll
import ConLecheX86.F2.Compose.Bridge.CrC
import ConLecheX86.F2.Compose.Bridge.ScaHyps
import ConLecheX86.F2.Prove.PinsC16.Compose.Bridge.ScaHypsDw
import ConLecheX86.F2.Compose.Bridge.MkFQStore
import ConLecheX86.Hand.F2.Prove.F9.CcvTierR
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinCompose
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinEntry
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinSubst
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinGuardsW
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinAttemptX
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinRoundsB
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinStmt
import ConLecheX86.F2.Prove.F9.PinsC.ReducePin
import ConLecheX86.Hand.F2.Prove.F9.PinsC.ReducePinAppR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.ReducePinAssemblyR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.ReducePinBoolR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.ReducePinIdR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.ReducePinNatR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.ReducePinValNR
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DmTpCheckDfq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F9.PinsC
open_if_ns ConLecheX86.F2.Prove.F9.PinsC
open_if_ns ConLecheX86.Prove.F9.Arms
open ConLecheX86.Prove.F9.PinsC.C16
open_if_ns ConLecheX86.F2.Prove.F9.Arms ConLecheX86.F2.Prove.F9.PinsC.C16

namespace ConLecheX86.F2.Compose.Values.F9Pins.C16

variable [XHost]

/-! ## The core's laws in each theorem's form -/

/-- The core's three store laws (`ConLecheX86.Prove.F9.PinsC.C16.DivModPin.CoreLaws`, the one with the third law). -/
abbrev Laws (C : CoreI) : Prop := F2.Prove.F9.PinsC.C16.DivModPin.CoreLaws C

theorem laws_dc {C : CoreI} (h : Laws C) : ConLecheX86.Prove.F9.PinsC.C16.DmCertCheck.CoreLaws C := ⟨h.ws, h.sw⟩
theorem laws_rp {C : CoreI} (h : Laws C) : ReducePin.CoreLaws C := ⟨h.ws, h.sw⟩
theorem laws_no {C : CoreI} (h : Laws C) : ConLecheX86.Prove.F9.PinsC.NatOpCertify.CoreLaws C := ⟨h.ws, h.sw⟩

theorem guardSpec_no {C : CoreI} {T : Tables2} (h : Laws C) : ConLecheX86.F2.Prove.F9.PinsC.NatOpCertify.GuardSpec C T :=
  fun x a s N hst hrep hnm hty hN hm => ConLecheX86.F2.Prove.F9.PinsC.natOpGuardM_spec_true C T h.ws x a s N hst hrep hnm hty hN hm

theorem guardSpec_dm {C : CoreI} {T : Tables2} (h : Laws C) : F2.Prove.F9.PinsC.C16.DivModPinModel.GuardSpec C T :=
  fun x a s N hst hrep hnm hty hN hm => ConLecheX86.F2.Prove.F9.PinsC.natOpGuardM_spec_true C T h.ws x a s N hst hrep hnm hty hN hm

/-! ## The helpers of the chain -/

section Helpers

variable (T : Tables2)

theorem crC_val (hCR : F2.Prove.F9.Cr.crTopC.Meets 0 (Kraken.Labels.label! "consts_resolve")) :
    (crC T).Meets 0 (Kraken.Labels.label! "consts_resolve") :=
  F2.Compose.Bridge.CrC.crC_of_crTopC T hCR

end Helpers

/-! ## The pins -/

end ConLecheX86.F2.Compose.Values.F9Pins.C16
