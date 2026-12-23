import ConLecheX86.F2.Copies.BelowKeepH2

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.Knot ConLecheX86.Prove.F11.BelowKeep.DKA
open ConLecheX86.Prove.F11.BelowKeep.NatPinsX (CoreExt CExt)

namespace ConLecheX86.F2.Prove.F11.BelowKeep.NatPinsX

theorem hWN_H2 : ∀ [XHost] {C : CoreI}, CoreExt C → ∀ (V : EnvV) (ci : CInfoH) (c : Handle),
      CExt C (NatPins.natOpArmHF2 C V ci c) :=
  fun hC => ConLecheX86.Prove.F11.BelowKeep.NatPinsX.cext_natOpArmHF2 hC

theorem hWD_H2 : ∀ [XHost] {C : CoreI}, CoreExt C → ∀ (pins : List NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle)
      (V : EnvV) (ci : CInfoH) (c : Handle), CExt C (NatPins.checkDivModPinHF2 C pins pst inl V ci c) :=
  fun hC => ConLecheX86.Prove.F11.BelowKeep.NatPinsX.cext_checkDivModPinHF2 hC

theorem hWR_H2 : ∀ [XHost] {C : CoreI}, CoreExt C → ∀ (V : EnvV) (ci : CInfoH) (c value : Handle),
      CExt C (NatPins.checkReducePinHF2 C V ci c value) :=
  fun hC => ConLecheX86.Prove.F11.BelowKeep.NatPinsX.cext_checkReducePinHF2 hC

theorem hWBy_H2 : ∀ [XHost] {C : CoreI}, CoreExt C → ∀ (V : EnvV) (ci : CInfoH) (c : Handle),
      CExt C (ByteOps.byteOpArmHF2 C V ci c) :=
  fun hC => ConLecheX86.Prove.F11.BelowKeep.NatPinsX.cext_byteOpArmHF2 hC

theorem hWOf_H2 : ∀ [XHost] {C : CoreI}, CoreExt C → ∀ (pins : List NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle)
      (V : EnvV) (ci : CInfoH) (c : Handle), CExt C (StrGate.ofListGateHF2 C pins pst inl V ci c) :=
  fun hC => ConLecheX86.Prove.F11.BelowKeep.NatPinsX.cext_ofListGateHF2 hC

theorem hWGb_H2 : ∀ [XHost] {C : CoreI}, CoreExt C → ∀ (pins : List NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle)
      (V : EnvV) (r : DeclH), CExt C (StrGate.strGateBeforeHF2 C pins pst inl V r) :=
  fun hC => ConLecheX86.Prove.F11.BelowKeep.NatPinsX.cext_strGateBeforeHF2 hC

end ConLecheX86.F2.Prove.F11.BelowKeep.NatPinsX
