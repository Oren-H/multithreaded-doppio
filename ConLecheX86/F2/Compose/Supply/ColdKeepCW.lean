import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.Compose.Supply.PartColdKeep
import ConLecheX86.Prove.F11.KnotKeepBodies
import ConLecheX86.F2.Prove.F9.IfaceWhole

open Kraken.X64

set_option autoImplicit false

open ConLeche
open ConLecheX86.Model
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F9.ColdKeep (CoreKeep CKeep)

namespace ConLecheX86.F2.Compose.ColdKeepCW

theorem coreKeep_CW {L2 : Lim2}
    (hk : ∀ (fe : EnvV) (f : Nat) (e : Bool), KnotKeeps (knotHF2 L2 fe (knotBodiesF2 L2 fe) f e)) :
    CoreKeep (ConLecheX86.F2.Prove.F9.IfaceWhole.CW L2) where
  store_with := fun _ _ => rfl
  infer := fun V d h => (hk V knotFuel false).infer d h
  defeq := fun V d a b => (hk V knotFuel false).defeq d a b

theorem kDeclKeep_natOpArmH_CW {L2 : Lim2}
    (hk : ∀ (fe : EnvV) (f : Nat) (e : Bool), KnotKeeps (knotHF2 L2 fe (knotBodiesF2 L2 fe) f e))
    (hN : ∀ {C : CoreI}, CoreKeep C → ∀ (V : EnvV) (ci : CInfoH) (c : Handle),
      CKeep C (NatPins.natOpArmHF2 C V ci c))
    (V : EnvV) (ci : CInfoH) (c : Handle) :
    KDeclKeep (NatPins.natOpArmHF2 (ConLecheX86.F2.Prove.F9.IfaceWhole.CW L2) V ci c) :=
  hN (coreKeep_CW hk) V ci c

theorem kDeclKeep_checkReducePinH_CW {L2 : Lim2}
    (hk : ∀ (fe : EnvV) (f : Nat) (e : Bool), KnotKeeps (knotHF2 L2 fe (knotBodiesF2 L2 fe) f e))
    (hR : ∀ {C : CoreI}, CoreKeep C → ∀ (V : EnvV) (ci : CInfoH) (c value : Handle),
      CKeep C (NatPins.checkReducePinHF2 C V ci c value))
    (V : EnvV) (ci : CInfoH) (c value : Handle) :
    KDeclKeep (NatPins.checkReducePinHF2 (ConLecheX86.F2.Prove.F9.IfaceWhole.CW L2) V ci c value) :=
  hR (coreKeep_CW hk) V ci c value

theorem kDeclKeep_checkDivModPinH_CW {L2 : Lim2}
    (hk : ∀ (fe : EnvV) (f : Nat) (e : Bool), KnotKeeps (knotHF2 L2 fe (knotBodiesF2 L2 fe) f e))
    (hD : ∀ {C : CoreI}, CoreKeep C → ∀ (pins : List NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle)
      (V : EnvV) (ci : CInfoH) (c : Handle), CKeep C (NatPins.checkDivModPinHF2 C pins pst inl V ci c))
    (pins : List NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle)
    (V : EnvV) (ci : CInfoH) (c : Handle) :
    KDeclKeep (NatPins.checkDivModPinHF2 (ConLecheX86.F2.Prove.F9.IfaceWhole.CW L2) pins pst inl V ci c) :=
  hD (coreKeep_CW hk) pins pst inl V ci c

theorem kDeclKeep_byteOpArmH_CW {L2 : Lim2}
    (hk : ∀ (fe : EnvV) (f : Nat) (e : Bool), KnotKeeps (knotHF2 L2 fe (knotBodiesF2 L2 fe) f e))
    (hBy : ∀ {C : CoreI}, CoreKeep C → ∀ (V : EnvV) (ci : CInfoH) (c : Handle),
      CKeep C (ByteOps.byteOpArmHF2 C V ci c))
    (V : EnvV) (ci : CInfoH) (c : Handle) :
    KDeclKeep (ByteOps.byteOpArmHF2 (ConLecheX86.F2.Prove.F9.IfaceWhole.CW L2) V ci c) :=
  hBy (coreKeep_CW hk) V ci c

theorem kDeclKeep_ofListGateH_CW {L2 : Lim2}
    (hk : ∀ (fe : EnvV) (f : Nat) (e : Bool), KnotKeeps (knotHF2 L2 fe (knotBodiesF2 L2 fe) f e))
    (hOf : ∀ {C : CoreI}, CoreKeep C → ∀ (pins : List NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle)
      (V : EnvV) (ci : CInfoH) (c : Handle), CKeep C (StrGate.ofListGateHF2 C pins pst inl V ci c))
    (pins : List NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle)
    (V : EnvV) (ci : CInfoH) (c : Handle) :
    KDeclKeep (StrGate.ofListGateHF2 (ConLecheX86.F2.Prove.F9.IfaceWhole.CW L2) pins pst inl V ci c) :=
  hOf (coreKeep_CW hk) pins pst inl V ci c

end ConLecheX86.F2.Compose.ColdKeepCW
