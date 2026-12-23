import ConLecheX86.Compose.Supply.PartColdKeep
import ConLecheX86.Compose.Supply.ColdKeepGates
import ConLecheX86.Prove.F11.KnotKeepBodies
import ConLecheX86.Prove.F9.IfaceWhole

open Kraken.X64

open ConLeche
open ConLecheX86.Model
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F9.ColdKeep
open ConLecheX86.Prove.F9.IfaceWhole (CW)

namespace ConLecheX86.Compose.ColdKeepCW

/-- **The bundle at the composition's core.** -/
theorem coreKeep_CW : CoreKeep CW where
  store_with := fun _ _ => rfl
  infer := fun V d h => (ConLecheX86.Prove.F11.KnotKeepBodies.knotKeeps_m3 V knotFuel false).infer d h
  defeq := fun V d a b => (ConLecheX86.Prove.F11.KnotKeepBodies.knotKeeps_m3 V knotFuel false).defeq d a b

/-- **Conjunct 4's slot at `CW`: the structural-`Nat` block declares nothing.** -/
theorem kDeclKeep_natOpArmH_CW (V : EnvV) (ci : CInfoH) (c : Handle) :
    KDeclKeep (NatPins.natOpArmH CW V ci c) :=
  ckeep_natOpArmH coreKeep_CW V ci c

/-- **Conjunct 5's slot at `CW`: the compiler-trust pin declares nothing.** -/
theorem kDeclKeep_checkReducePinH_CW (V : EnvV) (ci : CInfoH) (c value : Handle) :
    KDeclKeep (NatPins.checkReducePinH CW V ci c value) :=
  ckeep_checkReducePinH coreKeep_CW V ci c value

/-- **Conjunct 6's slot at `CW`: the `Nat.div`/`Nat.mod` pin declares nothing.** -/
theorem kDeclKeep_checkDivModPinH_CW (pins : List NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle)
    (V : EnvV) (ci : CInfoH) (c : Handle) :
    KDeclKeep (NatPins.checkDivModPinH CW pins pst inl V ci c) :=
  ckeep_checkDivModPinH coreKeep_CW pins pst inl V ci c

/-- **The byte array operations' slot at `CW` declares nothing.** -/
theorem kDeclKeep_byteOpArmH_CW (V : EnvV) (ci : CInfoH) (c : Handle) :
    KDeclKeep (ByteOps.byteOpArmH CW V ci c) :=
  ckeep_byteOpArmH coreKeep_CW V ci c

theorem kDeclKeep_ofListGateH_CW (pins : List NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle)
    (V : EnvV) (ci : CInfoH) (c : Handle) :
    KDeclKeep (StrGate.ofListGateH CW pins pst inl V ci c) :=
  ckeep_ofListGateH coreKeep_CW pins pst inl V ci c

theorem kDeclKeep_strGateBeforeH_CW (pins : List NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle)
    (V : EnvV) (r : DeclH) :
    KDeclKeep (StrGate.strGateBeforeH CW pins pst inl V r) :=
  ckeep_strGateBeforeH coreKeep_CW pins pst inl V r

end ConLecheX86.Compose.ColdKeepCW
