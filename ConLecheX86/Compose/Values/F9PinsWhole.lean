import ConLecheX86.Compose.Values.F9Pins
import ConLecheX86.Compose.Views
import ConLecheX86.Prove.F9.ArmsWholeStated

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9.PinsC
open ConLecheX86.Compose.Values.F9Pins

namespace ConLecheX86.Compose.Values.F9PinsWhole

variable [XHost] (V : ConLecheX86.Compose.Views)

/-- The composition's arms view. -/
abbrev AW : ArmsI := ConLecheX86.Prove.F9.Arms.Whole.armsWhole V.O V.L

theorem laws_AW : Laws (AW V).C := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem atDecl_AW : AtDecl (AW V) := ConLecheX86.Prove.F9.Arms.Whole.armsWhole_atDecl V.O V.L

theorem growsExt_AW : DivModPin.GrowsExt (AW V) := fun _ _ _ _ hg => hg.1

theorem hK_natOp_AW : ∀ wk W ci, (AW V).K.natOpArmH wk W ci = NatPins.natOpArmH (AW V).C W ci ci.cv.name :=
  fun _ _ _ => rfl

theorem hK_divMod_AW : ∀ pins pst inl wk W ci, (AW V).K.divModPinH pins pst inl wk W ci =
    NatPins.checkDivModPinH (AW V).C pins pst inl W ci ci.cv.name :=
  fun _ _ _ _ _ _ => rfl

theorem hK_reducePin_AW : ∀ wk W ci v, (AW V).K.reducePinH wk W ci v =
    NatPins.checkReducePinH (AW V).C W ci ci.cv.name v :=
  fun _ _ _ _ => rfl

end ConLecheX86.Compose.Values.F9PinsWhole
