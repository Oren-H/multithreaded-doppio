import ConLecheX86.F2.Compose.Values.KnotBodiesKeep
import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Compose.Values.KeepsDeclCWDis
import ConLecheX86.F2.Copies.BelowKeepH2
import ConLecheX86.Hand.Compose.Values.KeepsDeclRF2
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F11.EnvKeepRead

namespace ConLecheX86.F2.Compose.Values.KeepsDeclClosedA

variable [XHost]

omit [XHost] in
/-- **The U5 knot keeps the numbers at the views' limits, from its bodies**. -/
theorem hk_of (hB : ∀ (L2 : Lim2) (fe : EnvV), Knot.BodiesKeep (knotBodiesF2 L2 fe)) (L2 : Lim2) :
    ∀ fe : EnvV, Knot.KnotKeeps (knotHF2 L2 fe (knotBodiesF2 L2 fe) knotFuel false) :=
  fun fe => ConLecheX86.F2.Prove.F11.EnvKeepRead.Knot.knotH_keeps L2 fe (hB L2 fe) knotFuel false

theorem keepsDecl_AW_closed_rel
    (hB : ∀ (L2 : Lim2) (fe : EnvV), Knot.BodiesKeep (knotBodiesF2 L2 fe))
    (hD : ∀ {C : CoreI}, ConLecheX86.Prove.F9.ColdKeep.CoreKeep C →
      ∀ (pins : List NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle) (W : EnvV) (ci : CInfoH)
        (c : Handle), ConLecheX86.Prove.F9.ColdKeep.CKeep C (NatPins.checkDivModPinHF2 C pins pst inl W ci c))
    (V : ConLecheX86.F2.Compose.Views) :
    ConLecheX86.F2.Prove.F9.Arms.KeepsDeclR (ConLecheX86.F2.Prove.F9.Arms.Whole.armsWhole V.O V.LR) :=
  ConLecheX86.F2.Compose.Values.KeepsDeclCWDis.keepsDecl_AW_closed V
    (by
      intro V' W cv aO aR aS s s' a h
      exact ConLecheX86.Compose.Values.StepKeepsDecl.ccv_declF2R V'.L2 (mkB := knotBodiesF2 V'.L2) _
        (hk_of hB V'.L2) W cv aO aR aS s s' a h)
    (by
      intro V' cv v σ σ' u h
      exact ConLecheX86.Compose.Values.StepKeepsDecl.valueM_declF2R V'.L2 (mkB := knotBodiesF2 V'.L2) _
        (hk_of hB V'.L2) (fun fe d i p => (hB V'.L2 fe).inferW false _ (hk_of hB V'.L2 fe) d i p) cv v σ σ' u h)
    (by
      intro V' cv σ σ' u h
      exact ConLecheX86.Compose.Values.StepKeepsDecl.propM_declF2 V'.L2 (mkB := knotBodiesF2 V'.L2)
        (hk_of hB V'.L2) cv σ σ' u h)
    (fun fe f e => ConLecheX86.F2.Prove.F11.EnvKeepRead.Knot.knotH_keeps V.L2 fe (hB V.L2 fe) f e)
    ConLecheX86.Prove.F9.ColdKeep.ckeep_natOpArmHF2
    ConLecheX86.Prove.F9.ColdKeep.ckeep_checkReducePinHF2
    hD
    ConLecheX86.Prove.F9.ColdKeep.ckeep_byteOpArmHF2
    ConLecheX86.Prove.F9.ColdKeep.ckeep_ofListGateHF2

theorem keepsDecl_AW_closed (V : ConLecheX86.F2.Compose.Views) :
    ConLecheX86.F2.Prove.F9.Arms.KeepsDeclR (ConLecheX86.F2.Prove.F9.Arms.Whole.armsWhole V.O V.LR) :=
  keepsDecl_AW_closed_rel
    (fun L2 fe => ConLecheX86.F2.Compose.Values.HeadKeepsF2.bodiesKeep_Km L2 fe)
    ConLecheX86.Prove.F9.ColdKeep.ckeep_checkDivModPinHF2 V

omit [XHost] in
theorem keepsDecl_AW_closed_binder : ∀ [XHost] (V : ConLecheX86.F2.Compose.Views),
    ConLecheX86.F2.Prove.F9.Arms.KeepsDeclR (ConLecheX86.F2.Prove.F9.Arms.Whole.armsWhole V.O V.LR) :=
  fun V => keepsDecl_AW_closed V

end ConLecheX86.F2.Compose.Values.KeepsDeclClosedA
