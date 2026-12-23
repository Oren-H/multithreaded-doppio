import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Compose.Values.KeepsDeclCW
import ConLecheX86.F2.Compose.Values.KeepsDeclAsm
import ConLecheX86.F2.Compose.Supply.ColdKeepCW
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.Model.ResolveMark

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.F2.Compose.PartKd
open ConLecheX86.F2.Compose.Values.F9PinsWhole (AW)

namespace ConLecheX86.F2.Compose.Values.KeepsDeclCWDis

variable [XHost]

theorem keepsDecl_AW_closed (V : ConLecheX86.F2.Compose.Views)
    (h_ccv : ∀ V : ConLecheX86.F2.Compose.Views, ∀ W cv aO aR aS,
      Knot.KDeclKeep (checkConstantValAtR (AW V).C (AW V).K W cv aO aR aS))
    (h_value : ∀ V : ConLecheX86.F2.Compose.Views,
      ∀ (cv : CValH) (v : Handle) (σ σ' : DS (AW V).C) (u : Unit),
      valueMR (AW V).C (AW V).K cv v σ = .ok (u, σ') →
        DeclFlags ((AW V).C.store σ.core) ((AW V).C.store σ'.core) ∧ σ'.env = σ.env)
    (h_prop : ∀ V : ConLecheX86.F2.Compose.Views,
      ∀ (cv : CValH) (σ σ' : DS (AW V).C) (u : Unit),
      propMF2 (AW V).C cv σ = .ok (u, σ') →
        DeclFlags ((AW V).C.store σ.core) ((AW V).C.store σ'.core) ∧ σ'.env = σ.env)
    (hk : ∀ (fe : EnvV) (f : Nat) (e : Bool),
      Knot.KnotKeeps (knotHF2 V.L2 fe (knotBodiesF2 V.L2 fe) f e))
    (hN : ∀ {C : CoreI}, ConLecheX86.Prove.F9.ColdKeep.CoreKeep C → ∀ (W : EnvV) (ci : CInfoH) (c : Handle),
      ConLecheX86.Prove.F9.ColdKeep.CKeep C (NatPins.natOpArmHF2 C W ci c))
    (hR : ∀ {C : CoreI}, ConLecheX86.Prove.F9.ColdKeep.CoreKeep C →
      ∀ (W : EnvV) (ci : CInfoH) (c value : Handle),
      ConLecheX86.Prove.F9.ColdKeep.CKeep C (NatPins.checkReducePinHF2 C W ci c value))
    (hD : ∀ {C : CoreI}, ConLecheX86.Prove.F9.ColdKeep.CoreKeep C →
      ∀ (pins : List NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle) (W : EnvV) (ci : CInfoH)
        (c : Handle),
      ConLecheX86.Prove.F9.ColdKeep.CKeep C (NatPins.checkDivModPinHF2 C pins pst inl W ci c))
    (hBy : ∀ {C : CoreI}, ConLecheX86.Prove.F9.ColdKeep.CoreKeep C → ∀ (W : EnvV) (ci : CInfoH) (c : Handle),
      ConLecheX86.Prove.F9.ColdKeep.CKeep C (ByteOps.byteOpArmHF2 C W ci c))
    (hOf : ∀ {C : CoreI}, ConLecheX86.Prove.F9.ColdKeep.CoreKeep C → ∀ (pins : List NatOpPinSet) (pst : Pins.PinSt)
      (inl : Handle × Handle) (W : EnvV) (ci : CInfoH) (c : Handle),
      ConLecheX86.Prove.F9.ColdKeep.CKeep C (StrGate.ofListGateHF2 C pins pst inl W ci c)) :
    ConLecheX86.F2.Prove.F9.Arms.KeepsDeclR (AW V) :=
  ConLecheX86.F2.Compose.Values.KeepsDeclCW.keepsDecl_AW_closed V
    (fun V' a b c d e => ConLecheX86.F2.Compose.Values.KeepsDeclAsm.keepsDecl_AW V' a b c d e
      (h_ccv V') (h_value V') (h_prop V'))
    (ConLecheX86.F2.Compose.ColdKeepCW.kDeclKeep_natOpArmH_CW (L2 := V.L2) hk hN)
    (ConLecheX86.F2.Compose.ColdKeepCW.kDeclKeep_checkReducePinH_CW (L2 := V.L2) hk hR)
    (ConLecheX86.F2.Compose.ColdKeepCW.kDeclKeep_checkDivModPinH_CW (L2 := V.L2) hk hD)
    (ConLecheX86.F2.Compose.ColdKeepCW.kDeclKeep_byteOpArmH_CW (L2 := V.L2) hk hBy)
    (ConLecheX86.F2.Compose.ColdKeepCW.kDeclKeep_ofListGateH_CW (L2 := V.L2) hk hOf)

end ConLecheX86.F2.Compose.Values.KeepsDeclCWDis
