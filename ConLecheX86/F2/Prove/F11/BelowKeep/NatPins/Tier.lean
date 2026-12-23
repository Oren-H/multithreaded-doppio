import ConLecheX86.Prove.F11.BelowKeep.NatPins.Walk
import ConLecheX86.F2.Flush.Below.DeclStepBelow2

open Kraken.X64

set_option autoImplicit false

open ConLeche
open ConLecheX86.Model
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.Knot
open ConLecheX86.Prove.F11.BelowKeep.NatPinsX (CoreExt CExt)
open ConLecheX86.F2.Compose.BelowTop.DeclStep (CW KW CWB KWB)

namespace ConLecheX86.F2.Prove.F11.BelowKeep.NatPinsX

theorem coreExt_knotCore_m3 {L2 : Lim2} {mkB : EnvV → Bodies}
    (hk : ∀ fe : EnvV, KnotKeepsX (knotHF2 L2 fe (mkB fe) knotFuel false)) :
    CoreExt (CWB L2 mkB) where
  store_with := fun _ _ => rfl
  infer := fun V d h => (hk V).infer d h
  defeq := fun V d a b => (hk V).defeq d a b

theorem natOpArmH_extTop {L2 : Lim2} {mkB : EnvV → Bodies}
    (hk : ∀ fe : EnvV, KnotKeepsX (knotHF2 L2 fe (mkB fe) knotFuel false))
    (hW : ∀ {C : CoreI}, CoreExt C → ∀ (V : EnvV) (ci : CInfoH) (c : Handle),
      CExt C (NatPins.natOpArmHF2 C V ci c))
    {wk : Wk} {V : EnvV} {ci : CInfoH} {σ σ' : RState} {u : Unit}
    (h : (KWB L2 mkB).natOpArmH wk V ci σ = .ok (u, σ')) : ExtTop σ.store σ'.store :=
  hW (coreExt_knotCore_m3 hk) V ci ci.cv.name σ σ' u h

theorem divModPinH_extTop {L2 : Lim2} {mkB : EnvV → Bodies}
    (hk : ∀ fe : EnvV, KnotKeepsX (knotHF2 L2 fe (mkB fe) knotFuel false))
    (hW : ∀ {C : CoreI}, CoreExt C → ∀ (pins : List NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle)
      (V : EnvV) (ci : CInfoH) (c : Handle), CExt C (NatPins.checkDivModPinHF2 C pins pst inl V ci c))
    {pins : List NatOpPinSet} {pst : Pins.PinSt} {inl : Handle × Handle} {wk : Wk}
    {V : EnvV} {ci : CInfoH} {σ : RState} {p : Pins.PinSt} {σ' : RState}
    (h : (KWB L2 mkB).divModPinH pins pst inl wk V ci σ = .ok (p, σ')) :
    ExtTop σ.store σ'.store :=
  hW (coreExt_knotCore_m3 hk) pins pst inl V ci ci.cv.name σ σ' p h

theorem byteOpArmH_extTop {L2 : Lim2} {mkB : EnvV → Bodies}
    (hk : ∀ fe : EnvV, KnotKeepsX (knotHF2 L2 fe (mkB fe) knotFuel false))
    (hW : ∀ {C : CoreI}, CoreExt C → ∀ (V : EnvV) (ci : CInfoH) (c : Handle),
      CExt C (ByteOps.byteOpArmHF2 C V ci c))
    {wk : Wk} {V : EnvV} {ci : CInfoH} {σ σ' : RState} {u : Unit}
    (h : (KWB L2 mkB).byteOpArmH wk V ci σ = .ok (u, σ')) : ExtTop σ.store σ'.store :=
  hW (coreExt_knotCore_m3 hk) V ci ci.cv.name σ σ' u h

theorem ofListGateH_extTop {L2 : Lim2} {mkB : EnvV → Bodies}
    (hk : ∀ fe : EnvV, KnotKeepsX (knotHF2 L2 fe (mkB fe) knotFuel false))
    (hW : ∀ {C : CoreI}, CoreExt C → ∀ (pins : List NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle)
      (V : EnvV) (ci : CInfoH) (c : Handle), CExt C (StrGate.ofListGateHF2 C pins pst inl V ci c))
    {pins : List NatOpPinSet} {pst : Pins.PinSt} {inl : Handle × Handle} {wk : Wk}
    {V : EnvV} {ci : CInfoH} {σ : RState} {p : Pins.PinSt} {σ' : RState}
    (h : (KWB L2 mkB).ofListGateH pins pst inl wk V ci σ = .ok (p, σ')) :
    ExtTop σ.store σ'.store :=
  hW (coreExt_knotCore_m3 hk) pins pst inl V ci ci.cv.name σ σ' p h

theorem strGateBeforeH_extTop {L2 : Lim2} {mkB : EnvV → Bodies}
    (hk : ∀ fe : EnvV, KnotKeepsX (knotHF2 L2 fe (mkB fe) knotFuel false))
    (hW : ∀ {C : CoreI}, CoreExt C → ∀ (pins : List NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle)
      (V : EnvV) (r : DeclH), CExt C (StrGate.strGateBeforeHF2 C pins pst inl V r))
    {pins : List NatOpPinSet} {pst : Pins.PinSt} {inl : Handle × Handle} {wk : Wk}
    {V : EnvV} {r : DeclH} {σ : RState} {p : Pins.PinSt} {σ' : RState}
    (h : (KWB L2 mkB).strGateBeforeH pins pst inl wk V r σ = .ok (p, σ')) :
    ExtTop σ.store σ'.store :=
  hW (coreExt_knotCore_m3 hk) pins pst inl V r σ σ' p h

theorem reducePinH_extTop {L2 : Lim2} {mkB : EnvV → Bodies}
    (hk : ∀ fe : EnvV, KnotKeepsX (knotHF2 L2 fe (mkB fe) knotFuel false))
    (hW : ∀ {C : CoreI}, CoreExt C → ∀ (V : EnvV) (ci : CInfoH) (c value : Handle),
      CExt C (NatPins.checkReducePinHF2 C V ci c value))
    {wk : Wk} {V : EnvV} {ci : CInfoH} {x : Handle} {σ : RState} {u : Unit}
    {σ' : RState} (h : (KWB L2 mkB).reducePinH wk V ci x σ = .ok (u, σ')) :
    ExtTop σ.store σ'.store :=
  hW (coreExt_knotCore_m3 hk) V ci ci.cv.name x σ σ' u h

end ConLecheX86.F2.Prove.F11.BelowKeep.NatPinsX
