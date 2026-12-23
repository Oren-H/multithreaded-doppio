import ConLecheX86.Prove.F11.BelowKeep.NatPins.Walk
import ConLecheX86.Prove.F11.BelowKeep.NatPins.Gates
import ConLecheX86.Prove.F11.BelowKeep.Bodies
import ConLecheX86.Compose.TierF11

open Kraken.X64

set_option autoImplicit false

open ConLeche
open ConLecheX86.Model
open ConLecheX86.Prove.F11.BelowKeep

namespace ConLecheX86.Prove.F11.BelowKeep.NatPinsX

/-- **The bundle at the checker's core.** -/
theorem coreExt_knotCore_m3 : CoreExt (knotCore m3Bodies) where
  store_with := fun _ _ => rfl
  infer := fun V d h => (ConLecheX86.Prove.F11.BelowKeep.Bodies.knotKeepsX_m3 V knotFuel false).infer d h
  defeq := fun V d a b => (ConLecheX86.Prove.F11.BelowKeep.Bodies.knotKeepsX_m3 V knotFuel false).defeq d a b

/-- **The structural-`Nat` slot extends the store.** -/
theorem natOpArmH_extTop {wk : Wk} {V : EnvV} {ci : CInfoH} {σ σ' : RState} {u : Unit}
    (h : ConLecheX86.Compose.Tier.theColdM3.natOpArmH wk V ci σ = .ok (u, σ')) : ExtTop σ.store σ'.store :=
  cext_natOpArmH coreExt_knotCore_m3 V ci ci.cv.name σ σ' u h

/-- **The byte array operations' slot extends the store.** -/
theorem byteOpArmH_extTop {wk : Wk} {V : EnvV} {ci : CInfoH} {σ σ' : RState} {u : Unit}
    (h : ConLecheX86.Compose.Tier.theColdM3.byteOpArmH wk V ci σ = .ok (u, σ')) : ExtTop σ.store σ'.store :=
  cext_byteOpArmH coreExt_knotCore_m3 V ci ci.cv.name σ σ' u h

theorem ofListGateH_extTop {pins : List NatOpPinSet} {pst : Pins.PinSt} {inl : Handle × Handle} {wk : Wk}
    {V : EnvV} {ci : CInfoH} {σ : RState} {p : Pins.PinSt} {σ' : RState}
    (h : ConLecheX86.Compose.Tier.theColdM3.ofListGateH pins pst inl wk V ci σ = .ok (p, σ')) :
    ExtTop σ.store σ'.store :=
  cext_ofListGateH coreExt_knotCore_m3 pins pst inl V ci ci.cv.name σ σ' p h

theorem strGateBeforeH_extTop {pins : List NatOpPinSet} {pst : Pins.PinSt} {inl : Handle × Handle} {wk : Wk}
    {V : EnvV} {r : DeclH} {σ : RState} {p : Pins.PinSt} {σ' : RState}
    (h : ConLecheX86.Compose.Tier.theColdM3.strGateBeforeH pins pst inl wk V r σ = .ok (p, σ')) :
    ExtTop σ.store σ'.store :=
  cext_strGateBeforeH coreExt_knotCore_m3 pins pst inl V r σ σ' p h

/-- **The `Nat.div`/`Nat.mod` slot extends the store.** -/
theorem divModPinH_extTop {pins : List NatOpPinSet} {pst : Pins.PinSt} {inl : Handle × Handle} {wk : Wk}
    {V : EnvV} {ci : CInfoH} {σ : RState} {p : Pins.PinSt} {σ' : RState}
    (h : ConLecheX86.Compose.Tier.theColdM3.divModPinH pins pst inl wk V ci σ = .ok (p, σ')) :
    ExtTop σ.store σ'.store :=
  cext_checkDivModPinH coreExt_knotCore_m3 pins pst inl V ci ci.cv.name σ σ' p h

/-- **The compiler-trust slot extends the store.** -/
theorem reducePinH_extTop {wk : Wk} {V : EnvV} {ci : CInfoH} {x : Handle} {σ : RState} {u : Unit}
    {σ' : RState} (h : ConLecheX86.Compose.Tier.theColdM3.reducePinH wk V ci x σ = .ok (u, σ')) :
    ExtTop σ.store σ'.store :=
  cext_checkReducePinH coreExt_knotCore_m3 V ci ci.cv.name x σ σ' u h

end ConLecheX86.Prove.F11.BelowKeep.NatPinsX
