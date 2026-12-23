import ConLecheX86.F2.Flush.Below.ArmsJoin2a
import ConLecheX86.Hand.F2.Flush.Below.ArmsBelow2R

open Kraken.X64

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.Knot

namespace ConLecheX86.F2.Compose.BelowTop.DeclStep

/-- R copy of `armsBelow_of5` with the marking resolve step. -/
theorem armsBelow_of5R {L2 : Lim2} {mkB : EnvV → Bodies}
    (hk : ∀ fe : EnvV, KnotKeepsX (knotHF2 L2 fe (mkB fe) knotFuel false))
    (hW : ∀ (fe : EnvV) (d : Nat) (i p : Handle),
      KExtKeep ((mkB fe).inferW false (knotHF2 L2 fe (mkB fe) knotFuel false) d i p))
    (hN : ∀ {wk : Wk} {V : EnvV} {ci : CInfoH} {σ σ' : RState} {u : Unit},
      (KWB L2 mkB).natOpArmH wk V ci σ = .ok (u, σ') → ExtTop σ.store σ'.store)
    (hD : ∀ {pins : List NatOpPinSet} {pst : Pins.PinSt} {inl : Handle × Handle} {wk : Wk} {V : EnvV}
      {ci : CInfoH} {σ : RState} {p : Pins.PinSt} {σ' : RState},
      (KWB L2 mkB).divModPinH pins pst inl wk V ci σ = .ok (p, σ') → ExtTop σ.store σ'.store)
    (hBy : ∀ {wk : Wk} {V : EnvV} {ci : CInfoH} {σ σ' : RState} {u : Unit},
      (KWB L2 mkB).byteOpArmH wk V ci σ = .ok (u, σ') → ExtTop σ.store σ'.store)
    (hOf : ∀ {pins : List NatOpPinSet} {pst : Pins.PinSt} {inl : Handle × Handle} {wk : Wk} {V : EnvV}
      {ci : CInfoH} {σ : RState} {p : Pins.PinSt} {σ' : RState},
      (KWB L2 mkB).ofListGateH pins pst inl wk V ci σ = .ok (p, σ') → ExtTop σ.store σ'.store)
    (hGb : ∀ {pins : List NatOpPinSet} {pst : Pins.PinSt} {inl : Handle × Handle} {wk : Wk} {V : EnvV}
      {r : DeclH} {σ : RState} {p : Pins.PinSt} {σ' : RState},
      (KWB L2 mkB).strGateBeforeH pins pst inl wk V r σ = .ok (p, σ') → ExtTop σ.store σ'.store)
    (hR : ∀ {wk : Wk} {V : EnvV} {ci : CInfoH} {x : Handle} {σ : RState} {u : Unit} {σ' : RState},
      (KWB L2 mkB).reducePinH wk V ci x σ = .ok (u, σ') → ExtTop σ.store σ'.store)
    (hq : ∀ (st : Store) (k : QuotKind) (cv : CValH) (c : CInfoH) (st' : Store),
      (KWB L2 mkB).quotAtH st k cv = some (c, st') → ExtTop st st') :
    ArmsBelowR L2 mkB :=
  armsBelow_ofR hk hW hN hD hBy hOf hGb hR hq (fun h => propM_extTop hk h)

/-- R copy of `declStep_below_stOK_hyps5` with the marking resolve step. -/
theorem declStep_below_stOK_hyps5R {L2 : Lim2} {mkB : EnvV → Bodies}
    (hk : ∀ fe : EnvV, KnotKeepsX (knotHF2 L2 fe (mkB fe) knotFuel false))
    (hW : ∀ (fe : EnvV) (d : Nat) (i p : Handle),
      KExtKeep ((mkB fe).inferW false (knotHF2 L2 fe (mkB fe) knotFuel false) d i p))
    (hN : ∀ {wk : Wk} {V : EnvV} {ci : CInfoH} {σ σ' : RState} {u : Unit},
      (KWB L2 mkB).natOpArmH wk V ci σ = .ok (u, σ') → ExtTop σ.store σ'.store)
    (hD : ∀ {pins : List NatOpPinSet} {pst : Pins.PinSt} {inl : Handle × Handle} {wk : Wk} {V : EnvV}
      {ci : CInfoH} {σ : RState} {p : Pins.PinSt} {σ' : RState},
      (KWB L2 mkB).divModPinH pins pst inl wk V ci σ = .ok (p, σ') → ExtTop σ.store σ'.store)
    (hBy : ∀ {wk : Wk} {V : EnvV} {ci : CInfoH} {σ σ' : RState} {u : Unit},
      (KWB L2 mkB).byteOpArmH wk V ci σ = .ok (u, σ') → ExtTop σ.store σ'.store)
    (hOf : ∀ {pins : List NatOpPinSet} {pst : Pins.PinSt} {inl : Handle × Handle} {wk : Wk} {V : EnvV}
      {ci : CInfoH} {σ : RState} {p : Pins.PinSt} {σ' : RState},
      (KWB L2 mkB).ofListGateH pins pst inl wk V ci σ = .ok (p, σ') → ExtTop σ.store σ'.store)
    (hGb : ∀ {pins : List NatOpPinSet} {pst : Pins.PinSt} {inl : Handle × Handle} {wk : Wk} {V : EnvV}
      {r : DeclH} {σ : RState} {p : Pins.PinSt} {σ' : RState},
      (KWB L2 mkB).strGateBeforeH pins pst inl wk V r σ = .ok (p, σ') → ExtTop σ.store σ'.store)
    (hR : ∀ {wk : Wk} {V : EnvV} {ci : CInfoH} {x : Handle} {σ : RState} {u : Unit} {σ' : RState},
      (KWB L2 mkB).reducePinH wk V ci x σ = .ok (u, σ') → ExtTop σ.store σ'.store)
    (hq : ∀ (st : Store) (k : QuotKind) (cv : CValH) (c : CInfoH) (st' : Store),
      (KWB L2 mkB).quotAtH st k cv = some (c, st') → ExtTop st st')
    (hIR : (∀ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p : Ind.BlockShape),
        ConLecheX86.Prove.F11.BelowKeep.DKA.DKX
          (@Ind.checkBlockDeltaF2 RState (Arms.indCtxR (CWB L2 mkB) (KWB L2 mkB)) mode fe block p)) →
      ∀ (fe : EnvV) (block : List CInfoH) (nP : Nat),
        ConLecheX86.Prove.F11.BelowKeep.DKA.DKX
          (@Ind.checkIndDeltaF2 RState (Arms.indCtxR (CWB L2 mkB) (KWB L2 mkB)) fe block nP))
    (hCB : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p : Ind.BlockShape),
      ConLecheX86.Prove.F11.BelowKeep.DKA.DKX
        (@Ind.checkBlockDeltaF2 RState (Arms.indCtxR (CWB L2 mkB) (KWB L2 mkB)) mode fe block p))
    {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
    {preB : ByteArray} {r : (chkBR L2 mkB rd room cap preB).Rec}
    {s s' : DS (CWB L2 mkB)} (hok : StOK s.core.store)
    (h : ConLecheX86.Model.declStep (chkBR L2 mkB rd room cap preB) r s = .ok ((), s')) :
    StOK s'.core.store ∧ (∀ g : Handle, g < s.core.store.top → s'.core.store.nodes[g]? = s.core.store.nodes[g]?) ∧
      s.core.store.top ≤ s'.core.store.top :=
  declStep_below_stOK_cbR (armsBelow_of5R hk hW hN hD hBy hOf hGb hR hq) hIR hCB hok h

end ConLecheX86.F2.Compose.BelowTop.DeclStep
