import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.Hand.F2.Prove.F9.M3RU5R
import ConLecheX86.Hand.F2.Compose.BelowTop.HCBR
import ConLecheX86.Hand.F2.Flush.Below.ArmsJoin2aR
import ConLecheX86.F2.Flush.Below.HkU5
import ConLecheX86.Prove.F11.BelowKeep.One
import ConLecheX86.F2.Prove.F11.ExtKeep.BodiesU5

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.Knot ConLecheX86.Prove.F11.BelowKeep.DKA

namespace ConLecheX86.F2.Compose.BelowTop.DeclStep

section

variable [XHost] {L2 : Lim2}

/-- R copy of `hCB` with the marking resolve step. -/
theorem hCBR (C : Leaves (T0R L2)) :
    ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p : Ind.BlockShape),
      DKX (@Ind.checkBlockDeltaF2 RState (Arms.indCtxR (CW L2) (KW L2)) mode fe block p) :=
  hCB_tR C (fun mode block q Q =>
    ConLecheX86.F2.Compose.BelowTop.TailX.dkx_checkBlockTail_sr (T0R L2) C mode block q Q)

/-- R copy of `declStep_below_stOK` with the marking resolve step. -/
theorem declStep_below_stOKR (C : Leaves (T0R L2))
    (hk : ∀ fe : EnvV, KnotKeepsX (knotHF2 L2 fe (knotBodiesF2 L2 fe) knotFuel false))
    (hN : ∀ {wk : Wk} {V : EnvV} {ci : CInfoH} {σ σ' : RState} {u : Unit},
      (KW L2).natOpArmH wk V ci σ = .ok (u, σ') → ExtTop σ.store σ'.store)
    (hD : ∀ {pins : List NatOpPinSet} {pst : Pins.PinSt} {inl : Handle × Handle} {wk : Wk} {V : EnvV}
      {ci : CInfoH} {σ : RState} {p : Pins.PinSt} {σ' : RState},
      (KW L2).divModPinH pins pst inl wk V ci σ = .ok (p, σ') → ExtTop σ.store σ'.store)
    (hBy : ∀ {wk : Wk} {V : EnvV} {ci : CInfoH} {σ σ' : RState} {u : Unit},
      (KW L2).byteOpArmH wk V ci σ = .ok (u, σ') → ExtTop σ.store σ'.store)
    (hOf : ∀ {pins : List NatOpPinSet} {pst : Pins.PinSt} {inl : Handle × Handle} {wk : Wk} {V : EnvV}
      {ci : CInfoH} {σ : RState} {p : Pins.PinSt} {σ' : RState},
      (KW L2).ofListGateH pins pst inl wk V ci σ = .ok (p, σ') → ExtTop σ.store σ'.store)
    (hGb : ∀ {pins : List NatOpPinSet} {pst : Pins.PinSt} {inl : Handle × Handle} {wk : Wk} {V : EnvV}
      {r : DeclH} {σ : RState} {p : Pins.PinSt} {σ' : RState},
      (KW L2).strGateBeforeH pins pst inl wk V r σ = .ok (p, σ') → ExtTop σ.store σ'.store)
    (hR : ∀ {wk : Wk} {V : EnvV} {ci : CInfoH} {x : Handle} {σ : RState} {u : Unit} {σ' : RState},
      (KW L2).reducePinH wk V ci x σ = .ok (u, σ') → ExtTop σ.store σ'.store)
    (hq : ∀ (st : Store) (k : QuotKind) (cv : CValH) (c : CInfoH) (st' : Store),
      (KW L2).quotAtH st k cv = some (c, st') → ExtTop st st')
    (hIR : (∀ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p : Ind.BlockShape),
        DKX (@Ind.checkBlockDeltaF2 RState (Arms.indCtxR (CW L2) (KW L2)) mode fe block p)) →
      ∀ (fe : EnvV) (block : List CInfoH) (nP : Nat),
        DKX (@Ind.checkIndDeltaF2 RState (Arms.indCtxR (CW L2) (KW L2)) fe block nP))
    {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
    {preB : ByteArray} {r : (ConLecheX86.F2.Link.theCheckerM3RU5R L2 rd room cap preB).Rec}
    {s s' : ConLecheX86.F2.Prove.F9.IfaceWhole.St L2} (hok : StOK s.rs.store)
    (h : ConLecheX86.Model.declStep (ConLecheX86.F2.Link.theCheckerM3RU5R L2 rd room cap preB) r s = .ok ((), s')) :
    StOK s'.rs.store ∧ (∀ g : Handle, g < s.rs.store.top → s'.rs.store.nodes[g]? = s.rs.store.nodes[g]?) ∧
      s.rs.store.top ≤ s'.rs.store.top :=
  declStep_below_stOK_hyps5R hk
    (fun fe d i p => kExtKeep_iff.2 (ConLecheX86.F2.Prove.F11.ExtKeep.Infer.kExtKeep_inferLamWH (ConLecheX86.Prove.F11.EnvKeepRead.Knot.kStateSame_probeU _ _ _) (knotKeepsX_iff.1 (hk fe)) d p i)) hN hD hBy hOf hGb hR hq hIR (hCBR C) hok h

end

end ConLecheX86.F2.Compose.BelowTop.DeclStep
