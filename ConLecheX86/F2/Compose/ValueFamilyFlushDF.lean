import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.F9.DeclFacts2Names
import ConLecheX86.F2.Prove.F9.FlushInstTheMAt0
import ConLecheX86.Hand.F2.Compose.BelowTop.FinalR
import ConLecheX86.Hand.F2.Compose.BelowTop.HCBR
import ConLecheX86.Hand.F2.Flush.Below.ArmsJoin2aR
import ConLecheX86.Hand.F2.Flush.Below.DeclStepBelow2R
import ConLecheX86.Hand.F2.Prove.F9.DeclStepNamesRF2
import ConLecheX86.Hand.Model.ResolveMark
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Prove.F9.FlushInstTheM

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.Knot ConLecheX86.Prove.F11.BelowKeep.DKA
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Prove.F9.FlushInst (DeclFacts2)

namespace ConLecheX86.F2.Compose.BelowTop.DeclStep

/-- **The ten model facts of `declStep_below_stOK` at the limits `L2`**, one field per binder of
`Final.declStep_below_stOK` (same order, same text). -/
structure BelowHyps2 [XHost] (L2 : Lim2) : Prop where
  leaves : Leaves (T0R L2)
  hk : ∀ fe : EnvV, KnotKeepsX (knotHF2 L2 fe (knotBodiesF2 L2 fe) knotFuel false)
  /-- the nat-op pin arm keeps the store's top part -/
  hN : ∀ {wk : Wk} {V : EnvV} {ci : CInfoH} {σ σ' : RState} {u : Unit},
    (KW L2).natOpArmH wk V ci σ = .ok (u, σ') → ExtTop σ.store σ'.store
  /-- the div/mod pin arm keeps the store's top part -/
  hD : ∀ {pins : List NatOpPinSet} {pst : Pins.PinSt} {inl : Handle × Handle} {wk : Wk} {V : EnvV}
    {ci : CInfoH} {σ : RState} {p : Pins.PinSt} {σ' : RState},
    (KW L2).divModPinH pins pst inl wk V ci σ = .ok (p, σ') → ExtTop σ.store σ'.store
  /-- the byte array operations' arm keeps the store's top part -/
  hBy : ∀ {wk : Wk} {V : EnvV} {ci : CInfoH} {σ σ' : RState} {u : Unit},
    (KW L2).byteOpArmH wk V ci σ = .ok (u, σ') → ExtTop σ.store σ'.store
  hOf : ∀ {pins : List NatOpPinSet} {pst : Pins.PinSt} {inl : Handle × Handle} {wk : Wk} {V : EnvV}
    {ci : CInfoH} {σ : RState} {p : Pins.PinSt} {σ' : RState},
    (KW L2).ofListGateH pins pst inl wk V ci σ = .ok (p, σ') → ExtTop σ.store σ'.store
  hGb : ∀ {pins : List NatOpPinSet} {pst : Pins.PinSt} {inl : Handle × Handle} {wk : Wk} {V : EnvV}
    {r : DeclH} {σ : RState} {p : Pins.PinSt} {σ' : RState},
    (KW L2).strGateBeforeH pins pst inl wk V r σ = .ok (p, σ') → ExtTop σ.store σ'.store
  /-- the reduce pin arm keeps the store's top part -/
  hR : ∀ {wk : Wk} {V : EnvV} {ci : CInfoH} {x : Handle} {σ : RState} {u : Unit} {σ' : RState},
    (KW L2).reducePinH wk V ci x σ = .ok (u, σ') → ExtTop σ.store σ'.store
  /-- the quotient constants keep the store's top part -/
  hq : ∀ (st : Store) (k : QuotKind) (cv : CValH) (c : CInfoH) (st' : Store),
    (KW L2).quotAtH st k cv = some (c, st') → ExtTop st st'
  /-- the inductive route: the block check's keep fact gives the inductive check's -/
  hIR : (∀ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p : Ind.BlockShape),
      DKX (@Ind.checkBlockDeltaF2 RState (Arms.indCtxR (CW L2) (KW L2)) mode fe block p)) →
    ∀ (fe : EnvV) (block : List CInfoH) (nP : Nat),
      DKX (@Ind.checkIndDeltaF2 RState (Arms.indCtxR (CW L2) (KW L2)) fe block nP)

theorem declFacts2_of_hyps [XHost] {L2 : Lim2} (H : BelowHyps2 L2) : DeclFacts2 L2 :=
  ConLecheX86.F2.Prove.F9.FlushInst.declFacts2_of_below
    (fun hok h => declStep_below_stOKR H.leaves H.hk H.hN H.hD H.hBy H.hOf H.hGb H.hR H.hq H.hIR hok h)

end ConLecheX86.F2.Compose.BelowTop.DeclStep

namespace ConLecheX86.F2.Compose.BelowTop.DeclStep

theorem declFacts2At_of_hyps [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (H : BelowHyps2 L2) :
    ConLecheX86.F2.Prove.F9.FlushInst.DeclFacts2At M L2 where
  below_stOK := by
    intro rd room cap preB r σ σ' hok h
    have hx : ExtTop σ.rs.store σ'.rs.store :=
      declStep_theParts_belowR (armsBelow_of5R H.hk
        (fun fe d i p => kExtKeep_iff.2 (ConLecheX86.F2.Prove.F11.ExtKeep.Infer.kExtKeep_inferLamWH (ConLecheX86.Prove.F11.EnvKeepRead.Knot.kStateSame_probeU _ _ _) (knotKeepsX_iff.1 (H.hk fe)) d p i)) H.hN H.hD H.hBy H.hOf H.hGb H.hR H.hq) H.hIR (hCBR H.leaves) h
    exact ⟨(hx hok).1, (hx hok).2.2, (hx hok).2.1.top⟩
  names := by
    intro rd room cap preB r σ σ' hwf h
    exact ConLecheX86.Prove.Cap16.Names.declStep_theParts_namesRF2
      (ConLecheX86.Prove.Cap16.Names.quotNamesOK_theColdF2 _)
      (ConLecheX86.F2.Prove.F9.FlushInst.gateQuotOK_U5 L2) (Store.WF2.toWF hwf) h

end ConLecheX86.F2.Compose.BelowTop.DeclStep

namespace ConLecheX86.F2.Compose.ValueM

open ConLecheX86.F2.Compose.BelowTop.DeclStep (BelowHyps2 declFacts2_of_hyps)

/-- **`DF` for every call** (the argument of `LM` / `LMc`), from the ten model facts at every call's limits. -/
theorem dfAt [XHost] (H : ∀ a : CallArgs, BelowHyps2 ((mapAtOf a).M.lim2 a.b.size)) :
    ∀ a : CallArgs, DeclFacts2 ((mapAtOf a).M.lim2 a.b.size) :=
  fun a => declFacts2_of_hyps (H a)

/-- **`DFA` for every call**, from the same ten model facts. -/
theorem dfaAt [XHost] (H : ∀ a : CallArgs, BelowHyps2 ((mapAtOf a).M.lim2 a.b.size)) :
    ∀ a : CallArgs,
      ConLecheX86.F2.Prove.F9.FlushInst.DeclFacts2At (mapAtOf a).M ((mapAtOf a).M.lim2 a.b.size) :=
  fun a => ConLecheX86.F2.Compose.BelowTop.DeclStep.declFacts2At_of_hyps _ (H a)

end ConLecheX86.F2.Compose.ValueM
