import ConLecheX86.F2.Flush.Below.ArmsBelow2
import ConLecheX86.Hand.F2.Flush.Below.DeclStepBelow2R
import ConLecheX86.Hand.Prove.F11.ResolveKeepsR

open Kraken.X64

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.Knot
open ConLecheX86.Prove.F11.BelowKeep.ArmsKeep (liftC_extTop pinC_extTop)

namespace ConLecheX86.F2.Compose.BelowTop.DeclStep

/-- The marking resolve step extends the store at `knotCoreF2`; it takes the place of `resolveAt_state`. -/
theorem resolveAtR_extTop_knotCoreF2 {L2 : Lim2} {mkB : EnvV → Bodies} {Kc : ConLecheX86.Model.ColdI (knotCoreF2 L2 mkB)}
    {fe : EnvV} {i : Handle} {σ σ' : RState} {u : Unit}
    (h : Arms.resolveAtR (knotCoreF2 L2 mkB) Kc fe i σ = .ok (u, σ')) : ExtTop σ.store σ'.store :=
  ConLecheX86.Prove.F11.BelowKeep.TierLaw.resolveAtR_extTop h

/-- The pass over a declaration's stretch leaves the store as it is. -/
theorem markM_extTop {L2 : Lim2} {mkB : EnvV → Bodies} (cv : CValH) (v : Handle) (σ : DS (CWB L2 mkB)) :
    ExtTop σ.core.store (markM (CWB L2 mkB) cv v σ).core.store := ExtTop.refl _

/-- R copy of `ccvAt_extTop_knotCore` with the marking resolve step. -/
theorem ccvAt_extTop_knotCoreR {L2 : Lim2} {mkB : EnvV → Bodies} (Kc : ConLecheX86.Model.ColdI (knotCoreF2 L2 mkB))
    (hk : ∀ fe : EnvV, KnotKeepsX (knotHF2 L2 fe (mkB fe) knotFuel false))
    (fe : EnvV) (cv : CValH) (a b c : Bool) (σ : RState) (v : Unit) (σ' : RState)
    (h : Arms.checkConstantValAtR (knotCoreF2 L2 mkB) Kc fe cv a b c σ = .ok (v, σ')) :
    ExtTop σ.store σ'.store := by
  simp only [Arms.checkConstantValAtR] at h
  repeat' split at h
  all_goals try cases h
  rename_i _x2 c1 hres _x1 ty c3 hinf _x0 ty2 hens
  exact (resolveAtR_extTop_knotCoreF2 hres).trans (((hk fe).infer 0 cv.type c1 c3 ty hinf).trans
    (TierLaw.kExtKeep_ensureSortK (hk fe) 0 ty c3 σ' ty2 hens))

/-- R copy of `checkConstantValM_extTop` with the marking resolve step. -/
theorem checkConstantValM_extTopR {L2 : Lim2} {mkB : EnvV → Bodies}
    (hk : ∀ fe : EnvV, KnotKeepsX (knotHF2 L2 fe (mkB fe) knotFuel false))
    {cv : CValH} {a b c : Bool} {σ σ' : DS (CWB L2 mkB)}
    (h : checkConstantValMR (CWB L2 mkB) (KWB L2 mkB) cv a b c σ = .ok ((), σ')) : ExtTop σ.core.store σ'.core.store := by
  unfold checkConstantValMR at h
  exact liftC_extTop (fun c0 u c1 hc => ccvAt_extTop_knotCoreR (KWB L2 mkB) hk _ cv a b c c0 u c1 hc) h

/-- `inferVal` extends the store where the knot and the body with a wanted type do. -/
theorem inferVal_extTop {L2 : Lim2} {mkB : EnvV → Bodies}
    (hk : ∀ fe : EnvV, KnotKeepsX (knotHF2 L2 fe (mkB fe) knotFuel false))
    (hW : ∀ (fe : EnvV) (d : Nat) (i p : Handle),
      KExtKeep ((mkB fe).inferW false (knotHF2 L2 fe (mkB fe) knotFuel false) d i p))
    {fe : EnvV} {d : Nat} {h p : Handle} {q : Handle × Bool} {s s' : RState}
    (hr : (CWB L2 mkB).inferVal fe d h p s = .ok (q, s')) : ExtTop s.store s'.store := by
  rcases CoreI.inferVal_run hr with ⟨-, h1⟩ | ⟨-, h1, -⟩
  · exact hW fe d h p s s' q h1
  · exact (hk fe).infer d h s s' q.1 h1

/-- R copy of `valueM_extTop` with the marking resolve step. -/
theorem valueM_extTopR {L2 : Lim2} {mkB : EnvV → Bodies}
    (hk : ∀ fe : EnvV, KnotKeepsX (knotHF2 L2 fe (mkB fe) knotFuel false))
    (hW : ∀ (fe : EnvV) (d : Nat) (i p : Handle),
      KExtKeep ((mkB fe).inferW false (knotHF2 L2 fe (mkB fe) knotFuel false) d i p))
    {cv : CValH} {v : Handle} {σ σ' : DS (CWB L2 mkB)} (h : valueMR (CWB L2 mkB) (KWB L2 mkB) cv v σ = .ok ((), σ')) :
    ExtTop σ.core.store σ'.core.store := by
  unfold valueMR at h
  dsimp only at h
  repeat' split at h
  all_goals try cases h
  all_goals
    have e0 := resolveAtR_extTop_knotCoreF2 ‹Arms.resolveAtR _ _ _ _ _ = .ok _›
    exact e0.trans ((inferVal_extTop hk hW ‹(CWB L2 mkB).inferVal _ _ _ _ _ = .ok _›).trans
      ((hk (EnvV.ofT σ.env σ.wk)).defeq _ _ _ _ _ _
        ‹(CWB L2 mkB).defeq _ _ _ _ _ = .ok _›))

/-- R copy of `defnM_extTop` with the marking resolve step. -/
theorem defnM_extTopR {L2 : Lim2} {mkB : EnvV → Bodies}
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
    {cv : CValH} {v : Handle} {hint : ReducibilityHint}
    {σ σ' : DS (CWB L2 mkB)} (h : defnMR (CWB L2 mkB) (KWB L2 mkB) cv v hint σ = .ok ((), σ')) :
    ExtTop σ.core.store σ'.core.store := by
  unfold defnMR at h
  split at h
  next => cases h
  next σ1 h1 =>
    split at h
    next => cases h
    next σ2 h2 =>
      dsimp only at h
      split at h
      next => cases h
      next σ3 h3 =>
        split at h
        next => cases h
        next σ4 h4 =>
          split at h
          next => cases h
          next σ5 h5 =>
            split at h
            next => cases h
            next σ6 h6 =>
              have e3 : ExtTop σ2.core.store σ3.core.store := by
                split at h3
                · exact liftC_extTop (fun _ _ _ hc => hN hc) h3
                · cases h3; exact ExtTop.refl _
              have e4 : ExtTop σ3.core.store σ4.core.store := by
                split at h4
                · exact liftC_extTop (fun _ _ _ hc => hBy hc) h4
                · cases h4; exact ExtTop.refl _
              have e5 : ExtTop σ4.core.store σ5.core.store := by
                split at h5
                · exact pinC_extTop (fun _ _ _ hc => hD hc) h5
                · cases h5; exact ExtTop.refl _
              have e6 : ExtTop σ5.core.store σ6.core.store := by
                split at h6
                · exact pinC_extTop (fun _ _ _ hc => hOf hc) h6
                · cases h6; exact ExtTop.refl _
              exact (checkConstantValM_extTopR hk h1).trans
                ((valueM_extTopR hk hW h2).trans (e3.trans (e4.trans (e5.trans (e6.trans (installH_extTop h))))))

/-- R copy of `opaqueM_extTop` with the marking resolve step. -/
theorem opaqueM_extTopR {L2 : Lim2} {mkB : EnvV → Bodies}
    (hk : ∀ fe : EnvV, KnotKeepsX (knotHF2 L2 fe (mkB fe) knotFuel false))
    (hW : ∀ (fe : EnvV) (d : Nat) (i p : Handle),
      KExtKeep ((mkB fe).inferW false (knotHF2 L2 fe (mkB fe) knotFuel false) d i p))
    (hR : ∀ {wk : Wk} {V : EnvV} {ci : CInfoH} {x : Handle} {σ : RState} {u : Unit} {σ' : RState},
      (KWB L2 mkB).reducePinH wk V ci x σ = .ok (u, σ') → ExtTop σ.store σ'.store)
    {cv : CValH} {v : Handle} {σ σ' : DS (CWB L2 mkB)}
    (h : opaqueMR (CWB L2 mkB) (KWB L2 mkB) cv v σ = .ok ((), σ')) : ExtTop σ.core.store σ'.core.store := by
  unfold opaqueMR at h
  split at h
  next => cases h
  next σ1 h1 =>
    split at h
    next => cases h
    next σ2 h2 =>
      dsimp only at h
      split at h
      next => cases h
      next σ3 h3 =>
        have e3 : ExtTop σ2.core.store σ3.core.store := by
          split at h3
          · exact liftC_extTop (fun _ _ _ hc => hR hc) h3
          · cases h3; exact ExtTop.refl _
        exact (checkConstantValM_extTopR hk h1).trans
          ((valueM_extTopR hk hW h2).trans (e3.trans (installH_extTop h)))

/-- R copy of `axiomM_extTop` with the marking resolve step. -/
theorem axiomM_extTopR {L2 : Lim2} {mkB : EnvV → Bodies}
    (hk : ∀ fe : EnvV, KnotKeepsX (knotHF2 L2 fe (mkB fe) knotFuel false))
    (hq : ∀ (st : Store) (k : QuotKind) (cv : CValH) (c : CInfoH) (st' : Store),
      (KWB L2 mkB).quotAtH st k cv = some (c, st') → ExtTop st st')
    {cv : CValH} {σ σ' : DS (CWB L2 mkB)} (h : axiomMR (CWB L2 mkB) (KWB L2 mkB) cv σ = .ok ((), σ')) :
    ExtTop σ.core.store σ'.core.store := by
  unfold axiomMR at h
  split at h
  next => exact quotM_extTop hq h
  next =>
    split at h
    next => cases h
    next σ1 h1 =>
      have e1 := checkConstantValM_extTopR hk h1
      dsimp only at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; exact e1)
        | exact e1.trans (installH_extTop h)

/-- R copy of `thmM_extTop` with the marking resolve step. -/
theorem thmM_extTopR {L2 : Lim2} {mkB : EnvV → Bodies}
    (hk : ∀ fe : EnvV, KnotKeepsX (knotHF2 L2 fe (mkB fe) knotFuel false))
    (hW : ∀ (fe : EnvV) (d : Nat) (i p : Handle),
      KExtKeep ((mkB fe).inferW false (knotHF2 L2 fe (mkB fe) knotFuel false) d i p))
    (hP : ∀ {cv : CValH} {σ σ' : DS (CWB L2 mkB)}, propMF2 (CWB L2 mkB) cv σ = .ok ((), σ') →
      ExtTop σ.core.store σ'.core.store)
    {cv : CValH} {v : Handle} {σ σ' : DS (CWB L2 mkB)} (h : thmMRF2 (CWB L2 mkB) (KWB L2 mkB) cv v σ = .ok ((), σ')) :
    ExtTop σ.core.store σ'.core.store := by
  unfold thmMRF2 at h
  split at h
  next => cases h
  next σ1 h1 =>
    split at h
    next => cases h
    next σ2 h2 =>
      split at h
      next => cases h
      next σ3 h3 =>
        exact (checkConstantValM_extTopR hk h1).trans
          ((hP h2).trans ((valueM_extTopR hk hW h3).trans (installH_extTop h)))

theorem armsBelow_ofR {L2 : Lim2} {mkB : EnvV → Bodies}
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
    (hP : ∀ {cv : CValH} {σ σ' : DS (CWB L2 mkB)}, propMF2 (CWB L2 mkB) cv σ = .ok ((), σ') →
      ExtTop σ.core.store σ'.core.store) :
    ArmsBelowR L2 mkB :=
  ⟨fun _ _ _ h => installH_extTop h,
   fun cv v _ σ _ h => (markM_extTop cv v σ).trans (defnM_extTopR hk hW hN hD hBy hOf h),
   fun cv v σ _ h => (markM_extTop cv v σ).trans (thmM_extTopR hk hW hP h),
   fun cv v σ _ h => (markM_extTop cv v σ).trans (opaqueM_extTopR hk hW hR h),
   fun _ _ _ h => axiomM_extTopR hk hq h,
   fun _ _ _ _ h => quotM_extTop hq h,
   fun _ _ _ _ _ _ _ h => pinC_extTop (fun _ _ _ hc => hGb hc) h⟩

end ConLecheX86.F2.Compose.BelowTop.DeclStep
