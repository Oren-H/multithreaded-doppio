import ConLecheX86.Prove.F11.BelowKeep.IndRoute
import ConLecheX86.Compose.BelowTop.TheTier
import ConLecheX86.M4a.Real
import ConLecheX86.Prove.F9.IfaceWhole
import ConLecheX86.Prove.View.WholeLaws

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.DKA

namespace ConLecheX86.Compose.BelowTop.DeclStep

/-- The checker's core: M4a's knot core on M3's bodies. -/
abbrev CW : CoreI := knotCore m3Bodies

/-- The checker's cold part. -/
abbrev KW : ColdI CW := ConLecheX86.Compose.Tier.theColdM3

/-- **What the arms and the installs give**: each accepting run extends the core's store and keeps
every node below its old top. -/
structure ArmsBelow : Prop where
  install : ∀ (c : CInfoH) (σ σ' : DS CW), installH CW c σ = .ok ((), σ') → ExtTop σ.core.store σ'.core.store
  defn : ∀ (cv : CValH) (v : Handle) (hint : ConLeche.ReducibilityHint) (σ σ' : DS CW),
    defnM CW KW cv v hint σ = .ok ((), σ') → ExtTop σ.core.store σ'.core.store
  thm : ∀ (cv : CValH) (v : Handle) (σ σ' : DS CW),
    thmM CW KW cv v σ = .ok ((), σ') → ExtTop σ.core.store σ'.core.store
  opq : ∀ (cv : CValH) (v : Handle) (σ σ' : DS CW),
    opaqueM CW KW cv v σ = .ok ((), σ') → ExtTop σ.core.store σ'.core.store
  ax : ∀ (cv : CValH) (σ σ' : DS CW),
    axiomM CW KW cv σ = .ok ((), σ') → ExtTop σ.core.store σ'.core.store
  quot : ∀ (k : ConLeche.QuotKind) (cv : CValH) (σ σ' : DS CW),
    quotM CW KW k cv σ = .ok ((), σ') → ExtTop σ.core.store σ'.core.store
  gate : ∀ (pins : List ConLeche.NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle) (V : EnvV) (r : DeclH)
    (σ σ' : DS CW), pinC CW (KW.strGateBeforeH pins pst inl V.wk V r) σ = .ok ((), σ') →
      ExtTop σ.core.store σ'.core.store

/-- **The inductive arm's fold of installs** extends the core's store. -/
theorem foldInstall_below (hA : ArmsBelow) :
    ∀ (L : List CInfoH) (s s2 : DS CW),
      L.foldlM (m := Except Exit) (fun (s : DS CW) c =>
        match installH CW c s with
        | .ok ((), s') => Except.ok s'
        | .error e => Except.error e) s = .ok s2 → ExtTop s.core.store s2.core.store
  | [], s, s2, h => by
    simp only [List.foldlM_nil] at h
    cases h
    exact ExtTop.refl _
  | c :: L, s, s2, h => by
    rw [List.foldlM_cons] at h
    cases hc : installH CW c s with
    | error e =>
      rw [hc] at h
      cases h
    | ok p =>
      obtain ⟨⟨⟩, s1⟩ := p
      rw [hc] at h
      exact (hA.install c s s1 hc).trans (foldInstall_below hA L s1 s2 h)

section
variable [XHost]

/-- The tier the inductive arm runs at. -/
abbrev T0 : ConLecheX86.Prove.F11.TierI := ConLecheX86.Compose.Tier.theTier ConLecheX86.Prove.View.wholeLaws

/-- **Item 11: the inductive arm** extends the core's store, given the block check (`hCB`). -/
theorem indArmH_below (hA : ArmsBelow)
    (hCB : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p : Ind.BlockShape),
      DKX (@Ind.checkBlockDelta RState (T0).I mode fe block p))
    {b : List CInfoH} {nP : Nat} {σ σ' : DS CW} (h : indArmH CW KW b nP σ = .ok ((), σ')) :
    ExtTop σ.core.store σ'.core.store := by
  unfold indArmH at h
  split at h
  next => cases h
  next L Q c' hc =>
    dsimp only at h
    split at h
    next => cases h
    next σ₂ h2 =>
      cases h
      have e1 : ExtTop σ.core.store c'.store :=
        ConLecheX86.Prove.F11.BelowKeep.IndRoute.dkx_checkIndDelta T0 hCB _ _ _ σ.core _ c' hc
      exact e1.trans (foldInstall_below hA L _ σ₂ h2)

theorem kind_below (hA : ArmsBelow)
    (hCB : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p : Ind.BlockShape),
      DKX (@Ind.checkBlockDelta RState (T0).I mode fe block p))
    {r : DeclH} {σ σ' : DS CW}
    (h : (kindPartsH CW KW (indArmH CW KW)).kind r σ = .ok ((), σ')) : ExtTop σ.core.store σ'.core.store := by
  unfold KindParts.kind at h
  split at h <;> (simp only [kindPartsH] at h; split at h) <;>
    first
      | (cases h; done)
      | exact hA.defn _ _ _ _ _ h
      | exact hA.thm _ _ _ _ h
      | exact hA.opq _ _ _ _ h
      | exact hA.ax _ _ _ h
      | exact hA.quot _ _ _ _ h
      | exact indArmH_below hA hCB h

theorem declStep_theParts_below (hA : ArmsBelow)
    (hCB : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p : Ind.BlockShape),
      DKX (@Ind.checkBlockDelta RState (T0).I mode fe block p))
    {front : ByteArray → ByteArray → Except Exit (DS CW × List DeclH)} {r : DeclH} {σ σ' : DS CW}
    (h : declStep (theParts CW KW (indArmH CW KW) front) r σ = .ok ((), σ')) :
    ExtTop σ.core.store σ'.core.store := by
  unfold declStep at h
  split at h
  next => cases h
  next σ1 h1 =>
    have e1 : ExtTop σ.core.store σ1.core.store := hA.gate _ _ _ _ r σ σ1 h1
    split at h
    next => cases h
    next σ2 h2 =>
      have e2 : ExtTop σ.core.store σ2.core.store := e1.trans (kind_below hA hCB h2)
      split at h
      next => cases h
      next =>
        split at h
        next => cases h
        next => cases h
        next =>
          split at h
          · cases h; exact e2
          · cases h

theorem declStep_below_stOK_of (hA : ArmsBelow)
    (hCB : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p : Ind.BlockShape),
      DKX (@Ind.checkBlockDelta RState (T0).I mode fe block p))
    {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
    {preB : ByteArray} {r : (ConLecheX86.Model.theCheckerM3R rd room cap preB).Rec}
    {s s' : ConLecheX86.Prove.F9.IfaceWhole.St} (hok : StOK s.rs.store)
    (h : ConLecheX86.Model.declStep (ConLecheX86.Model.theCheckerM3R rd room cap preB) r s = .ok ((), s')) :
    StOK s'.rs.store ∧ (∀ g : Handle, g < s.rs.store.top → s'.rs.store.nodes[g]? = s.rs.store.nodes[g]?) ∧
      s.rs.store.top ≤ s'.rs.store.top := by
  have hx : ExtTop s.core.store s'.core.store := declStep_theParts_below hA hCB h
  exact ⟨(hx hok).1, (hx hok).2.2, (hx hok).2.1.top⟩

end

end ConLecheX86.Compose.BelowTop.DeclStep
