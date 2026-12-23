import ConLecheX86.F2.Flush.Below.DeclStepBelow2
import ConLecheX86.Hand.Model.ResolveMark
import ConLecheX86.Hand.F2.Model2.CopyR

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.DKA

namespace ConLecheX86.F2.Compose.BelowTop.DeclStep

/-- R copy of `chkB` with the marking resolve step. -/
noncomputable abbrev chkBR (L2 : Lim2) (mkB : EnvV → Bodies) (rd : ConLecheX86.Model.Parse.LineReader)
    (room : ConLecheX86.Model.Parse.Room) (cap : Nat) (preB : ByteArray) : Parts :=
  theModelRF2 L2 mkB (thePinArmsF2 (knotCoreF2 L2 mkB)) rd room cap preB Prep.prepH

/-- R copy of `ArmsBelow` with the marking resolve step. -/
structure ArmsBelowR (L2 : Lim2) (mkB : EnvV → Bodies) : Prop where
  install : ∀ (c : CInfoH) (σ σ' : DS (CWB L2 mkB)), installH (CWB L2 mkB) c σ = .ok ((), σ') →
    ExtTop σ.core.store σ'.core.store
  defn : ∀ (cv : CValH) (v : Handle) (hint : ConLeche.ReducibilityHint) (σ σ' : DS (CWB L2 mkB)),
    defnMR (CWB L2 mkB) (KWB L2 mkB) cv v hint σ = .ok ((), σ') → ExtTop σ.core.store σ'.core.store
  thm : ∀ (cv : CValH) (v : Handle) (σ σ' : DS (CWB L2 mkB)),
    thmMRF2 (CWB L2 mkB) (KWB L2 mkB) cv v σ = .ok ((), σ') → ExtTop σ.core.store σ'.core.store
  opq : ∀ (cv : CValH) (v : Handle) (σ σ' : DS (CWB L2 mkB)),
    opaqueMR (CWB L2 mkB) (KWB L2 mkB) cv v σ = .ok ((), σ') → ExtTop σ.core.store σ'.core.store
  ax : ∀ (cv : CValH) (σ σ' : DS (CWB L2 mkB)),
    axiomMR (CWB L2 mkB) (KWB L2 mkB) cv σ = .ok ((), σ') → ExtTop σ.core.store σ'.core.store
  quot : ∀ (k : ConLeche.QuotKind) (cv : CValH) (σ σ' : DS (CWB L2 mkB)),
    quotM (CWB L2 mkB) (KWB L2 mkB) k cv σ = .ok ((), σ') → ExtTop σ.core.store σ'.core.store
  gate : ∀ (pins : List ConLeche.NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle) (V : EnvV) (r : DeclH)
    (σ σ' : DS (CWB L2 mkB)), pinC (CWB L2 mkB) ((KWB L2 mkB).strGateBeforeH pins pst inl V.wk V r) σ = .ok ((), σ') →
      ExtTop σ.core.store σ'.core.store

/-- R copy of `foldInstall_below` with the marking resolve step. -/
theorem foldInstall_belowR {L2 : Lim2} {mkB : EnvV → Bodies} (hA : ArmsBelowR L2 mkB) :
    ∀ (L : List CInfoH) (s s2 : DS (CWB L2 mkB)),
      L.foldlM (m := Except Exit) (fun (s : DS (CWB L2 mkB)) c =>
        match installH (CWB L2 mkB) c s with
        | .ok ((), s') => Except.ok s'
        | .error e => Except.error e) s = .ok s2 → ExtTop s.core.store s2.core.store
  | [], s, s2, h => by
    simp only [List.foldlM_nil] at h
    cases h
    exact ExtTop.refl _
  | c :: L, s, s2, h => by
    rw [List.foldlM_cons] at h
    cases hc : installH (CWB L2 mkB) c s with
    | error e =>
      rw [hc] at h
      cases h
    | ok p =>
      obtain ⟨⟨⟩, s1⟩ := p
      rw [hc] at h
      exact (hA.install c s s1 hc).trans (foldInstall_belowR hA L s1 s2 h)

/-- R copy of `indArmH_below` with the marking resolve step. -/
theorem indArmH_belowR {L2 : Lim2} {mkB : EnvV → Bodies} (hA : ArmsBelowR L2 mkB)
    (hIR : (∀ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p : Ind.BlockShape),
        DKX (@Ind.checkBlockDeltaF2 RState (Arms.indCtxR (CWB L2 mkB) (KWB L2 mkB)) mode fe block p)) →
      ∀ (fe : EnvV) (block : List CInfoH) (nP : Nat),
        DKX (@Ind.checkIndDeltaF2 RState (Arms.indCtxR (CWB L2 mkB) (KWB L2 mkB)) fe block nP))
    (hCB : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p : Ind.BlockShape),
      DKX (@Ind.checkBlockDeltaF2 RState (Arms.indCtxR (CWB L2 mkB) (KWB L2 mkB)) mode fe block p))
    {b : List CInfoH} {nP : Nat} {σ σ' : DS (CWB L2 mkB)} (h : indArmHRF2 (CWB L2 mkB) (KWB L2 mkB) b nP σ = .ok ((), σ')) :
    ExtTop σ.core.store σ'.core.store := by
  unfold indArmHRF2 at h
  split at h
  next => cases h
  next L Q c' hc =>
    dsimp only at h
    split at h
    next => cases h
    next σ₂ h2 =>
      cases h
      have e1 : ExtTop σ.core.store c'.store := hIR hCB _ _ _ σ.core _ c' hc
      exact e1.trans (foldInstall_belowR hA L _ σ₂ h2)

/-- R copy of `kind_below` with the marking resolve step. -/
theorem kind_belowR {L2 : Lim2} {mkB : EnvV → Bodies} (hA : ArmsBelowR L2 mkB)
    (hIR : (∀ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p : Ind.BlockShape),
        DKX (@Ind.checkBlockDeltaF2 RState (Arms.indCtxR (CWB L2 mkB) (KWB L2 mkB)) mode fe block p)) →
      ∀ (fe : EnvV) (block : List CInfoH) (nP : Nat),
        DKX (@Ind.checkIndDeltaF2 RState (Arms.indCtxR (CWB L2 mkB) (KWB L2 mkB)) fe block nP))
    (hCB : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p : Ind.BlockShape),
      DKX (@Ind.checkBlockDeltaF2 RState (Arms.indCtxR (CWB L2 mkB) (KWB L2 mkB)) mode fe block p))
    {r : DeclH} {σ σ' : DS (CWB L2 mkB)}
    (h : (kindPartsHRF2 (CWB L2 mkB) (KWB L2 mkB) (indArmHRF2 (CWB L2 mkB) (KWB L2 mkB))).kind r σ = .ok ((), σ')) :
    ExtTop σ.core.store σ'.core.store := by
  unfold KindParts.kind at h
  split at h <;> (simp only [kindPartsHRF2] at h; split at h) <;>
    first
      | (cases h; done)
      | exact hA.defn _ _ _ _ _ h
      | exact hA.thm _ _ _ _ h
      | exact hA.opq _ _ _ _ h
      | exact hA.ax _ _ _ h
      | exact hA.quot _ _ _ _ h
      | exact indArmH_belowR hA hIR hCB h

/-- R copy of `declStep_theParts_below` with the marking resolve step. -/
theorem declStep_theParts_belowR {L2 : Lim2} {mkB : EnvV → Bodies} (hA : ArmsBelowR L2 mkB)
    (hIR : (∀ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p : Ind.BlockShape),
        DKX (@Ind.checkBlockDeltaF2 RState (Arms.indCtxR (CWB L2 mkB) (KWB L2 mkB)) mode fe block p)) →
      ∀ (fe : EnvV) (block : List CInfoH) (nP : Nat),
        DKX (@Ind.checkIndDeltaF2 RState (Arms.indCtxR (CWB L2 mkB) (KWB L2 mkB)) fe block nP))
    (hCB : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p : Ind.BlockShape),
      DKX (@Ind.checkBlockDeltaF2 RState (Arms.indCtxR (CWB L2 mkB) (KWB L2 mkB)) mode fe block p))
    {front : ByteArray → ByteArray → Except Exit (DS (CWB L2 mkB) × List DeclH)} {r : DeclH} {σ σ' : DS (CWB L2 mkB)}
    (h : declStep (thePartsRF2 (CWB L2 mkB) (KWB L2 mkB) (indArmHRF2 (CWB L2 mkB) (KWB L2 mkB)) front) r σ = .ok ((), σ')) :
    ExtTop σ.core.store σ'.core.store := by
  unfold declStep at h
  split at h
  next => cases h
  next σ1 h1 =>
    have e1 : ExtTop σ.core.store σ1.core.store := hA.gate _ _ _ _ r σ σ1 h1
    split at h
    next => cases h
    next σ2 h2 =>
      have e2 : ExtTop σ.core.store σ2.core.store := e1.trans (kind_belowR hA hIR hCB h2)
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

/-- R copy of `declStep_below_stOK_of` with the marking resolve step. -/
theorem declStep_below_stOK_ofR {L2 : Lim2} {mkB : EnvV → Bodies} (hA : ArmsBelowR L2 mkB)
    (hIR : (∀ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p : Ind.BlockShape),
        DKX (@Ind.checkBlockDeltaF2 RState (Arms.indCtxR (CWB L2 mkB) (KWB L2 mkB)) mode fe block p)) →
      ∀ (fe : EnvV) (block : List CInfoH) (nP : Nat),
        DKX (@Ind.checkIndDeltaF2 RState (Arms.indCtxR (CWB L2 mkB) (KWB L2 mkB)) fe block nP))
    (hCB : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p : Ind.BlockShape),
      DKX (@Ind.checkBlockDeltaF2 RState (Arms.indCtxR (CWB L2 mkB) (KWB L2 mkB)) mode fe block p))
    {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
    {preB : ByteArray} {r : (chkBR L2 mkB rd room cap preB).Rec}
    {s s' : DS (CWB L2 mkB)} (hok : StOK s.core.store)
    (h : ConLecheX86.Model.declStep (chkBR L2 mkB rd room cap preB) r s = .ok ((), s')) :
    StOK s'.core.store ∧ (∀ g : Handle, g < s.core.store.top → s'.core.store.nodes[g]? = s.core.store.nodes[g]?) ∧
      s.core.store.top ≤ s'.core.store.top := by
  have hx : ExtTop s.core.store s'.core.store := declStep_theParts_belowR hA hIR hCB h
  exact ⟨(hx hok).1, (hx hok).2.2, (hx hok).2.1.top⟩

/-- R copy of `declStep_below_stOK_cb` with the marking resolve step. -/
theorem declStep_below_stOK_cbR {L2 : Lim2} {mkB : EnvV → Bodies} (hA : ArmsBelowR L2 mkB)
    (hIR : (∀ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p : Ind.BlockShape),
        DKX (@Ind.checkBlockDeltaF2 RState (Arms.indCtxR (CWB L2 mkB) (KWB L2 mkB)) mode fe block p)) →
      ∀ (fe : EnvV) (block : List CInfoH) (nP : Nat),
        DKX (@Ind.checkIndDeltaF2 RState (Arms.indCtxR (CWB L2 mkB) (KWB L2 mkB)) fe block nP))
    (hCB : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p : Ind.BlockShape),
      DKX (@Ind.checkBlockDeltaF2 RState (Arms.indCtxR (CWB L2 mkB) (KWB L2 mkB)) mode fe block p))
    {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
    {preB : ByteArray} {r : (chkBR L2 mkB rd room cap preB).Rec}
    {s s' : DS (CWB L2 mkB)} (hok : StOK s.core.store)
    (h : ConLecheX86.Model.declStep (chkBR L2 mkB rd room cap preB) r s = .ok ((), s')) :
    StOK s'.core.store ∧ (∀ g : Handle, g < s.core.store.top → s'.core.store.nodes[g]? = s.core.store.nodes[g]?) ∧
      s.core.store.top ≤ s'.core.store.top :=
  declStep_below_stOK_ofR hA hIR hCB hok h

end ConLecheX86.F2.Compose.BelowTop.DeclStep
