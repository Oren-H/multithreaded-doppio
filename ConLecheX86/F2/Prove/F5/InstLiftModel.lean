import ConLecheX86.Prove.F5.InstLiftModel
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Prove.F5.InstLift
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5 ConLecheX86.Prove.F5.InstLift

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.F2.Prove.Walk
open ConLecheX86.Prove.Walk (hdrD_ext hsOf isSomeN_ext isSome_ext lbrCut_ext_view opt2_isSome_left opt3_isSome_all viewE_of_nodeE view_of_isSome)

/-! ## The memo-free walk on stores -/

def lwTop (amount : Nat) (e : Handle) (c : Nat) (st : Store) : Option (Handle × Store) :=
  if amount = 0 then some (e, st)
  else if lbrCut st e c then some (e, st)
  else if c < satLbr then lw amount e c st
  else none

mutual

/-- `enter` of the memo-free instantiateLift walk: the header cutoff, else the walk. -/
def ilwE (vs : Array Handle) (x : Handle) (c : Nat) (st : Store) : Option (Handle × Store) :=
  if lbrCut st x c then some (x, st) else ilw vs x c st
termination_by (x, 1)

/-- The memo-free instantiateLift walk on a node past the cutoff: `instLiftGo` with no memo, on stores; the
`bvar` arm's value lift is the memo-free top-level lift `lwTop c vs[j - c] 0`. -/
def ilw (vs : Array Handle) (h : Handle) (c : Nat) (st : Store) : Option (Handle × Store) :=
  match st.viewE? h with
  | none => none
  | some (.bvar j) =>
    if j < c then some (h, st)
    else if hj : j - c < vs.size then lwTop c vs[j - c] 0 st
    else st.internE2 (.bvar (j - vs.size))
  | some (.fvar ..) | some (.sort _) | some (.const ..) | some (.natLit _) | some (.strLit _) =>
    some (h, st)
  | some (.app f a) =>
    if hf : f < h then if ha : a < h then
        match ilwE vs f c st with
        | none => none
        | some (f', st) =>
        match ilwE vs a c st with
        | none => none
        | some (a', st) => st.internE2 (.app f' a')
    else none else none
  | some (.lam ty b) =>
    if ht : ty < h then if hb : b < h then
        match ilwE vs ty c st with
        | none => none
        | some (ty', st) =>
        match (if c < satLbr then ilwE vs b (c + 1) st else some (b, st)) with
        | none => none
        | some (b', st) => st.internE2 (.lam ty' b')
    else none else none
  | some (.forallE ty b) =>
    if ht : ty < h then if hb : b < h then
        match ilwE vs ty c st with
        | none => none
        | some (ty', st) =>
        match (if c < satLbr then ilwE vs b (c + 1) st else some (b, st)) with
        | none => none
        | some (b', st) => st.internE2 (.forallE ty' b')
    else none else none
  | some (.letE ty x b) =>
    if ht : ty < h then if hx : x < h then if hb : b < h then
        match ilwE vs ty c st with
        | none => none
        | some (ty', st) =>
        match ilwE vs x c st with
        | none => none
        | some (x', st) =>
        match (if c < satLbr then ilwE vs b (c + 1) st else some (b, st)) with
        | none => none
        | some (b', st) => st.internE2 (.letE ty' x' b')
    else none else none else none
  | some (.proj sn i e) =>
    if he : e < h then
        match ilwE vs e c st with
        | none => none
        | some (e', st) => st.internE2 (.proj sn i e')
    else none
termination_by (h, 0)

end

/-- The memo-free top-level walk: `instLiftW`'s cutoff and cursor bound, then `ilw`. -/
def ilwTop (vs : Array Handle) (e : Handle) (d : Nat) (st : Store) : Option (Handle × Store) :=
  if lbrCut st e d then some (e, st)
  else if d < satLbr then ilw vs e d st
  else none

/-- A memo entry `(h, c) ↦ r` is STABLE at `st`: the memo-free walk from `st` returns `r` and leaves `st` as it
is. -/
def IStable (vs : Array Handle) (st : Store) (h : Handle) (c : Nat) (r : Handle) : Prop :=
  ilw vs h c st = some (r, st)

/-- Every entry of a walk state's memo is stable at its store. -/
def IMValid (vs : Array Handle) (s : WS) : Prop :=
  ∀ h c r, s.memo[(h, c)]? = some r → IStable vs s.st h c r

/-! ## The value lift `lwTop` -/

/-- **`liftLBW` with any memo policy is the memo-free top-level lift**. -/
theorem liftLBW_eq_lwTop (p : MemoPolicy) {st : Store} (hwf : st.WF) {e : Handle} (hd : (st.decodeE e).isSome)
    (amount c : Nat) : liftLBWF2 p st amount e c = lwTop amount e c st :=
  liftLBW_eq_lw p hwf hd amount c

theorem lwTop_grows {amount : Nat} {e : Handle} {c : Nat} {st : Store} {r : Handle} {st1 : Store}
    (hwf : st.WF) (hd : (st.decodeE e).isSome) (hrun : lwTop amount e c st = some (r, st1)) :
    GrowsTo st r st1 := by
  unfold lwTop at hrun
  split at hrun
  · cases hrun; exact GrowsTo.refl hwf hd
  split at hrun
  · cases hrun; exact GrowsTo.refl hwf hd
  split at hrun
  · exact lw_grows amount e c st r st1 hwf hd hrun
  · cases hrun

theorem lwTop_rewalk {amount : Nat} {e : Handle} {c : Nat} {st : Store} {r : Handle} {st1 : Store}
    (hwf : st.WF) (hd : (st.decodeE e).isSome) (hrun : lwTop amount e c st = some (r, st1))
    {st2 : Store} (hx2 : Ext st1 st2) (hwf2 : st2.WF) : lwTop amount e c st2 = some (r, st2) := by
  obtain ⟨v, hv⟩ := view_of_isSome hd
  unfold lwTop at hrun ⊢
  by_cases h0 : amount = 0
  · rw [if_pos h0] at hrun ⊢; cases hrun; rfl
  rw [if_neg h0] at hrun ⊢
  by_cases h1 : lbrCut st e c = true
  · rw [if_pos h1] at hrun; cases hrun; rw [lbrCut_ext_view hx2 hv, if_pos h1]
  · rw [if_neg h1] at hrun
    by_cases h2 : c < satLbr
    · rw [if_pos h2] at hrun
      have hg := lw_grows amount e c st r st1 hwf hd hrun
      rw [lbrCut_ext_view (hg.2.1.trans hx2) hv, if_neg h1, if_pos h2]
      exact lw_rewalk amount e c st r st1 hwf hd hrun st2 hx2 hwf2
    · rw [if_neg h2] at hrun; cases hrun

/-! ## `ilw` keeps `WF`, grows the store, and its result decodes -/

theorem ilw_grows (vs : Array Handle) : ∀ (h : Handle) (c : Nat) (st : Store) (r : Handle) (st1 : Store),
    st.WF → VsOK st vs → (st.decodeE h).isSome → ilw vs h c st = some (r, st1) → GrowsTo st r st1 := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → ∀ (c : Nat) (st : Store) (r : Handle) (st1 : Store),
      st.WF → VsOK st vs → (st.decodeE x).isSome → ilwE vs x c st = some (r, st1) → GrowsTo st r st1 := by
    intro x hx c st r st1 hwf hvs hd hrun
    rw [ilwE] at hrun
    split at hrun
    · cases hrun; exact GrowsTo.refl hwf hd
    · exact ih x hx c st r st1 hwf hvs hd hrun
  have hbody : ∀ x, x < h → ∀ (c : Nat) (st : Store) (r : Handle) (st1 : Store), st.WF → VsOK st vs →
      (st.decodeE x).isSome → (if c < satLbr then ilwE vs x (c + 1) st else some (x, st)) = some (r, st1) →
      GrowsTo st r st1 := by
    intro x hx c st r st1 hwf hvs hd hrun
    split at hrun
    · exact henter x hx (c + 1) st r st1 hwf hvs hd hrun
    · cases hrun; exact GrowsTo.refl hwf hd
  intro c st r st1 hwf hvs hd hrun
  obtain ⟨v, hv⟩ := view_of_isSome hd
  rw [ilw, hv] at hrun
  cases v with
  | bvar j =>
    simp only at hrun
    by_cases hjc : j < c
    · rw [if_pos hjc] at hrun; cases hrun; exact GrowsTo.refl hwf hd
    · rw [if_neg hjc] at hrun
      by_cases hj : j - c < vs.size
      · rw [dif_pos hj] at hrun; exact lwTop_grows hwf (hvs _ hj) hrun
      · rw [dif_neg hj] at hrun; exact GrowsTo.intern hwf hrun trivial
  | fvar _ _ => cases hrun; exact GrowsTo.refl hwf hd
  | sort _ => cases hrun; exact GrowsTo.refl hwf hd
  | const _ _ => cases hrun; exact GrowsTo.refl hwf hd
  | natLit _ => cases hrun; exact GrowsTo.refl hwf hd
  | strLit _ => cases hrun; exact GrowsTo.refl hwf hd
  | app f a =>
    obtain ⟨kf, ka⟩ := kids_app hwf hv
    simp only at hrun
    split at hrun
    · rename_i hf
      split at hrun
      · rename_i ha
        cases h1 : ilwE vs f c st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨f', st₁⟩ := p1
          rw [h1] at hrun
          simp only at hrun
          obtain ⟨w1, x1, d1⟩ := henter f hf c st f' st₁ hwf hvs kf h1
          cases h2 : ilwE vs a c st₁ with
          | none => rw [h2] at hrun; cases hrun
          | some p2 =>
            obtain ⟨a', st₂⟩ := p2
            rw [h2] at hrun
            simp only at hrun
            obtain ⟨w2, x2, d2⟩ := henter a ha c st₁ a' st₂ w1 (hvs.mono x1) (isSome_ext x1 ka) h2
            obtain ⟨w3, x3, d3⟩ := GrowsTo.intern w2 hrun ⟨isSome_ext x2 d1, d2⟩
            exact ⟨w3, (x1.trans x2).trans x3, d3⟩
      · cases hrun
    · cases hrun
  | lam t b =>
    obtain ⟨kt, kb⟩ := kids_lam hwf hv
    simp only at hrun
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hb
        cases h1 : ilwE vs t c st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨t', st₁⟩ := p1
          rw [h1] at hrun
          simp only at hrun
          obtain ⟨w1, x1, d1⟩ := henter t ht c st t' st₁ hwf hvs kt h1
          cases h2 : (if c < satLbr then ilwE vs b (c + 1) st₁ else some (b, st₁)) with
          | none => rw [h2] at hrun; cases hrun
          | some p2 =>
            obtain ⟨b', st₂⟩ := p2
            rw [h2] at hrun
            simp only at hrun
            obtain ⟨w2, x2, d2⟩ := hbody b hb c st₁ b' st₂ w1 (hvs.mono x1) (isSome_ext x1 kb) h2
            obtain ⟨w3, x3, d3⟩ := GrowsTo.intern w2 hrun ⟨isSome_ext x2 d1, d2⟩
            exact ⟨w3, (x1.trans x2).trans x3, d3⟩
      · cases hrun
    · cases hrun
  | forallE t b =>
    obtain ⟨kt, kb⟩ := kids_forallE hwf hv
    simp only at hrun
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hb
        cases h1 : ilwE vs t c st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨t', st₁⟩ := p1
          rw [h1] at hrun
          simp only at hrun
          obtain ⟨w1, x1, d1⟩ := henter t ht c st t' st₁ hwf hvs kt h1
          cases h2 : (if c < satLbr then ilwE vs b (c + 1) st₁ else some (b, st₁)) with
          | none => rw [h2] at hrun; cases hrun
          | some p2 =>
            obtain ⟨b', st₂⟩ := p2
            rw [h2] at hrun
            simp only at hrun
            obtain ⟨w2, x2, d2⟩ := hbody b hb c st₁ b' st₂ w1 (hvs.mono x1) (isSome_ext x1 kb) h2
            obtain ⟨w3, x3, d3⟩ := GrowsTo.intern w2 hrun ⟨isSome_ext x2 d1, d2⟩
            exact ⟨w3, (x1.trans x2).trans x3, d3⟩
      · cases hrun
    · cases hrun
  | letE t x b =>
    obtain ⟨kt, kx, kb⟩ := kids_letE hwf hv
    simp only at hrun
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hx
        split at hrun
        · rename_i hb
          cases h1 : ilwE vs t c st with
          | none => rw [h1] at hrun; cases hrun
          | some p1 =>
            obtain ⟨t', st₁⟩ := p1
            rw [h1] at hrun
            simp only at hrun
            obtain ⟨w1, x1, d1⟩ := henter t ht c st t' st₁ hwf hvs kt h1
            cases h2 : ilwE vs x c st₁ with
            | none => rw [h2] at hrun; cases hrun
            | some p2 =>
              obtain ⟨x', st₂⟩ := p2
              rw [h2] at hrun
              simp only at hrun
              obtain ⟨w2, x2, d2⟩ := henter x hx c st₁ x' st₂ w1 (hvs.mono x1) (isSome_ext x1 kx) h2
              cases h3 : (if c < satLbr then ilwE vs b (c + 1) st₂ else some (b, st₂)) with
              | none => rw [h3] at hrun; cases hrun
              | some p3 =>
                obtain ⟨b', st₃⟩ := p3
                rw [h3] at hrun
                simp only at hrun
                obtain ⟨w3, x3, d3⟩ := hbody b hb c st₂ b' st₃ w2 (hvs.mono (x1.trans x2))
                  (isSome_ext (x1.trans x2) kb) h3
                obtain ⟨w4, x4, d4⟩ := GrowsTo.intern w3 hrun
                  ⟨isSome_ext (x2.trans x3) d1, isSome_ext x3 d2, d3⟩
                exact ⟨w4, ((x1.trans x2).trans x3).trans x4, d4⟩
        · cases hrun
      · cases hrun
    · cases hrun
  | proj sn i e =>
    obtain ⟨kn, ke⟩ := kids_proj hwf hv
    simp only at hrun
    split at hrun
    · rename_i he
      cases h1 : ilwE vs e c st with
      | none => rw [h1] at hrun; cases hrun
      | some p1 =>
        obtain ⟨e', st₁⟩ := p1
        rw [h1] at hrun
        simp only at hrun
        obtain ⟨w1, x1, d1⟩ := henter e he c st e' st₁ hwf hvs ke h1
        obtain ⟨w2, x2, d2⟩ := GrowsTo.intern w1 hrun ⟨isSomeN_ext x1 kn, d1⟩
        exact ⟨w2, x1.trans x2, d2⟩
    · cases hrun

/-- `ilwE` keeps `WF`, grows the store and its result decodes. -/
theorem ilwE_grows (vs : Array Handle) {x : Handle} {c : Nat} {st : Store} {r : Handle} {st1 : Store}
    (hwf : st.WF) (hvs : VsOK st vs) (hd : (st.decodeE x).isSome) (hrun : ilwE vs x c st = some (r, st1)) :
    GrowsTo st r st1 := by
  rw [ilwE] at hrun
  split at hrun
  · cases hrun; exact GrowsTo.refl hwf hd
  · exact ilw_grows vs x c st r st1 hwf hvs hd hrun

/-- The step into a binder's body keeps `WF`, grows the store and its result decodes: through `ilwE` below `satLbr`, and
from there on the body is its own answer. -/
theorem ilwB_grows (vs : Array Handle) {x : Handle} {c : Nat} {st : Store} {r : Handle} {st1 : Store}
    (hwf : st.WF) (hvs : VsOK st vs) (hd : (st.decodeE x).isSome)
    (hrun : (if c < satLbr then ilwE vs x (c + 1) st else some (x, st)) = some (r, st1)) : GrowsTo st r st1 := by
  split at hrun
  · exact ilwE_grows vs hwf hvs hd hrun
  · cases hrun; exact GrowsTo.refl hwf hd

/-! ## The rewalk: a run that succeeded succeeds again, unchanged, on every larger store -/

theorem ilw_rewalk (vs : Array Handle) : ∀ (h : Handle) (c : Nat) (st : Store) (r : Handle) (st1 : Store),
    st.WF → VsOK st vs → (st.decodeE h).isSome → ilw vs h c st = some (r, st1) →
    ∀ st2 : Store, Ext st1 st2 → st2.WF → ilw vs h c st2 = some (r, st2) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → ∀ (c : Nat) (st : Store) (r : Handle) (st1 : Store),
      st.WF → VsOK st vs → (st.decodeE x).isSome → ilwE vs x c st = some (r, st1) →
      ∀ st2 : Store, Ext st1 st2 → st2.WF → ilwE vs x c st2 = some (r, st2) := by
    intro x hx c st r st1 hwf hvs hd hrun st2 hx2 hwf2
    obtain ⟨v, hv⟩ := view_of_isSome hd
    rw [ilwE] at hrun ⊢
    split at hrun
    · rename_i hcut
      cases hrun
      rw [lbrCut_ext_view hx2 hv, if_pos hcut]
    · rename_i hcut
      have hg := ilw_grows vs x c st r st1 hwf hvs hd hrun
      rw [lbrCut_ext_view (hg.2.1.trans hx2) hv, if_neg hcut]
      exact ih x hx c st r st1 hwf hvs hd hrun st2 hx2 hwf2
  have hbody : ∀ x, x < h → ∀ (c : Nat) (st : Store) (r : Handle) (st1 : Store), st.WF → VsOK st vs →
      (st.decodeE x).isSome → (if c < satLbr then ilwE vs x (c + 1) st else some (x, st)) = some (r, st1) →
      ∀ st2 : Store, Ext st1 st2 → st2.WF →
      (if c < satLbr then ilwE vs x (c + 1) st2 else some (x, st2)) = some (r, st2) := by
    intro x hx c st r st1 hwf hvs hd hrun st2 hx2 hwf2
    by_cases hc : c < satLbr
    · rw [if_pos hc] at hrun ⊢; exact henter x hx (c + 1) st r st1 hwf hvs hd hrun st2 hx2 hwf2
    · rw [if_neg hc] at hrun ⊢; cases hrun; rfl
  intro c st r st1 hwf hvs hd hrun st2 hx2 hwf2
  have hg := ilw_grows vs h c st r st1 hwf hvs hd hrun
  have hx02 : Ext st st2 := hg.2.1.trans hx2
  obtain ⟨v, hv⟩ := view_of_isSome hd
  have hv2 := hx02.viewE? hv
  rw [ilw, hv] at hrun
  rw [ilw, hv2]
  cases v with
  | bvar j =>
    simp only at hrun ⊢
    by_cases hjc : j < c
    · rw [if_pos hjc] at hrun; cases hrun; rw [if_pos hjc]
    · rw [if_neg hjc] at hrun ⊢
      by_cases hj : j - c < vs.size
      · rw [dif_pos hj] at hrun ⊢; exact lwTop_rewalk hwf (hvs _ hj) hrun hx2 hwf2
      · rw [dif_neg hj] at hrun ⊢; exact internE_found hwf2 hx2 (internE_node hwf hrun)
  | fvar _ _ => cases hrun; rfl
  | sort _ => cases hrun; rfl
  | const _ _ => cases hrun; rfl
  | natLit _ => cases hrun; rfl
  | strLit _ => cases hrun; rfl
  | app f a =>
    obtain ⟨kf, ka⟩ := kids_app hwf hv
    simp only at hrun ⊢
    split at hrun
    · rename_i hf
      split at hrun
      · rename_i ha
        rw [dif_pos hf, dif_pos ha]
        cases h1 : ilwE vs f c st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨f', st₁⟩ := p1
          rw [h1] at hrun
          simp only at hrun
          have g1 := ilwE_grows vs hwf hvs kf h1
          cases h2 : ilwE vs a c st₁ with
          | none => rw [h2] at hrun; cases hrun
          | some p2 =>
            obtain ⟨a', st₂⟩ := p2
            rw [h2] at hrun
            simp only at hrun
            have g2 := ilwE_grows vs g1.1 (hvs.mono g1.2.1) (isSome_ext g1.2.1 ka) h2
            have x3 := internE_ext g2.1 hrun
            rw [henter f hf c st f' st₁ hwf hvs kf h1 st2 ((g2.2.1.trans x3).trans hx2) hwf2]
            simp only
            rw [henter a ha c st₁ a' st₂ g1.1 (hvs.mono g1.2.1) (isSome_ext g1.2.1 ka) h2 st2
              (x3.trans hx2) hwf2]
            simp only
            exact internE_found hwf2 hx2 (internE_node g2.1 hrun)
      · cases hrun
    · cases hrun
  | lam t b =>
    obtain ⟨kt, kb⟩ := kids_lam hwf hv
    simp only at hrun ⊢
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hb
        rw [dif_pos ht, dif_pos hb]
        cases h1 : ilwE vs t c st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨t', st₁⟩ := p1
          rw [h1] at hrun
          simp only at hrun
          have g1 := ilwE_grows vs hwf hvs kt h1
          cases h2 : (if c < satLbr then ilwE vs b (c + 1) st₁ else some (b, st₁)) with
          | none => rw [h2] at hrun; cases hrun
          | some p2 =>
            obtain ⟨b', st₂⟩ := p2
            rw [h2] at hrun
            simp only at hrun
            have g2 := ilwB_grows vs g1.1 (hvs.mono g1.2.1) (isSome_ext g1.2.1 kb) h2
            have x3 := internE_ext g2.1 hrun
            rw [henter t ht c st t' st₁ hwf hvs kt h1 st2 ((g2.2.1.trans x3).trans hx2) hwf2]
            simp only
            rw [hbody b hb c st₁ b' st₂ g1.1 (hvs.mono g1.2.1) (isSome_ext g1.2.1 kb) h2 st2
              (x3.trans hx2) hwf2]
            simp only
            exact internE_found hwf2 hx2 (internE_node g2.1 hrun)
      · cases hrun
    · cases hrun
  | forallE t b =>
    obtain ⟨kt, kb⟩ := kids_forallE hwf hv
    simp only at hrun ⊢
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hb
        rw [dif_pos ht, dif_pos hb]
        cases h1 : ilwE vs t c st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨t', st₁⟩ := p1
          rw [h1] at hrun
          simp only at hrun
          have g1 := ilwE_grows vs hwf hvs kt h1
          cases h2 : (if c < satLbr then ilwE vs b (c + 1) st₁ else some (b, st₁)) with
          | none => rw [h2] at hrun; cases hrun
          | some p2 =>
            obtain ⟨b', st₂⟩ := p2
            rw [h2] at hrun
            simp only at hrun
            have g2 := ilwB_grows vs g1.1 (hvs.mono g1.2.1) (isSome_ext g1.2.1 kb) h2
            have x3 := internE_ext g2.1 hrun
            rw [henter t ht c st t' st₁ hwf hvs kt h1 st2 ((g2.2.1.trans x3).trans hx2) hwf2]
            simp only
            rw [hbody b hb c st₁ b' st₂ g1.1 (hvs.mono g1.2.1) (isSome_ext g1.2.1 kb) h2 st2
              (x3.trans hx2) hwf2]
            simp only
            exact internE_found hwf2 hx2 (internE_node g2.1 hrun)
      · cases hrun
    · cases hrun
  | letE t x b =>
    obtain ⟨kt, kx, kb⟩ := kids_letE hwf hv
    simp only at hrun ⊢
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hx
        split at hrun
        · rename_i hb
          rw [dif_pos ht, dif_pos hx, dif_pos hb]
          cases h1 : ilwE vs t c st with
          | none => rw [h1] at hrun; cases hrun
          | some p1 =>
            obtain ⟨t', st₁⟩ := p1
            rw [h1] at hrun
            simp only at hrun
            have g1 := ilwE_grows vs hwf hvs kt h1
            cases h2 : ilwE vs x c st₁ with
            | none => rw [h2] at hrun; cases hrun
            | some p2 =>
              obtain ⟨x', st₂⟩ := p2
              rw [h2] at hrun
              simp only at hrun
              have g2 := ilwE_grows vs g1.1 (hvs.mono g1.2.1) (isSome_ext g1.2.1 kx) h2
              cases h3 : (if c < satLbr then ilwE vs b (c + 1) st₂ else some (b, st₂)) with
              | none => rw [h3] at hrun; cases hrun
              | some p3 =>
                obtain ⟨b', st₃⟩ := p3
                rw [h3] at hrun
                simp only at hrun
                have g3 := ilwB_grows vs g2.1 (hvs.mono (g1.2.1.trans g2.2.1))
                  (isSome_ext (g1.2.1.trans g2.2.1) kb) h3
                have x4 := internE_ext g3.1 hrun
                rw [henter t ht c st t' st₁ hwf hvs kt h1 st2
                  (((g2.2.1.trans g3.2.1).trans x4).trans hx2) hwf2]
                simp only
                rw [henter x hx c st₁ x' st₂ g1.1 (hvs.mono g1.2.1) (isSome_ext g1.2.1 kx) h2 st2
                  ((g3.2.1.trans x4).trans hx2) hwf2]
                simp only
                rw [hbody b hb c st₂ b' st₃ g2.1 (hvs.mono (g1.2.1.trans g2.2.1))
                  (isSome_ext (g1.2.1.trans g2.2.1) kb) h3 st2 (x4.trans hx2) hwf2]
                simp only
                exact internE_found hwf2 hx2 (internE_node g3.1 hrun)
        · cases hrun
      · cases hrun
    · cases hrun
  | proj sn i e =>
    obtain ⟨kn, ke⟩ := kids_proj hwf hv
    simp only at hrun ⊢
    split at hrun
    · rename_i he
      rw [dif_pos he]
      cases h1 : ilwE vs e c st with
      | none => rw [h1] at hrun; cases hrun
      | some p1 =>
        obtain ⟨e', st₁⟩ := p1
        rw [h1] at hrun
        simp only at hrun
        have g1 := ilwE_grows vs hwf hvs ke h1
        have x2 := internE_ext g1.1 hrun
        rw [henter e he c st e' st₁ hwf hvs ke h1 st2 (x2.trans hx2) hwf2]
        simp only
        exact internE_found hwf2 hx2 (internE_node g1.1 hrun)
    · cases hrun

/-- A run's own result is stable at its own store, and at every larger well-formed store. -/
theorem IStable.of_run {vs : Array Handle} {h : Handle} {c : Nat} {st : Store} {r : Handle} {st1 : Store}
    (hwf : st.WF) (hvs : VsOK st vs) (hd : (st.decodeE h).isSome) (hrun : ilw vs h c st = some (r, st1))
    {st2 : Store} (hx : Ext st1 st2) (hwf2 : st2.WF) : IStable vs st2 h c r :=
  ilw_rewalk vs h c st r st1 hwf hvs hd hrun st2 hx hwf2

/-- A run that succeeded starts at a node. -/
theorem isSome_of_ilw {vs : Array Handle} {h : Handle} {c : Nat} {st : Store} {p : Handle × Store}
    (hwf : st.WF) (hrun : ilw vs h c st = some p) : (st.decodeE h).isSome := by
  cases hv : st.viewE? h with
  | none => rw [ilw, hv] at hrun; cases hrun
  | some v => exact decodeE_isSome_view hwf hv

/-- A stable entry stays stable as the store grows. -/
theorem IStable.mono {vs : Array Handle} {st : Store} {h : Handle} {c : Nat} {r : Handle}
    (hs : IStable vs st h c r) (hwf : st.WF) (hvs : VsOK st vs) {st2 : Store} (hx : Ext st st2)
    (hwf2 : st2.WF) : IStable vs st2 h c r :=
  IStable.of_run hwf hvs (isSome_of_ilw hwf hs) hs hx hwf2

theorem IMValid.mono {vs : Array Handle} {s : WS} (hm : IMValid vs s) (hwf : s.st.WF) (hvs : VsOK s.st vs)
    {st2 : Store} (hx : Ext s.st st2) (hwf2 : st2.WF) : IMValid vs { s with st := st2 } :=
  fun h c r he => (hm h c r he).mono hwf hvs hx hwf2

theorem IMValid.empty (vs : Array Handle) (st : Store) : IMValid vs { st := st } := by
  intro h c r he; simp at he

/-! ## The policy: `instLiftGo p` with a stable memo gives `ilw`'s handle and store -/

/-- The step `o` gives `ilw`'s answer `l`, and its memo stays stable. -/
def IPolOK (vs : Array Handle) (o : Option (Handle × WS)) (l : Option (Handle × Store)) : Prop :=
  hsOf o = l ∧ ∀ r s', o = some (r, s') → IMValid vs s'

theorem IPolOK.none_iff {vs : Array Handle} {o : Option (Handle × WS)} {l : Option (Handle × Store)}
    (h : IPolOK vs o l) : o = none → l = none := by
  intro ho; rw [← h.1, ho]; rfl

theorem IPolOK.some_eq {vs : Array Handle} {o : Option (Handle × WS)} {l : Option (Handle × Store)}
    (h : IPolOK vs o l) {r : Handle} {s' : WS} (ho : o = some (r, s')) :
    l = some (r, s'.st) ∧ IMValid vs s' :=
  ⟨by rw [← h.1, ho]; rfl, h.2 r s' ho⟩

/-- The intern at the end of a descent. -/
theorem ipol_intern {vs : Array Handle} {s : WS} {v : NodeE} (hv : (Node.e v).chunk2 = false) (hm : IMValid vs s)
    (hwf : s.st.WF) (hvs : VsOK s.st vs) (hfin : ∀ r st', s.st.internE2 v = some (r, st') → st'.WF) :
    IPolOK vs (s.internF2 v) (s.st.internE2 v) := by
  cases hi : s.internF2 v with
  | none => exact ⟨by rw [← internEC2_walk hv, WS.intern_none hi]; rfl, fun _ _ h => nomatch h⟩
  | some p =>
    obtain ⟨r, s'⟩ := p
    obtain ⟨st', hst, rfl⟩ := WS.intern_eqE2 hv hi
    refine ⟨by rw [hst]; rfl, fun r' s'' h => ?_⟩
    cases h
    exact hm.mono hwf hvs (internE_ext hwf hst) (hfin r st' hst)

/-- The memo step: a hit is stable, a miss records a stable entry. -/
theorem iwithMemo_pol {p : MemoPolicy} {vs : Array Handle} {h : Handle} {c : Nat} {s : WS}
    {body : WS → Option (Handle × WS)} (hwf : s.st.WF) (hvs : VsOK s.st vs) (hd : (s.st.decodeE h).isSome)
    (hm : IMValid vs s) (hb : IPolOK vs (body s) (ilw vs h c s.st)) :
    IPolOK vs (withMemo p h c s body) (ilw vs h c s.st) := by
  unfold withMemo
  split
  · cases hmem : s.memo[(h, c)]? with
    | some r =>
      simp only
      exact ⟨by rw [hm h c r hmem]; rfl, fun r' s' he => by cases he; exact hm⟩
    | none =>
      simp only
      cases hbody : body s with
      | none => exact ⟨by rw [← hb.1, hbody], fun _ _ he => nomatch he⟩
      | some q =>
        obtain ⟨r, s'⟩ := q
        simp only
        obtain ⟨hl, hm'⟩ := hb.some_eq hbody
        refine ⟨by rw [hl]; rfl, fun r' s'' he => ?_⟩
        cases he
        have hg := ilw_grows vs h c s.st r s'.st hwf hvs hd hl
        intro k c' r' hk
        simp only [WS.record, Std.HashMap.getElem?_insert] at hk ⊢
        split at hk
        · rename_i heq
          simp only [beq_iff_eq, Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          cases hk
          exact IStable.of_run hwf hvs hd hl (Ext.refl _) hg.1
        · exact hm' k c' r' hk
  · exact hb

/-- **The policy lemma**: for EVERY memo policy `p` and every walk state whose memo entries are stable,
`instLiftGo p` gives the memo-free walk's handle and store, and leaves a memo whose entries are stable. -/
theorem instLiftGo_policy (p : MemoPolicy) (vs : Array Handle) : ∀ (h : Handle) (c : Nat) (s : WS),
    s.st.WF → VsOK s.st vs → (s.st.decodeE h).isSome → IMValid vs s →
    IPolOK vs (instLiftGoF2 p vs h c s) (ilw vs h c s.st) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → ∀ (c : Nat) (s : WS), s.st.WF → VsOK s.st vs → (s.st.decodeE x).isSome →
      IMValid vs s → IPolOK vs (instLiftEnterF2 p vs x c s) (ilwE vs x c s.st) := by
    intro x hx c s hwf hvs hd hm
    rw [instLiftEnterF2, ilwE]
    split
    · exact ⟨rfl, fun r s' he => by cases he; exact hm⟩
    · exact ih x hx c s hwf hvs hd hm
  have hbody : ∀ x, x < h → ∀ (c : Nat) (s : WS), s.st.WF → VsOK s.st vs → (s.st.decodeE x).isSome →
      IMValid vs s → IPolOK vs (if c < satLbr then instLiftEnterF2 p vs x (c + 1) s else some (x, s))
        (if c < satLbr then ilwE vs x (c + 1) s.st else some (x, s.st)) := by
    intro x hx c s hwf hvs hd hm
    split
    · exact henter x hx (c + 1) s hwf hvs hd hm
    · exact ⟨rfl, fun r s' he => by cases he; exact hm⟩
  intro c s hwf hvs hd hm
  obtain ⟨v, hv⟩ := view_of_isSome hd
  have leaf : IPolOK vs (some (h, s)) (some (h, s.st)) := ⟨rfl, fun r s' he => by cases he; exact hm⟩
  have nn : IPolOK vs none none := ⟨rfl, fun _ _ he => nomatch he⟩
  rw [instLiftGoF2, hv]
  cases v with
  | bvar j =>
    rw [ilw, hv]
    simp only
    by_cases hjc : j < c
    · rw [if_pos hjc, if_pos hjc]; exact leaf
    · rw [if_neg hjc, if_neg hjc]
      by_cases hj : j - c < vs.size
      · rw [dif_pos hj, dif_pos hj, liftLBW_eq_lwTop p hwf (hvs _ hj)]
        cases hl : lwTop c vs[j - c] 0 s.st with
        | none => exact nn
        | some q =>
          obtain ⟨r, st'⟩ := q
          have hg := lwTop_grows hwf (hvs _ hj) hl
          exact ⟨rfl, fun r' s' he => by cases he; exact hm.mono hwf hvs hg.2.1 hg.1⟩
      · rw [dif_neg hj, dif_neg hj]
        exact ipol_intern rfl hm hwf hvs (fun r st' hi => (GrowsTo.intern hwf hi trivial).1)
  | fvar _ _ => rw [ilw, hv]; exact leaf
  | sort _ => rw [ilw, hv]; exact leaf
  | const _ _ => rw [ilw, hv]; exact leaf
  | natLit _ => rw [ilw, hv]; exact leaf
  | strLit _ => rw [ilw, hv]; exact leaf
  | app f a =>
    obtain ⟨kf, ka⟩ := kids_app hwf hv
    simp only
    by_cases hf : f < h
    · by_cases ha : a < h
      · rw [dif_pos hf, dif_pos ha]
        refine iwithMemo_pol hwf hvs hd hm ?_
        rw [ilw, hv]; simp only; rw [dif_pos hf, dif_pos ha]
        have e1 := henter f hf c s hwf hvs kf hm
        cases h1 : instLiftEnterF2 p vs f c s with
        | none => simp only; rw [e1.none_iff h1]; exact nn
        | some q1 =>
          obtain ⟨f', s1⟩ := q1
          obtain ⟨l12, m1⟩ := e1.some_eq h1
          simp only; rw [l12]; simp only
          have g1 := ilwE_grows vs hwf hvs kf l12
          have e2 := henter a ha c s1 g1.1 (hvs.mono g1.2.1) (isSome_ext g1.2.1 ka) m1
          cases h2 : instLiftEnterF2 p vs a c s1 with
          | none => simp only; rw [e2.none_iff h2]; exact nn
          | some q2 =>
            obtain ⟨a', s2⟩ := q2
            obtain ⟨l2, m2⟩ := e2.some_eq h2
            simp only; rw [l2]; simp only
            have g2 := ilwE_grows vs g1.1 (hvs.mono g1.2.1) (isSome_ext g1.2.1 ka) l2
            exact ipol_intern rfl m2 g2.1 (hvs.mono (g1.2.1.trans g2.2.1))
              (fun r st' hi => (GrowsTo.intern g2.1 hi ⟨isSome_ext g2.2.1 g1.2.2, g2.2.2⟩).1)
      · rw [dif_pos hf, dif_neg ha, ilw, hv]; simp only; rw [dif_pos hf, dif_neg ha]; exact nn
    · rw [dif_neg hf, ilw, hv]; simp only; rw [dif_neg hf]; exact nn
  | lam t b =>
    obtain ⟨kt, kb⟩ := kids_lam hwf hv
    simp only
    by_cases ht : t < h
    · by_cases hb : b < h
      · rw [dif_pos ht, dif_pos hb]
        refine iwithMemo_pol hwf hvs hd hm ?_
        rw [ilw, hv]; simp only; rw [dif_pos ht, dif_pos hb]
        have e1 := henter t ht c s hwf hvs kt hm
        cases h1 : instLiftEnterF2 p vs t c s with
        | none => simp only; rw [e1.none_iff h1]; exact nn
        | some q1 =>
          obtain ⟨t', s1⟩ := q1
          obtain ⟨l12, m1⟩ := e1.some_eq h1
          simp only; rw [l12]; simp only
          have g1 := ilwE_grows vs hwf hvs kt l12
          have e2 := hbody b hb c s1 g1.1 (hvs.mono g1.2.1) (isSome_ext g1.2.1 kb) m1
          cases h2 : (if c < satLbr then instLiftEnterF2 p vs b (c + 1) s1 else some (b, s1)) with
          | none => simp only; rw [e2.none_iff h2]; exact nn
          | some q2 =>
            obtain ⟨b', s2⟩ := q2
            obtain ⟨l2, m2⟩ := e2.some_eq h2
            simp only; rw [l2]; simp only
            have g2 := ilwB_grows vs g1.1 (hvs.mono g1.2.1) (isSome_ext g1.2.1 kb) l2
            exact ipol_intern rfl m2 g2.1 (hvs.mono (g1.2.1.trans g2.2.1))
              (fun r st' hi => (GrowsTo.intern g2.1 hi ⟨isSome_ext g2.2.1 g1.2.2, g2.2.2⟩).1)
      · rw [dif_pos ht, dif_neg hb, ilw, hv]; simp only; rw [dif_pos ht, dif_neg hb]; exact nn
    · rw [dif_neg ht, ilw, hv]; simp only; rw [dif_neg ht]; exact nn
  | forallE t b =>
    obtain ⟨kt, kb⟩ := kids_forallE hwf hv
    simp only
    by_cases ht : t < h
    · by_cases hb : b < h
      · rw [dif_pos ht, dif_pos hb]
        refine iwithMemo_pol hwf hvs hd hm ?_
        rw [ilw, hv]; simp only; rw [dif_pos ht, dif_pos hb]
        have e1 := henter t ht c s hwf hvs kt hm
        cases h1 : instLiftEnterF2 p vs t c s with
        | none => simp only; rw [e1.none_iff h1]; exact nn
        | some q1 =>
          obtain ⟨t', s1⟩ := q1
          obtain ⟨l12, m1⟩ := e1.some_eq h1
          simp only; rw [l12]; simp only
          have g1 := ilwE_grows vs hwf hvs kt l12
          have e2 := hbody b hb c s1 g1.1 (hvs.mono g1.2.1) (isSome_ext g1.2.1 kb) m1
          cases h2 : (if c < satLbr then instLiftEnterF2 p vs b (c + 1) s1 else some (b, s1)) with
          | none => simp only; rw [e2.none_iff h2]; exact nn
          | some q2 =>
            obtain ⟨b', s2⟩ := q2
            obtain ⟨l2, m2⟩ := e2.some_eq h2
            simp only; rw [l2]; simp only
            have g2 := ilwB_grows vs g1.1 (hvs.mono g1.2.1) (isSome_ext g1.2.1 kb) l2
            exact ipol_intern rfl m2 g2.1 (hvs.mono (g1.2.1.trans g2.2.1))
              (fun r st' hi => (GrowsTo.intern g2.1 hi ⟨isSome_ext g2.2.1 g1.2.2, g2.2.2⟩).1)
      · rw [dif_pos ht, dif_neg hb, ilw, hv]; simp only; rw [dif_pos ht, dif_neg hb]; exact nn
    · rw [dif_neg ht, ilw, hv]; simp only; rw [dif_neg ht]; exact nn
  | letE t x b =>
    obtain ⟨kt, kx, kb⟩ := kids_letE hwf hv
    simp only
    by_cases ht : t < h
    · by_cases hx : x < h
      · by_cases hb : b < h
        · rw [dif_pos ht, dif_pos hx, dif_pos hb]
          refine iwithMemo_pol hwf hvs hd hm ?_
          rw [ilw, hv]; simp only; rw [dif_pos ht, dif_pos hx, dif_pos hb]
          have e1 := henter t ht c s hwf hvs kt hm
          cases h1 : instLiftEnterF2 p vs t c s with
          | none => simp only; rw [e1.none_iff h1]; exact nn
          | some q1 =>
            obtain ⟨t', s1⟩ := q1
            obtain ⟨l12, m1⟩ := e1.some_eq h1
            simp only; rw [l12]; simp only
            have g1 := ilwE_grows vs hwf hvs kt l12
            have e2 := henter x hx c s1 g1.1 (hvs.mono g1.2.1) (isSome_ext g1.2.1 kx) m1
            cases h2 : instLiftEnterF2 p vs x c s1 with
            | none => simp only; rw [e2.none_iff h2]; exact nn
            | some q2 =>
              obtain ⟨x', s2⟩ := q2
              obtain ⟨l2, m2⟩ := e2.some_eq h2
              simp only; rw [l2]; simp only
              have g2 := ilwE_grows vs g1.1 (hvs.mono g1.2.1) (isSome_ext g1.2.1 kx) l2
              have e3 := hbody b hb c s2 g2.1 (hvs.mono (g1.2.1.trans g2.2.1))
                (isSome_ext (g1.2.1.trans g2.2.1) kb) m2
              cases h3 : (if c < satLbr then instLiftEnterF2 p vs b (c + 1) s2 else some (b, s2)) with
              | none => simp only; rw [e3.none_iff h3]; exact nn
              | some q3 =>
                obtain ⟨b', s3⟩ := q3
                obtain ⟨l3, m3⟩ := e3.some_eq h3
                simp only; rw [l3]; simp only
                have g3 := ilwB_grows vs g2.1 (hvs.mono (g1.2.1.trans g2.2.1))
                  (isSome_ext (g1.2.1.trans g2.2.1) kb) l3
                exact ipol_intern rfl m3 g3.1 (hvs.mono ((g1.2.1.trans g2.2.1).trans g3.2.1))
                  (fun r st' hi => (GrowsTo.intern g3.1 hi
                    ⟨isSome_ext (g2.2.1.trans g3.2.1) g1.2.2, isSome_ext g3.2.1 g2.2.2, g3.2.2⟩).1)
        · rw [dif_pos ht, dif_pos hx, dif_neg hb, ilw, hv]; simp only; rw [dif_pos ht, dif_pos hx, dif_neg hb]
          exact nn
      · rw [dif_pos ht, dif_neg hx, ilw, hv]; simp only; rw [dif_pos ht, dif_neg hx]; exact nn
    · rw [dif_neg ht, ilw, hv]; simp only; rw [dif_neg ht]; exact nn
  | proj sn i e =>
    obtain ⟨kn, ke⟩ := kids_proj hwf hv
    simp only
    by_cases he : e < h
    · rw [dif_pos he]
      refine iwithMemo_pol hwf hvs hd hm ?_
      rw [ilw, hv]; simp only; rw [dif_pos he]
      have e1 := henter e he c s hwf hvs ke hm
      cases h1 : instLiftEnterF2 p vs e c s with
      | none => simp only; rw [e1.none_iff h1]; exact nn
      | some q1 =>
        obtain ⟨e', s1⟩ := q1
        obtain ⟨l12, m1⟩ := e1.some_eq h1
        simp only; rw [l12]; simp only
        have g1 := ilwE_grows vs hwf hvs ke l12
        exact ipol_intern rfl m1 g1.1 (hvs.mono g1.2.1)
          (fun r st' hi => (GrowsTo.intern g1.1 hi ⟨isSomeN_ext g1.2.1 kn, g1.2.2⟩).1)
    · rw [dif_neg he, ilw, hv]; simp only; rw [dif_neg he]; exact nn

/-! ## The top: `instLiftW` does not depend on the memo policy -/

/-- **The walk from an empty memo, read as handle and store, is the memo-free walk**, for every memo policy,
from a well-formed store whose values decode. -/
theorem instLiftGo_top (p : MemoPolicy) {st : Store} (hwf : st.WF) {vs : Array Handle} (hvs : VsOK st vs)
    (e : Handle) (d : Nat) :
    (match instLiftGoF2 p vs e d { st := st } with
     | some (r, w) => some (r, w.st)
     | none => none) = ilw vs e d st := by
  cases hv : st.viewE? e with
  | none =>
    have h1 : instLiftGoF2 p vs e d { st := st } = none := by rw [instLiftGoF2]; simp only [hv]
    rw [h1, ilw, hv]
  | some v =>
    have hd := decodeE_isSome_view hwf hv
    have h := (instLiftGo_policy p vs e d { st := st } hwf hvs hd (IMValid.empty vs st)).1
    rw [← h]; rcases instLiftGoF2 p vs e d { st := st } with _ | ⟨r, w⟩ <;> rfl

/-- **`instLiftW` with any memo policy is the memo-free walk** (handle AND store), from a well-formed store whose
values decode. -/
theorem instLiftW_eq_ilwTop (p : MemoPolicy) {st : Store} (hwf : st.WF) {vs : Array Handle} (hvs : VsOK st vs)
    (e : Handle) (d : Nat) : instLiftWF2 p st e vs d = ilwTop vs e d st := by
  unfold instLiftWF2 ilwTop
  by_cases h1 : lbrCut st e d = true
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : d < satLbr
    · rw [if_pos h2, if_pos h2]; exact instLiftGo_top p hwf hvs e d
    · rw [if_neg h2, if_neg h2]

/-- **`instLiftW` with any memo policy, spelled out**: the cutoff, the cursor bound, the memo-free walk. -/
theorem instLiftW_eq_ilw (p : MemoPolicy) {st : Store} (hwf : st.WF) {vs : Array Handle} (hvs : VsOK st vs)
    (e : Handle) (d : Nat) :
    instLiftWF2 p st e vs d =
      if lbrCut st e d then some (e, st)
      else if d < satLbr then ilw vs e d st
      else none :=
  instLiftW_eq_ilwTop p hwf hvs e d

/-- Any two memo policies give the same `instLiftW` (the machine's memo cannot change the result). -/
theorem instLiftW_policy_indep (p q : MemoPolicy) {st : Store} (hwf : st.WF) {vs : Array Handle}
    (hvs : VsOK st vs) (e : Handle) (d : Nat) :
    instLiftWF2 p st e vs d = instLiftWF2 q st e vs d := by
  rw [instLiftW_eq_ilwTop p hwf hvs, instLiftW_eq_ilwTop q hwf hvs]

end ConLecheX86.F2.Prove.F5.InstLift
