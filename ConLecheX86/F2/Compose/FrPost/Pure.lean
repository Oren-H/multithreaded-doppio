import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.Prove.F10.FrMainPure
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Compose.FrPost.Pure

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model
open ConLecheX86.Prove.F1.Decl (DeclImg DeclsOK DeclAcc RecAt)
open ConLecheX86.Prove.F9.Decl (DeclShape RecsV AccD)
open ConLecheX86.Prove.F10.Prep (ofOrder)

namespace ConLecheX86.F2.Compose.FrPost
open_if_ns ConLecheX86.Compose.FrPost
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.FrPost

open ConLecheX86.F2.Prove.F9.IfaceWhole

variable {L2 : ConLecheX86.Model.Lim2}
/-! ## `ofOrder`: the records an order names, when every entry is in range -/

/-! ## The records' handles are live -/

/-- A decoding name handle is live. -/
theorem liveW_of_decodeN {σ : St L2} {h : Handle} (hwf : σ.rs.store.WF)
    (hd : (σ.rs.store.decodeN h).isSome) : LiveW σ h := by
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.F10.FrMain.fm_node_of_decodeN hd
  exact ⟨by rw [hv]; rfl, (ConLecheX86.Prove.Store.handle_bounds hwf hv).2⟩

/-- A decoding expression handle is live. -/
theorem liveW_of_decodeE {σ : St L2} {h : Handle} (hwf : σ.rs.store.WF)
    (hd : (σ.rs.store.decodeE h).isSome) : LiveW σ h := by
  obtain ⟨v, hv⟩ := ConLecheX86.Compose.FrPost.node_of_decodeE hd
  exact ⟨by rw [hv]; rfl, (ConLecheX86.Prove.Store.handle_bounds hwf hv).2⟩

/-- A decoding name handle is a live NAME node: `LiveW` and the node is a name node, which the decode itself gives. -/
theorem liveN_of_decodeN {σ : St L2} {h : Handle} (hwf : σ.rs.store.WF)
    (hd : (σ.rs.store.decodeN h).isSome) : LiveN σ h :=
  ⟨liveW_of_decodeN hwf hd, ConLecheX86.Prove.F10.FrMain.fm_node_of_decodeN hd⟩

/-- A decoding expression handle is a live EXPRESSION node (`LiveE`): `LiveW` and the decode. -/
theorem liveE_of_decodeE {σ : St L2} {h : Handle} (hwf : σ.rs.store.WF)
    (hd : (σ.rs.store.decodeE h).isSome) : LiveE σ h :=
  ⟨liveW_of_decodeE hwf hd, hd⟩

/-- The handles of a record that decodes are live. -/
theorem recHandlesW_of_decD {σ : St L2} (hwf : σ.rs.store.WF) {r : DeclH}
    (hd : (σ.rs.store.decD r).isSome) : (σ.rs.store.decD r).isSome ∧ RecHandlesW σ r := by
  cases r with
  | axiomDecl cv =>
    cases hc : σ.rs.store.decCV cv with
    | none => simp [Store.decD, hc] at hd
    | some v =>
      obtain ⟨hn, he⟩ := ConLecheX86.Compose.FrPost.decCV_parts (st := σ.rs.store) (cv := cv) (by rw [hc]; rfl)
      exact ⟨hd, liveN_of_decodeN hwf hn, liveE_of_decodeE hwf he⟩
  | quotDecl k cv =>
    cases hc : σ.rs.store.decCV cv with
    | none => simp [Store.decD, hc] at hd
    | some v =>
      obtain ⟨hn, he⟩ := ConLecheX86.Compose.FrPost.decCV_parts (st := σ.rs.store) (cv := cv) (by rw [hc]; rfl)
      exact ⟨hd, liveN_of_decodeN hwf hn, liveE_of_decodeE hwf he⟩
  | defnDecl cv x h =>
    cases hc : σ.rs.store.decCV cv with
    | none => simp [Store.decD, hc] at hd
    | some v =>
      cases hx : σ.rs.store.decodeE x with
      | none => simp [Store.decD, hc, hx] at hd
      | some e =>
        obtain ⟨hn, he⟩ := ConLecheX86.Compose.FrPost.decCV_parts (st := σ.rs.store) (cv := cv) (by rw [hc]; rfl)
        exact ⟨hd, ⟨liveN_of_decodeN hwf hn, liveE_of_decodeE hwf he⟩,
          liveE_of_decodeE hwf (by rw [hx]; rfl)⟩
  | thmDecl cv x =>
    cases hc : σ.rs.store.decCV cv with
    | none => simp [Store.decD, hc] at hd
    | some v =>
      cases hx : σ.rs.store.decodeE x with
      | none => simp [Store.decD, hc, hx] at hd
      | some e =>
        obtain ⟨hn, he⟩ := ConLecheX86.Compose.FrPost.decCV_parts (st := σ.rs.store) (cv := cv) (by rw [hc]; rfl)
        exact ⟨hd, ⟨liveN_of_decodeN hwf hn, liveE_of_decodeE hwf he⟩,
          liveE_of_decodeE hwf (by rw [hx]; rfl)⟩
  | opaqueDecl cv x =>
    cases hc : σ.rs.store.decCV cv with
    | none => simp [Store.decD, hc] at hd
    | some v =>
      cases hx : σ.rs.store.decodeE x with
      | none => simp [Store.decD, hc, hx] at hd
      | some e =>
        obtain ⟨hn, he⟩ := ConLecheX86.Compose.FrPost.decCV_parts (st := σ.rs.store) (cv := cv) (by rw [hc]; rfl)
        exact ⟨hd, ⟨liveN_of_decodeN hwf hn, liveE_of_decodeE hwf he⟩,
          liveE_of_decodeE hwf (by rw [hx]; rfl)⟩
  | indDecl block nP => exact ⟨hd, trivial⟩

/-- **A record that decodes has live handles**: the store's well-formedness gives the u32 bound of every live handle
(`Store.handle_bounds`), the decode gives the nodes. -/
theorem recLiveW_of_decD {σ : St L2} (hwf : σ.rs.store.WF) (hctx : σ.rs.store.ctx = []) {r : DeclH}
    (hd : (σ.rs.store.decD r).isSome) : RecLiveW σ r :=
  ⟨hd, (recHandlesW_of_decD hwf hd).2, hctx⟩

/-! ## DECL's shape -/

/-! ## The pure conjuncts of `FrontOut` -/

variable [XHost]

end ConLecheX86.F2.Compose.FrPost
