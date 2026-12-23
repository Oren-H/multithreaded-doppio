import ConLecheX86.Prove.F9.IfaceWhole
import ConLecheX86.M4a.BasisExt

open Kraken.X64

open ConLecheX86.Model
open ConLecheX86.Prove.F9.IfaceWhole

namespace ConLecheX86.Link.IfaceWholeFacts

/-- A live node stays live as the store grows. -/
theorem liveW_ext {σ σ' : St} (hx : σ.rs.store.Ext σ'.rs.store) {h : Handle} (hl : LiveW σ h) : LiveW σ' h :=
  ⟨BasisExt.node_isSome_ext hx hl.1, hl.2⟩

/-- A live name node stays a live name node as the store grows. -/
theorem liveN_ext {σ σ' : St} (hx : σ.rs.store.Ext σ'.rs.store) {h : Handle} (hl : LiveN σ h) : LiveN σ' h := by
  refine ⟨liveW_ext hx hl.1, ?_⟩
  obtain ⟨v, hv⟩ := hl.2
  refine ⟨v, ?_⟩
  simp only [Store.node?] at hv ⊢
  cases he : σ.rs.store.nodes[h]? with
  | none => rw [he] at hv; simp at hv
  | some ent => rw [he] at hv; rw [hx.nodes h ent he]; exact hv

/-- A live expression node that decodes keeps both as the store grows. -/
theorem liveE_ext {σ σ' : St} (hx : σ.rs.store.Ext σ'.rs.store) {h : Handle} (hl : LiveE σ h) : LiveE σ' h :=
  ⟨liveW_ext hx hl.1, BasisExt.decodeE_isSome_ext hx hl.2⟩

theorem recHandlesW_ext {σ σ' : St} (hx : σ.rs.store.Ext σ'.rs.store) :
    ∀ {r : DeclH}, RecHandlesW σ r → RecHandlesW σ' r
  | .defnDecl .., ⟨⟨a, b⟩, c⟩ => ⟨⟨liveN_ext hx a, liveE_ext hx b⟩, liveE_ext hx c⟩
  | .thmDecl .., ⟨⟨a, b⟩, c⟩ => ⟨⟨liveN_ext hx a, liveE_ext hx b⟩, liveE_ext hx c⟩
  | .opaqueDecl .., ⟨⟨a, b⟩, c⟩ => ⟨⟨liveN_ext hx a, liveE_ext hx b⟩, liveE_ext hx c⟩
  | .axiomDecl .., ⟨a, b⟩ => ⟨liveN_ext hx a, liveE_ext hx b⟩
  | .quotDecl .., ⟨a, b⟩ => ⟨liveN_ext hx a, liveE_ext hx b⟩
  | .indDecl .., _ => trivial

/-- A live record stays live as the store grows. -/
theorem recLiveW_ext {σ σ' : St} (hx : σ.rs.store.Ext σ'.rs.store) {r : DeclH} (h : RecLiveW σ r) :
    RecLiveW σ' r :=
  ⟨BasisExt.decD_isSome_ext hx h.1, recHandlesW_ext hx h.2⟩

theorem ifaceWholeLaws (rd : Parse.LineReader) (room : Parse.Room) (cap : Nat) (preB : ByteArray) :
    IfaceWholeLaws rd room cap preB where
  basis_stable _ _ _ hl hx _ h := BasisExt.basisOkM3R_stable hx hl.1 h
  live_kind _ _ _ hl hx := recLiveW_ext hx hl

/-- The decode conjunct of `RecLiveW` at the front: every record the front returns decodes in its state. -/
theorem recLiveW_decD_front {rd : Parse.LineReader} (hrd : Parse.ReaderSound rd) {room : Parse.Room} {cap : Nat}
    {preB : ByteArray} (hcap1 : 1 ≤ cap) (hcap2 : cap ≤ 2 ^ 32) {b pb : ByteArray} {σ0 : St} {rs : List DeclH}
    (h : (theCheckerM3R rd room cap preB).front b pb = .ok (σ0, rs)) {r : DeclH} (hr : r ∈ rs) :
    (σ0.rs.store.decD r).isSome :=
  BasisExt.theCheckerM3R_front_decD hrd hcap1 hcap2 h r hr

end ConLecheX86.Link.IfaceWholeFacts
