import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.M4a.BasisExt
import ConLecheX86.M4a.IfaceWholeFacts
import ConLecheX86.F2.Model2.Memo3

open Kraken.X64

open ConLecheX86.Model
open ConLecheX86.F2.Prove.F9.IfaceWhole
open ConLecheX86.Link (BasisExt.node_isSome_ext BasisExt.decodeE_isSome_ext BasisExt.decD_isSome_ext)

namespace ConLecheX86.F2.Link.IfaceWholeFacts

variable {L2 : Lim2}

/-- A live node stays live as the store grows. -/
theorem liveW_ext {σ σ' : St L2} (hx : σ.rs.store.Ext σ'.rs.store) {h : Handle} (hl : LiveW σ h) : LiveW σ' h :=
  ⟨BasisExt.node_isSome_ext hx hl.1, hl.2⟩

/-- A live name node stays a live name node as the store grows. -/
theorem liveN_ext {σ σ' : St L2} (hx : σ.rs.store.Ext σ'.rs.store) {h : Handle} (hl : LiveN σ h) : LiveN σ' h := by
  refine ⟨liveW_ext hx hl.1, ?_⟩
  obtain ⟨v, hv⟩ := hl.2
  refine ⟨v, ?_⟩
  simp only [Store.node?] at hv ⊢
  cases he : σ.rs.store.nodes[h]? with
  | none => rw [he] at hv; simp at hv
  | some ent => rw [he] at hv; rw [hx.nodes h ent he]; exact hv

/-- A live expression node that decodes keeps both as the store grows. -/
theorem liveE_ext {σ σ' : St L2} (hx : σ.rs.store.Ext σ'.rs.store) {h : Handle} (hl : LiveE σ h) : LiveE σ' h :=
  ⟨liveW_ext hx hl.1, BasisExt.decodeE_isSome_ext hx hl.2⟩

theorem recHandlesW_ext {σ σ' : St L2} (hx : σ.rs.store.Ext σ'.rs.store) :
    ∀ {r : DeclH}, RecHandlesW σ r → RecHandlesW σ' r
  | .defnDecl .., ⟨⟨a, b⟩, c⟩ => ⟨⟨liveN_ext hx a, liveE_ext hx b⟩, liveE_ext hx c⟩
  | .thmDecl .., ⟨⟨a, b⟩, c⟩ => ⟨⟨liveN_ext hx a, liveE_ext hx b⟩, liveE_ext hx c⟩
  | .opaqueDecl .., ⟨⟨a, b⟩, c⟩ => ⟨⟨liveN_ext hx a, liveE_ext hx b⟩, liveE_ext hx c⟩
  | .axiomDecl .., ⟨a, b⟩ => ⟨liveN_ext hx a, liveE_ext hx b⟩
  | .quotDecl .., ⟨a, b⟩ => ⟨liveN_ext hx a, liveE_ext hx b⟩
  | .indDecl .., _ => trivial

/-- A live record stays live as the store grows. -/
theorem recLiveW_ext {σ σ' : St L2} (hx : σ.rs.store.Ext σ'.rs.store) {r : DeclH} (h : RecLiveW σ r) :
    RecLiveW σ' r :=
  ⟨BasisExt.decD_isSome_ext hx h.1, recHandlesW_ext hx h.2.1, hx.ctx.trans h.2.2⟩

end ConLecheX86.F2.Link.IfaceWholeFacts
