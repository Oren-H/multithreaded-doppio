import ConLecheX86.Prove.F7.Knot
import ConLecheX86.M3k.Memo

open ConLecheX86.Model

namespace ConLecheX86.Prove.F7

/-- **Every key of the slot is a node; what is kept at an application is a lambda's node, of the stored range 0.** -/
def HeadLam (σ : RState) : Prop :=
  ∀ p q, σ.getW p = some q → LiveE σ.store p ∧
    ∀ f a, σ.store.viewE? p = some (.app f a) → (∃ ty b, σ.store.viewE? q = some (.lam ty b)) ∧ σ.store.lbr q = 0

/-- **What the machine reads of a kept head form.** -/
theorem HeadLam.read {σ : RState} (h : HeadLam σ) {p q f a : Handle} (hq : σ.getW p = some q) (hp : σ.store.viewE? p = some (.app f a)) :
    LiveE σ.store q ∧ (∃ ty b, σ.store.viewE? q = some (.lam ty b)) ∧ σ.store.lbr q = 0 := by
  obtain ⟨h1, h2⟩ := (h p q hq).2 f a hp
  obtain ⟨ty, b, hv⟩ := id h1
  exact ⟨by unfold LiveE; rw [hv]; rfl, h1, h2⟩

/-! ## What keeps it -/

theorem viewE_stays {st st' : Store} (hx : st.Ext st') {h : Handle} (hl : LiveE st h) : st'.viewE? h = st.viewE? h ∧ st'.lbr h = st.lbr h := by
  unfold LiveE at hl
  cases hn : st.nodes[h]? with
  | none => simp [Store.viewE?, Store.node?, hn] at hl
  | some e =>
    refine ⟨?_, ?_⟩
    · simp only [Store.viewE?, Store.node?, hn, hx.nodes h e hn]
    · simp only [Store.lbr, Store.hdrD, Store.hdr?, hn, hx.nodes h e hn]

/-- **No later key, and a store whose nodes stand as before.** -/
theorem HeadLam.stays {σ σ' : RState} (h : HeadLam σ) (hw : ∀ p q, σ'.getW p = some q → σ.getW p = some q)
    (hx : ∀ {n : Handle}, LiveE σ.store n → σ'.store.viewE? n = σ.store.viewE? n ∧ σ'.store.lbr n = σ.store.lbr n) : HeadLam σ' := by
  intro p q hq
  obtain ⟨h1, h2⟩ := h p q (hw p q hq)
  obtain ⟨e1, -⟩ := hx h1
  refine ⟨by unfold LiveE; rw [e1]; exact h1, fun f a hp => ?_⟩
  rw [e1] at hp
  obtain ⟨⟨ty, b, hv⟩, h0⟩ := h2 f a hp
  obtain ⟨e2, e3⟩ := hx (n := q) (by unfold LiveE; rw [hv]; rfl)
  exact ⟨⟨ty, b, e2.trans hv⟩, e3.trans h0⟩

/-- **No later key, and a store that has only grown.** -/
theorem HeadLam.mono {σ σ' : RState} (h : HeadLam σ) (hw : ∀ p q, σ'.getW p = some q → σ.getW p = some q) (hx : σ.store.Ext σ'.store) : HeadLam σ' :=
  h.stays hw fun hl => viewE_stays hx hl

/-- Nothing is kept. -/
theorem HeadLam.none {σ : RState} (h : ∀ p, σ.getW p = none) : HeadLam σ := fun p q hq => by rw [h p] at hq; cases hq

/-- **The slot's put**: at an application the caller gives a lambda's node of the stored range 0. -/
theorem HeadLam.putW {σ : RState} (h : HeadLam σ) {p q : Handle} (hp : LiveE σ.store p)
    (hq : ∀ f a, σ.store.viewE? p = some (.app f a) → (∃ ty b, σ.store.viewE? q = some (.lam ty b)) ∧ σ.store.lbr q = 0) : HeadLam (σ.putWRaw p q) := by
  have hs : (σ.putWRaw p q).store = σ.store := ConLecheX86.Link.RState.xPut_store _ _ _
  intro p' q' hq'
  rw [hs]
  rcases ConLecheX86.Link.RState.xPut_bind_same (p := fun x => x.want) (v := q)
    (show ((σ.xPut p fun x => { x with want := some q }).xrec[p']?).bind (fun x => x.want) = some q' from hq') (fun _ => rfl) with ⟨rfl, rfl⟩ | h0
  · exact ⟨hp, hq⟩
  · exact h p' q' h0

end ConLecheX86.Prove.F7
