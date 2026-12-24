import ConLecheX86.F2.Prove.Ctx.CtxOpenC
import ConLecheX86.F2.Prove.F7.CtxM
import ConLecheX86.F2.Model2.RepairResOK
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11.OpenRun
open ConLecheX86.F2.Prove.F7 (openC under under_ok putCtx nameS nameS_store)

namespace ConLecheX86.F2.Prove.Ctx

/-- One variable made. -/
theorem mkVar_facts {st st' : Store} {i T v : Nat} (hw : st.WF2) (hT : (st.decodeE T).isSome) (h : st.internE2 (.fvar i T) = some (v, st')) :
    st'.WF2 ∧ ConLecheX86.Link.Kept.Grows st st' ∧ st'.viewE? v = some (.fvar i T) ∧
      ∀ (g : Handle) (e : Entry), st'.nodes[g]? = some e → st.nodes[g]? = none → e.node = .e (.fvar i T) := by
  have hk : st.KidsOK (.e (.fvar i T)) := hT
  obtain ⟨hw', -, hn, -⟩ := ConLecheX86.Link.intern2_spec_WF2 hw hk h
  refine ⟨hw', ConLecheX86.Link.Kept.intern_growsF2 hw.toWF hk h, ConLecheX86.Link.viewE_of_node hn, fun g e hg hno => ?_⟩
  have hint : st.internC2 (.e (.fvar i T)) = some (v, st') := by rw [Store.internC2_fixed rfl]; exact h
  rcases Store.internC2_cases hint with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, rfl, rfl⟩
  · rw [hg] at hno; exact nomatch hno
  · rw [show st.nodes[g]? = some e from hg] at hno; exact nomatch hno
  · rw [ConLecheX86.Link.addNode2_nodes] at hg
    split at hg
    · cases hg; rfl
    · rw [hg] at hno; exact nomatch hno

/-- **What the opening does to the store.** -/
theorem openS_facts {st st' : Store} {opened : List Handle} {d : Nat} {T v : Handle} (hw : st.WF2) (hT : (st.decodeE T).isSome)
    (h : openS st opened d T = some (v, st')) :
    d < 2 ^ 29 ∧ st'.WF2 ∧ ConLecheX86.Link.Kept.Grows st st' ∧ (∃ i, st'.viewE? v = some (.fvar i T)) ∧
      ∀ (g : Handle) (e : Entry), st'.nodes[g]? = some e → st.nodes[g]? = none → ∃ i, e.node = .e (.fvar i T) := by
  unfold openS at h
  split at h
  · rename_i hd
    cases h1 : st.internE2 (.fvar nameBase T) with
    | none => rw [h1] at h; exact nomatch h
    | some p =>
      obtain ⟨v₀, st₁⟩ := p
      rw [h1] at h
      simp only at h
      obtain ⟨w1, g1, n1, f1⟩ := mkVar_facts hw hT h1
      split at h
      · cases h
        exact ⟨by omega, w1, g1, ⟨_, n1⟩, fun g e hg hn => ⟨_, f1 g e hg hn⟩⟩
      · have hT1 : (st₁.decodeE T).isSome := by
          obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hT
          rw [ConLecheX86.Link.decodeE_ext g1.ext hE]; rfl
        obtain ⟨w2, g2, n2, f2⟩ := mkVar_facts w1 hT1 h
        refine ⟨by omega, w2, g1.trans g2, ⟨_, n2⟩, fun g e hg hn => ?_⟩
        cases h3 : st₁.nodes[g]? with
        | none => exact ⟨_, f2 g e hg h3⟩
        | some e₁ =>
          have h4 := g2.ext.nodes g e₁ h3
          rw [hg] at h4
          cases h4
          exact ⟨_, f1 g _ h3 hn⟩
  · split at h
    · rename_i hd
      obtain ⟨w1, g1, n1, f1⟩ := mkVar_facts hw hT h
      exact ⟨hd, w1, g1, ⟨_, n1⟩, fun g e hg hn => ⟨_, f1 g e hg hn⟩⟩
    · exact nomatch h

/-- The names that `ctx_open` gives are the model's. -/
theorem nameS_eq (first : Bool) (d : Nat) (v : Handle) (s : RState) :
    nameS first d v s = { s with opened := openedAt s.opened d v, lows := lowsAt s.lows d v first,
                                   hm := { s.hm with w := { s.hm.w with mqPlace := mqAt s.store s.opened s.hm.w.mqPlace d v } } } := by
  unfold nameS openedAt lowsAt mqAt
  split <;> rfl

/-- **The model's opening over the maker `mk`** gives what `ctx_open` gives. -/
theorem openC_run {mk : NodeE → RM Handle}
    (hmk : ∀ {n : NodeE} {s : RState} {v : Handle} {st' : Store}, s.store.internE2 n = some (v, st') → mk n s = .ok (v, { s with store := st' }))
    {d : Nat} {T v : Handle} {first : Bool} {s : RState} {st' : Store} (h : openS s.store s.opened d T = some (v, st')) (hc : st'.ctx = s.store.ctx) :
    openC (fun d T first => do
      if d < 65536 then
        let v₀ ← mk (.fvar nameBase T)
        let s ← get
        let v ← (if nameCount s.store s.opened d T = 0 then pure v₀ else mk (.fvar (nameBase + nameCount s.store s.opened d T) T))
        putName first d v
        pure v
      else if d < 2 ^ 29 then
        let v ← mk (.fvar d T)
        putHole d
        pure v
      else throw .exhausted) d T first s = .ok (v, nameS first d v { s with store := st' }) := by
  have back : ∀ G : List Handle, putCtx (nameS first d v { s with store := st'.withCtx G }) s.store.ctx = nameS first d v { s with store := st' } := by
    intro G
    have e : st'.withCtx s.store.ctx = st' := by rw [← hc]; rfl
    unfold nameS putCtx
    split
    · show ({ s with store := st'.withCtx s.store.ctx, opened := _, lows := _, hm := { s.hm with w := { s.hm.w with mqPlace := st'.mqPlaceAt s.opened s.hm.w.mqPlace d v } } } : RState) = _
      rw [e]
    · show ({ s with store := st'.withCtx s.store.ctx } : RState) = _
      rw [e]
  suffices hop : ∃ G, (fun (d : Nat) (T : Handle) (first : Bool) => (do
      if d < 65536 then
        let v₀ ← mk (.fvar nameBase T)
        let s ← get
        let v ← (if nameCount s.store s.opened d T = 0 then pure v₀ else mk (.fvar (nameBase + nameCount s.store s.opened d T) T))
        putName first d v
        pure v
      else if d < 2 ^ 29 then
        let v ← mk (.fvar d T)
        putHole d
        pure v
      else throw .exhausted : RM Handle)) d T first s = .ok (v, nameS first d v { s with store := st'.withCtx G }) by
    obtain ⟨G, hG⟩ := hop
    have h1 := under_ok (G := s.store.ctx) hG
    rw [back] at h1
    exact h1
  unfold openS at h
  dsimp only
  split at h
  · rename_i hd
    rw [ite_eq_left hd]
    cases h1 : s.store.internE2 (.fvar nameBase T) with
    | none => rw [h1] at h; exact nomatch h
    | some p =>
      obtain ⟨v₀, st₁⟩ := p
      rw [h1] at h
      simp only at h
      refine ⟨padTo st'.ctx d ++ [v], ?_⟩
      rw [bind_run (hmk h1)]
      show (do let v ← (if nameCount st₁ s.opened d T = 0 then pure v₀ else mk (.fvar (nameBase + nameCount st₁ s.opened d T) T)); putName first d v; pure v : RM Handle)
        { s with store := st₁ } = _
      have key : (if nameCount st₁ s.opened d T = 0 then pure v₀ else mk (.fvar (nameBase + nameCount st₁ s.opened d T) T) : RM Handle) { s with store := st₁ } =
          .ok (v, { s with store := st' }) := by
        split at h
        · rename_i h0
          cases h
          rw [ite_eq_left h0]; rfl
        · rename_i h0
          rw [ite_eq_right h0]
          exact hmk (s := { s with store := st₁ }) h
      rw [bind_run key]
      unfold nameS; rw [ite_eq_left hd]; rfl
  · rename_i hd
    rw [ite_eq_right hd]
    split at h
    · rename_i hd2
      rw [ite_eq_left hd2]
      refine ⟨padTo st'.ctx d ++ [0], ?_⟩
      rw [bind_run (hmk h)]
      unfold nameS; rw [ite_eq_right hd]; rfl
    · exact nomatch h

end ConLecheX86.F2.Prove.Ctx
