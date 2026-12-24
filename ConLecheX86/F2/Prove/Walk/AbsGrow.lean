import ConLecheX86.F2.Prove.Walk.AbsModel
import ConLecheX86.F2.Prove.Walk.Abs1
import ConLecheX86.F2.Roots.Prove.View.RBitsIntern

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

/-- What a run of the walk leaves: as `GrowsTo`, with the kept part's fields. -/
def KGrows (st : Store) (r : Handle) (st1 : Store) : Prop :=
  st1.WF ∧ Kept.Grows st st1 ∧ (st1.decodeE r).isSome

theorem KGrows.refl {st : Store} (hwf : st.WF) {r : Handle} (hr : (st.decodeE r).isSome) : KGrows st r st :=
  ⟨hwf, Kept.Grows.refl _, hr⟩

theorem KGrows.intern {st st' : Store} {v : NodeE} {r : Handle} (hwf : st.WF)
    (hi : st.internE2 v = some (r, st')) (hk : st.KidsOK (.e v)) : KGrows st r st' :=
  have h := GrowsTo.intern hwf hi hk
  ⟨h.1, ConLecheX86.F2.Prove.View.intern2_grows hwf hk hi, h.2.2⟩

theorem awr_keptGrows (d k : Nat) : ∀ (h : Handle) (c : Nat) (st : Store) (r : Handle) (st1 : Store),
    st.WF → (st.decodeE h).isSome → awr d k h c st = some (r, st1) → KGrows st r st1 := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → ∀ (c : Nat) (st : Store) (r : Handle) (st1 : Store),
      st.WF → (st.decodeE x).isSome → awrE d k x c st = some (r, st1) → KGrows st r st1 := by
    intro x hx c st r st1 hwf hd hrun
    rw [awrE] at hrun
    split at hrun
    · cases hrun; exact KGrows.refl hwf hd
    · exact ih x hx c st r st1 hwf hd hrun
  intro c st r st1 hwf hd hrun
  obtain ⟨v, hv⟩ := view_of_isSome hd
  rw [awr, hv] at hrun
  cases v with
  | fvar idx _ =>
    simp only at hrun
    split at hrun
    · exact KGrows.intern hwf hrun trivial
    · cases hrun; exact KGrows.refl hwf hd
  | bvar _ => cases hrun; exact KGrows.refl hwf hd
  | sort _ => cases hrun; exact KGrows.refl hwf hd
  | const _ _ => cases hrun; exact KGrows.refl hwf hd
  | natLit _ => cases hrun; exact KGrows.refl hwf hd
  | strLit _ => cases hrun; exact KGrows.refl hwf hd
  | app f a =>
    obtain ⟨kf, ka⟩ := kids_app hwf hv
    simp only at hrun
    split at hrun
    · rename_i hf
      split at hrun
      · rename_i ha
        cases h1 : awrE d k f c st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨f', st₁⟩ := p1
          rw [h1] at hrun
          simp only at hrun
          obtain ⟨w1, x1, d1⟩ := henter f hf c st f' st₁ hwf kf h1
          cases h2 : awrE d k a c st₁ with
          | none => rw [h2] at hrun; cases hrun
          | some p2 =>
            obtain ⟨a', st₂⟩ := p2
            rw [h2] at hrun
            simp only at hrun
            obtain ⟨w2, x2, d2⟩ := henter a ha c st₁ a' st₂ w1 (isSome_ext x1.ext ka) h2
            obtain ⟨w3, x3, d3⟩ := KGrows.intern w2 hrun ⟨isSome_ext x2.ext d1, d2⟩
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
        split at hrun
        · cases h1 : awrE d k t c st with
          | none => rw [h1] at hrun; cases hrun
          | some p1 =>
            obtain ⟨t', st₁⟩ := p1
            rw [h1] at hrun
            simp only at hrun
            obtain ⟨w1, x1, d1⟩ := henter t ht c st t' st₁ hwf kt h1
            cases h2 : awrE d k b (c + 1) st₁ with
            | none => rw [h2] at hrun; cases hrun
            | some p2 =>
              obtain ⟨b', st₂⟩ := p2
              rw [h2] at hrun
              simp only at hrun
              obtain ⟨w2, x2, d2⟩ := henter b hb (c + 1) st₁ b' st₂ w1 (isSome_ext x1.ext kb) h2
              obtain ⟨w3, x3, d3⟩ := KGrows.intern w2 hrun ⟨isSome_ext x2.ext d1, d2⟩
              exact ⟨w3, (x1.trans x2).trans x3, d3⟩
        · cases hrun
      · cases hrun
    · cases hrun
  | forallE t b =>
    obtain ⟨kt, kb⟩ := kids_forallE hwf hv
    simp only at hrun
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hb
        split at hrun
        · cases h1 : awrE d k t c st with
          | none => rw [h1] at hrun; cases hrun
          | some p1 =>
            obtain ⟨t', st₁⟩ := p1
            rw [h1] at hrun
            simp only at hrun
            obtain ⟨w1, x1, d1⟩ := henter t ht c st t' st₁ hwf kt h1
            cases h2 : awrE d k b (c + 1) st₁ with
            | none => rw [h2] at hrun; cases hrun
            | some p2 =>
              obtain ⟨b', st₂⟩ := p2
              rw [h2] at hrun
              simp only at hrun
              obtain ⟨w2, x2, d2⟩ := henter b hb (c + 1) st₁ b' st₂ w1 (isSome_ext x1.ext kb) h2
              obtain ⟨w3, x3, d3⟩ := KGrows.intern w2 hrun ⟨isSome_ext x2.ext d1, d2⟩
              exact ⟨w3, (x1.trans x2).trans x3, d3⟩
        · cases hrun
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
          split at hrun
          · cases h1 : awrE d k t c st with
            | none => rw [h1] at hrun; cases hrun
            | some p1 =>
              obtain ⟨t', st₁⟩ := p1
              rw [h1] at hrun
              simp only at hrun
              obtain ⟨w1, x1, d1⟩ := henter t ht c st t' st₁ hwf kt h1
              cases h2 : awrE d k x c st₁ with
              | none => rw [h2] at hrun; cases hrun
              | some p2 =>
                obtain ⟨x', st₂⟩ := p2
                rw [h2] at hrun
                simp only at hrun
                obtain ⟨w2, x2, d2⟩ := henter x hx c st₁ x' st₂ w1 (isSome_ext x1.ext kx) h2
                cases h3 : awrE d k b (c + 1) st₂ with
                | none => rw [h3] at hrun; cases hrun
                | some p3 =>
                  obtain ⟨b', st₃⟩ := p3
                  rw [h3] at hrun
                  simp only at hrun
                  obtain ⟨w3, x3, d3⟩ := henter b hb (c + 1) st₂ b' st₃ w2 (isSome_ext (x1.trans x2).ext kb) h3
                  obtain ⟨w4, x4, d4⟩ := KGrows.intern w3 hrun
                    ⟨isSome_ext (x2.trans x3).ext d1, isSome_ext x3.ext d2, d3⟩
                  exact ⟨w4, ((x1.trans x2).trans x3).trans x4, d4⟩
          · cases hrun
        · cases hrun
      · cases hrun
    · cases hrun
  | proj sn i e =>
    obtain ⟨kn, ke⟩ := kids_proj hwf hv
    simp only at hrun
    split at hrun
    · rename_i he
      cases h1 : awrE d k e c st with
      | none => rw [h1] at hrun; cases hrun
      | some p1 =>
        obtain ⟨e', st₁⟩ := p1
        rw [h1] at hrun
        simp only at hrun
        obtain ⟨w1, x1, d1⟩ := henter e he c st e' st₁ hwf ke h1
        obtain ⟨w2, x2, d2⟩ := KGrows.intern w1 hrun ⟨isSomeN_ext x1.ext kn, d1⟩
        exact ⟨w2, x1.trans x2, d2⟩
    · cases hrun

/-- **`abs_range`'s model leaves a store that grows, and a term.** -/
theorem absRangeW_keptGrows (p : MemoPolicy) {st st' : Store} (hwf : st.WF) {e r : Handle} (hd : (st.decodeE e).isSome) {d k c : Nat}
    (hrun : absRangeWF2 p st e d k c = some (r, st')) : KGrows st r st' := by
  rw [absRangeW_eq p hwf hd] at hrun
  split at hrun
  · cases hrun; exact KGrows.refl hwf hd
  split at hrun
  · cases hrun; exact KGrows.refl hwf hd
  split at hrun
  · exact awr_keptGrows d k e c st r st' hwf hd hrun
  · cases hrun

/-- **`abs1`'s model leaves a store that grows, and a term.** -/
theorem abs1W_keptGrows (p : MemoPolicy) {st st' : Store} (hwf : st.WF) {e r : Handle} (hd : (st.decodeE e).isSome) {d c : Nat}
    (hrun : abs1WF2 p st e d c = some (r, st')) : KGrows st r st' := by
  rw [ConLecheX86.F2.Prove.Walk.Abs1.abs1W_eq_absRangeW p hwf hd] at hrun
  exact absRangeW_keptGrows p hwf hd hrun

end ConLecheX86.F2.Prove.Walk
