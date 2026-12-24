import ConLecheX86.F2.Prove.Walk.ClModel
import ConLecheX86.F2.Model2.RepairResOK
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

/-- The store grew, with everything the knot's view reads besides the nodes, and the answer decodes. -/
def GK (st : Store) (r : Handle) (st1 : Store) : Prop := st1.WF ∧ ConLecheX86.Link.Kept.Grows st st1 ∧ (st1.decodeE r).isSome

theorem GK.refl {st : Store} (hwf : st.WF) {r : Handle} (hr : (st.decodeE r).isSome) : GK st r st := ⟨hwf, .refl _, hr⟩

theorem GK.intern {st st' : Store} {v : NodeE} {r : Handle} (hwf : st.WF) (hi : st.internE2 v = some (r, st')) (hk : st.KidsOK (.e v)) : GK st r st' := by
  obtain ⟨h1, -, h3⟩ := GrowsTo.intern hwf hi hk
  exact ⟨h1, ConLecheX86.Link.Kept.intern_growsF2 hwf hk hi, h3⟩

theorem cl_growsK (d : Nat) (vs : List Handle) : ∀ (h : Handle) (c : Nat) (st : Store) (r : Handle) (st1 : Store),
    st.WF → (st.decodeE h).isSome → clGoF2 d vs h c st = some (r, st1) → GK st r st1 := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → ∀ (c : Nat) (st : Store) (r : Handle) (st1 : Store),
      st.WF → (st.decodeE x).isSome → clEnterF2 d vs x c st = some (r, st1) → GK st r st1 := by
    intro x hx c st r st1 hwf hd hrun
    rw [clEnterF2] at hrun
    split at hrun
    · cases hrun; exact GK.refl hwf hd
    · exact ih x hx c st r st1 hwf hd hrun
  intro c st r st1 hwf hd hrun
  obtain ⟨v, hv⟩ := view_of_isSome hd
  rw [clGoF2, hv] at hrun
  cases v with
  | fvar idx _ =>
    simp only at hrun
    split at hrun <;> split at hrun
    · exact GK.intern hwf hrun trivial
    · cases hrun; exact GK.refl hwf hd
    · exact GK.intern hwf hrun trivial
    · cases hrun; exact GK.refl hwf hd
  | bvar _ => cases hrun; exact GK.refl hwf hd
  | sort _ => cases hrun; exact GK.refl hwf hd
  | const _ _ => cases hrun; exact GK.refl hwf hd
  | natLit _ => cases hrun; exact GK.refl hwf hd
  | strLit _ => cases hrun; exact GK.refl hwf hd
  | app f a =>
    obtain ⟨kf, ka⟩ := kids_app hwf hv
    simp only at hrun
    split at hrun
    · rename_i hf
      split at hrun
      · rename_i ha
        cases h1 : clEnterF2 d vs f c st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨f', st₁⟩ := p1
          rw [h1] at hrun
          simp only at hrun
          obtain ⟨w1, x1, d1⟩ := henter f hf c st f' st₁ hwf kf h1
          cases h2 : clEnterF2 d vs a c st₁ with
          | none => rw [h2] at hrun; cases hrun
          | some p2 =>
            obtain ⟨a', st₂⟩ := p2
            rw [h2] at hrun
            simp only at hrun
            obtain ⟨w2, x2, d2⟩ := henter a ha c st₁ a' st₂ w1 (isSome_ext x1.ext ka) h2
            obtain ⟨w3, x3, d3⟩ := GK.intern w2 hrun ⟨isSome_ext x2.ext d1, d2⟩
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
        · cases h1 : clEnterF2 d vs t c st with
          | none => rw [h1] at hrun; cases hrun
          | some p1 =>
            obtain ⟨t', st₁⟩ := p1
            rw [h1] at hrun
            simp only at hrun
            obtain ⟨w1, x1, d1⟩ := henter t ht c st t' st₁ hwf kt h1
            cases h2 : clEnterF2 d vs b (c + 1) st₁ with
            | none => rw [h2] at hrun; cases hrun
            | some p2 =>
              obtain ⟨b', st₂⟩ := p2
              rw [h2] at hrun
              simp only at hrun
              obtain ⟨w2, x2, d2⟩ := henter b hb (c + 1) st₁ b' st₂ w1 (isSome_ext x1.ext kb) h2
              obtain ⟨w3, x3, d3⟩ := GK.intern w2 hrun ⟨isSome_ext x2.ext d1, d2⟩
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
        · cases h1 : clEnterF2 d vs t c st with
          | none => rw [h1] at hrun; cases hrun
          | some p1 =>
            obtain ⟨t', st₁⟩ := p1
            rw [h1] at hrun
            simp only at hrun
            obtain ⟨w1, x1, d1⟩ := henter t ht c st t' st₁ hwf kt h1
            cases h2 : clEnterF2 d vs b (c + 1) st₁ with
            | none => rw [h2] at hrun; cases hrun
            | some p2 =>
              obtain ⟨b', st₂⟩ := p2
              rw [h2] at hrun
              simp only at hrun
              obtain ⟨w2, x2, d2⟩ := henter b hb (c + 1) st₁ b' st₂ w1 (isSome_ext x1.ext kb) h2
              obtain ⟨w3, x3, d3⟩ := GK.intern w2 hrun ⟨isSome_ext x2.ext d1, d2⟩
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
          · cases h1 : clEnterF2 d vs t c st with
            | none => rw [h1] at hrun; cases hrun
            | some p1 =>
              obtain ⟨t', st₁⟩ := p1
              rw [h1] at hrun
              simp only at hrun
              obtain ⟨w1, x1, d1⟩ := henter t ht c st t' st₁ hwf kt h1
              cases h2 : clEnterF2 d vs x c st₁ with
              | none => rw [h2] at hrun; cases hrun
              | some p2 =>
                obtain ⟨x', st₂⟩ := p2
                rw [h2] at hrun
                simp only at hrun
                obtain ⟨w2, x2, d2⟩ := henter x hx c st₁ x' st₂ w1 (isSome_ext x1.ext kx) h2
                cases h3 : clEnterF2 d vs b (c + 1) st₂ with
                | none => rw [h3] at hrun; cases hrun
                | some p3 =>
                  obtain ⟨b', st₃⟩ := p3
                  rw [h3] at hrun
                  simp only at hrun
                  obtain ⟨w3, x3, d3⟩ := henter b hb (c + 1) st₂ b' st₃ w2 (isSome_ext (x1.trans x2).ext kb) h3
                  obtain ⟨w4, x4, d4⟩ := GK.intern w3 hrun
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
      cases h1 : clEnterF2 d vs e c st with
      | none => rw [h1] at hrun; cases hrun
      | some p1 =>
        obtain ⟨e', st₁⟩ := p1
        rw [h1] at hrun
        simp only at hrun
        obtain ⟨w1, x1, d1⟩ := henter e he c st e' st₁ hwf ke h1
        obtain ⟨w2, x2, d2⟩ := GK.intern w1 hrun ⟨isSomeN_ext x1.ext kn, d1⟩
        exact ⟨w2, x1.trans x2, d2⟩
    · cases hrun

theorem clE_growsK (d : Nat) (vs : List Handle) {x : Handle} {c : Nat} {st : Store} {r : Handle} {st1 : Store}
    (hwf : st.WF) (hd : (st.decodeE x).isSome) (hrun : clEnterF2 d vs x c st = some (r, st1)) : GK st r st1 := by
  rw [clEnterF2] at hrun
  split at hrun
  · cases hrun; exact GK.refl hwf hd
  · exact cl_growsK d vs x c st r st1 hwf hd hrun

/-- **`e` with the nest closed**: the store grew, and the answer decodes. -/
theorem closeWF2_grows {d : Nat} {vs : List Handle} {e : Handle} {c : Nat} {st : Store} {r : Handle} {st1 : Store} (hwf : st.WF) (hd : (st.decodeE e).isSome)
    (h : closeWF2 d vs e c st = some (r, st1)) : GK st r st1 := by
  unfold closeWF2 at h
  split at h
  · cases h; exact .refl hwf hd
  · exact clE_growsK d vs hwf hd h

end ConLecheX86.F2.Prove.Walk
