import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.F2.Prove.Walk.AbsModel
import ConLecheX86.F2.Prove.Walk.AbsSelf
import ConLecheX86.F2.Prove.Walk.AbsGoModel
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

/-- A memo entry of the closing of `vs` is stable. -/
abbrev StableC (d : Nat) (vs : List Handle) := StableW (clGoF2 d vs)

/-- The place of a node in a list. -/
theorem idx_mem {vs : List Handle} {h : Handle} {i : Nat} (hi : vs.idxOf? h = some i) : h ∈ vs ∧ i < vs.length ∧ vs[i]? = some h := by
  unfold List.idxOf? at hi
  obtain ⟨hl, he, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
  have e : vs[i] = h := by simpa using he
  exact ⟨e ▸ List.getElem_mem hl, hl, by rw [List.getElem?_eq_getElem hl, e]⟩

/-- The cut is the same in a larger store. -/
theorem clCut_ext {d : Nat} {vs : List Handle} {st st2 : Store} (hx : Ext st st2) {x : Handle} {v : NodeE} (hv : st.viewE? x = some v) :
    clCut d vs st2 x = clCut d vs st x := by
  unfold clCut; rw [fvCut_ext hx hv]

theorem older {vs : List Handle} {x h : Handle} (hx : x < h) (hb : ∀ w ∈ vs, h < w) : ∀ w ∈ vs, x < w := fun w hw => Nat.lt_trans hx (hb w hw)

private theorem some_of {st : Store} {x : Handle} {X : Expr} (hX : st.decodeE x = some X) : (st.decodeE x).isSome := by rw [hX]; rfl

/-! ## The runs -/

theorem cl_grows (d : Nat) (vs : List Handle) : ∀ (h : Handle) (c : Nat) (st : Store) (r : Handle) (st1 : Store),
    st.WF → (st.decodeE h).isSome → clGoF2 d vs h c st = some (r, st1) → GrowsTo st r st1 := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → ∀ (c : Nat) (st : Store) (r : Handle) (st1 : Store),
      st.WF → (st.decodeE x).isSome → clEnterF2 d vs x c st = some (r, st1) → GrowsTo st r st1 := by
    intro x hx c st r st1 hwf hd hrun
    rw [clEnterF2] at hrun
    split at hrun
    · cases hrun; exact GrowsTo.refl hwf hd
    · exact ih x hx c st r st1 hwf hd hrun
  intro c st r st1 hwf hd hrun
  obtain ⟨v, hv⟩ := view_of_isSome hd
  rw [clGoF2, hv] at hrun
  cases v with
  | fvar idx _ =>
    simp only at hrun
    split at hrun <;> split at hrun
    · exact GrowsTo.intern hwf hrun trivial
    · cases hrun; exact GrowsTo.refl hwf hd
    · exact GrowsTo.intern hwf hrun trivial
    · cases hrun; exact GrowsTo.refl hwf hd
  | bvar _ => cases hrun; exact GrowsTo.refl hwf hd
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
            obtain ⟨w2, x2, d2⟩ := henter a ha c st₁ a' st₂ w1 (isSome_ext x1 ka) h2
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
              obtain ⟨w2, x2, d2⟩ := henter b hb (c + 1) st₁ b' st₂ w1 (isSome_ext x1 kb) h2
              obtain ⟨w3, x3, d3⟩ := GrowsTo.intern w2 hrun ⟨isSome_ext x2 d1, d2⟩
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
              obtain ⟨w2, x2, d2⟩ := henter b hb (c + 1) st₁ b' st₂ w1 (isSome_ext x1 kb) h2
              obtain ⟨w3, x3, d3⟩ := GrowsTo.intern w2 hrun ⟨isSome_ext x2 d1, d2⟩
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
                obtain ⟨w2, x2, d2⟩ := henter x hx c st₁ x' st₂ w1 (isSome_ext x1 kx) h2
                cases h3 : clEnterF2 d vs b (c + 1) st₂ with
                | none => rw [h3] at hrun; cases hrun
                | some p3 =>
                  obtain ⟨b', st₃⟩ := p3
                  rw [h3] at hrun
                  simp only at hrun
                  obtain ⟨w3, x3, d3⟩ := henter b hb (c + 1) st₂ b' st₃ w2 (isSome_ext (x1.trans x2) kb) h3
                  obtain ⟨w4, x4, d4⟩ := GrowsTo.intern w3 hrun
                    ⟨isSome_ext (x2.trans x3) d1, isSome_ext x3 d2, d3⟩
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
        obtain ⟨w2, x2, d2⟩ := GrowsTo.intern w1 hrun ⟨isSomeN_ext x1 kn, d1⟩
        exact ⟨w2, x1.trans x2, d2⟩
    · cases hrun

theorem clE_grows (d : Nat) (vs : List Handle) {x : Handle} {c : Nat} {st : Store} {r : Handle} {st1 : Store}
    (hwf : st.WF) (hd : (st.decodeE x).isSome) (hrun : clEnterF2 d vs x c st = some (r, st1)) : GrowsTo st r st1 := by
  rw [clEnterF2] at hrun
  split at hrun
  · cases hrun; exact GrowsTo.refl hwf hd
  · exact cl_grows d vs x c st r st1 hwf hd hrun

theorem cl_rewalk (d : Nat) (vs : List Handle) : ∀ (h : Handle) (c : Nat) (st : Store) (r : Handle) (st1 : Store),
    st.WF → (st.decodeE h).isSome → clGoF2 d vs h c st = some (r, st1) →
    ∀ st2 : Store, Ext st1 st2 → st2.WF → clGoF2 d vs h c st2 = some (r, st2) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → ∀ (c : Nat) (st : Store) (r : Handle) (st1 : Store),
      st.WF → (st.decodeE x).isSome → clEnterF2 d vs x c st = some (r, st1) →
      ∀ st2 : Store, Ext st1 st2 → st2.WF → clEnterF2 d vs x c st2 = some (r, st2) := by
    intro x hx c st r st1 hwf hd hrun st2 hx2 hwf2
    obtain ⟨v, hv⟩ := view_of_isSome hd
    rw [clEnterF2] at hrun ⊢
    split at hrun
    · rename_i hcut
      cases hrun
      rw [clCut_ext hx2 hv, ite_eq_left hcut]
    · rename_i hcut
      have hg := cl_grows d vs x c st r st1 hwf hd hrun
      rw [clCut_ext (hg.2.1.trans hx2) hv, ite_eq_right hcut]
      exact ih x hx c st r st1 hwf hd hrun st2 hx2 hwf2
  intro c st r st1 hwf hd hrun st2 hx2 hwf2
  have hg := cl_grows d vs h c st r st1 hwf hd hrun
  have hx02 : Ext st st2 := hg.2.1.trans hx2
  obtain ⟨v, hv⟩ := view_of_isSome hd
  have hv2 := hx02.viewE? hv
  rw [clGoF2, hv] at hrun
  rw [clGoF2, hv2]
  cases v with
  | fvar idx _ =>
    simp only at hrun ⊢
    split at hrun
    · rename_i hf
      rw [if_pos hf]
      split at hrun
      · rename_i hi
        rw [if_pos hi]
        exact internE_found hwf2 hx2 (internE_node hwf hrun)
      · rename_i hi
        rw [if_neg hi]
        cases hrun
        rfl
    · rename_i hf
      rw [if_neg hf]
      split at hrun
      · exact internE_found hwf2 hx2 (internE_node hwf hrun)
      · cases hrun
        rfl
  | bvar _ => cases hrun; rfl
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
        rw [dite_eq_left hf, dite_eq_left ha]
        cases h1 : clEnterF2 d vs f c st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨f', st₁⟩ := p1
          rw [h1] at hrun
          simp only at hrun
          have g1 := clE_grows d vs hwf kf h1
          cases h2 : clEnterF2 d vs a c st₁ with
          | none => rw [h2] at hrun; cases hrun
          | some p2 =>
            obtain ⟨a', st₂⟩ := p2
            rw [h2] at hrun
            simp only at hrun
            have g2 := clE_grows d vs g1.1 (isSome_ext g1.2.1 ka) h2
            have x3 := internE_ext g2.1 hrun
            rw [henter f hf c st f' st₁ hwf kf h1 st2 ((g2.2.1.trans x3).trans hx2) hwf2]
            simp only
            rw [henter a ha c st₁ a' st₂ g1.1 (isSome_ext g1.2.1 ka) h2 st2 (x3.trans hx2) hwf2]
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
        split at hrun
        · rename_i hc
          rw [dite_eq_left ht, dite_eq_left hb, ite_eq_left hc]
          cases h1 : clEnterF2 d vs t c st with
          | none => rw [h1] at hrun; cases hrun
          | some p1 =>
            obtain ⟨t', st₁⟩ := p1
            rw [h1] at hrun
            simp only at hrun
            have g1 := clE_grows d vs hwf kt h1
            cases h2 : clEnterF2 d vs b (c + 1) st₁ with
            | none => rw [h2] at hrun; cases hrun
            | some p2 =>
              obtain ⟨b', st₂⟩ := p2
              rw [h2] at hrun
              simp only at hrun
              have g2 := clE_grows d vs g1.1 (isSome_ext g1.2.1 kb) h2
              have x3 := internE_ext g2.1 hrun
              rw [henter t ht c st t' st₁ hwf kt h1 st2 ((g2.2.1.trans x3).trans hx2) hwf2]
              simp only
              rw [henter b hb (c + 1) st₁ b' st₂ g1.1 (isSome_ext g1.2.1 kb) h2 st2 (x3.trans hx2) hwf2]
              simp only
              exact internE_found hwf2 hx2 (internE_node g2.1 hrun)
        · cases hrun
      · cases hrun
    · cases hrun
  | forallE t b =>
    obtain ⟨kt, kb⟩ := kids_forallE hwf hv
    simp only at hrun ⊢
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hb
        split at hrun
        · rename_i hc
          rw [dite_eq_left ht, dite_eq_left hb, ite_eq_left hc]
          cases h1 : clEnterF2 d vs t c st with
          | none => rw [h1] at hrun; cases hrun
          | some p1 =>
            obtain ⟨t', st₁⟩ := p1
            rw [h1] at hrun
            simp only at hrun
            have g1 := clE_grows d vs hwf kt h1
            cases h2 : clEnterF2 d vs b (c + 1) st₁ with
            | none => rw [h2] at hrun; cases hrun
            | some p2 =>
              obtain ⟨b', st₂⟩ := p2
              rw [h2] at hrun
              simp only at hrun
              have g2 := clE_grows d vs g1.1 (isSome_ext g1.2.1 kb) h2
              have x3 := internE_ext g2.1 hrun
              rw [henter t ht c st t' st₁ hwf kt h1 st2 ((g2.2.1.trans x3).trans hx2) hwf2]
              simp only
              rw [henter b hb (c + 1) st₁ b' st₂ g1.1 (isSome_ext g1.2.1 kb) h2 st2 (x3.trans hx2) hwf2]
              simp only
              exact internE_found hwf2 hx2 (internE_node g2.1 hrun)
        · cases hrun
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
          split at hrun
          · rename_i hc
            rw [dite_eq_left ht, dite_eq_left hx, dite_eq_left hb, ite_eq_left hc]
            cases h1 : clEnterF2 d vs t c st with
            | none => rw [h1] at hrun; cases hrun
            | some p1 =>
              obtain ⟨t', st₁⟩ := p1
              rw [h1] at hrun
              simp only at hrun
              have g1 := clE_grows d vs hwf kt h1
              cases h2 : clEnterF2 d vs x c st₁ with
              | none => rw [h2] at hrun; cases hrun
              | some p2 =>
                obtain ⟨x', st₂⟩ := p2
                rw [h2] at hrun
                simp only at hrun
                have g2 := clE_grows d vs g1.1 (isSome_ext g1.2.1 kx) h2
                cases h3 : clEnterF2 d vs b (c + 1) st₂ with
                | none => rw [h3] at hrun; cases hrun
                | some p3 =>
                  obtain ⟨b', st₃⟩ := p3
                  rw [h3] at hrun
                  simp only at hrun
                  have g3 := clE_grows d vs g2.1 (isSome_ext (g1.2.1.trans g2.2.1) kb) h3
                  have x4 := internE_ext g3.1 hrun
                  rw [henter t ht c st t' st₁ hwf kt h1 st2
                    (((g2.2.1.trans g3.2.1).trans x4).trans hx2) hwf2]
                  simp only
                  rw [henter x hx c st₁ x' st₂ g1.1 (isSome_ext g1.2.1 kx) h2 st2
                    ((g3.2.1.trans x4).trans hx2) hwf2]
                  simp only
                  rw [henter b hb (c + 1) st₂ b' st₃ g2.1 (isSome_ext (g1.2.1.trans g2.2.1) kb) h3 st2
                    (x4.trans hx2) hwf2]
                  simp only
                  exact internE_found hwf2 hx2 (internE_node g3.1 hrun)
          · cases hrun
        · cases hrun
      · cases hrun
    · cases hrun
  | proj sn i e =>
    obtain ⟨kn, ke⟩ := kids_proj hwf hv
    simp only at hrun ⊢
    split at hrun
    · rename_i he
      rw [dite_eq_left he]
      cases h1 : clEnterF2 d vs e c st with
      | none => rw [h1] at hrun; cases hrun
      | some p1 =>
        obtain ⟨e', st₁⟩ := p1
        rw [h1] at hrun
        simp only at hrun
        have g1 := clE_grows d vs hwf ke h1
        have x2 := internE_ext g1.1 hrun
        rw [henter e he c st e' st₁ hwf ke h1 st2 (x2.trans hx2) hwf2]
        simp only
        exact internE_found hwf2 hx2 (internE_node g1.1 hrun)
    · cases hrun

/-- A run of `clGoF2` that succeeded starts at a node. -/
theorem isSome_of_cl {d : Nat} {vs : List Handle} {h : Handle} {c : Nat} {st : Store} {p : Handle × Store}
    (hwf : st.WF) (hrun : clGoF2 d vs h c st = some p) : (st.decodeE h).isSome := by
  cases hv : st.viewE? h with
  | none => rw [clGoF2, hv] at hrun; cases hrun
  | some v => exact decodeE_isSome_view hwf hv

/-- The run facts of `clGoF2`. -/
theorem cl_facts (d : Nat) (vs : List Handle) : WalkFacts (clGoF2 d vs) :=
  ⟨cl_grows d vs, cl_rewalk d vs, fun _ _ _ _ hwf hrun => isSome_of_cl hwf hrun⟩

/-! ## A term older than the nest -/

/-- **A term older than every variable of the nest is given back** (when the walk does not give up), the store unchanged, where the nest ends below the depths
without names. -/
theorem cl_self (d : Nat) (vs : List Handle) (hnear : d + vs.length ≤ 65536) : ∀ (h : Handle) (c : Nat) (st : Store), st.WF → (st.decodeE h).isSome →
    (∀ w ∈ vs, h < w) → ∀ (r : Handle) (st1 : Store),
    clGoF2 d vs h c st = some (r, st1) → r = h ∧ st1 = st := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → ∀ (c : Nat) (st : Store), st.WF → (st.decodeE x).isSome →
      (∀ w ∈ vs, x < w) → ∀ (r : Handle) (st1 : Store),
      clEnterF2 d vs x c st = some (r, st1) → r = x ∧ st1 = st := by
    intro x hx c st hwf hd hb r st1 hrun
    rw [clEnterF2] at hrun
    split at hrun
    · cases hrun; exact ⟨rfl, rfl⟩
    · exact ih x hx c st hwf hd hb r st1 hrun
  intro c st hwf hd hb r st1 hrun
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.Walk.view_of_isSome hd
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  rw [decodeE_of_view hwf hv] at hE
  have hfound : st.internE2 v = some (h, st) := by
    unfold Store.internE2; exact ConLecheX86.Prove.Store.intern2_hit hwf (node?_of_viewE hv)
  rw [clGoF2, hv] at hrun
  cases v with
  | fvar idx ty =>
    simp only at hrun
    split at hrun
    · rename_i hfar
      simp only [farNum, decide_eq_true_eq] at hfar
      rw [if_neg (by omega)] at hrun
      cases hrun; exact ⟨rfl, rfl⟩
    · split at hrun
      · rename_i i hi
        exact absurd (hb h (idx_mem hi).1) (Nat.lt_irrefl _)
      · cases hrun; exact ⟨rfl, rfl⟩
  | bvar _ => cases hrun; exact ⟨rfl, rfl⟩
  | sort _ => cases hrun; exact ⟨rfl, rfl⟩
  | const _ _ => cases hrun; exact ⟨rfl, rfl⟩
  | natLit _ => cases hrun; exact ⟨rfl, rfl⟩
  | strLit _ => cases hrun; exact ⟨rfl, rfl⟩
  | app f a =>
    cases hF : st.decodeE f <;> cases hA : st.decodeE a <;>
      simp only [hF, hA, opt2, reduceCtorEq, Option.some.injEq] at hE
    rename_i F A
    subst hE
    simp only at hrun
    split at hrun
    · rename_i hf
      split at hrun
      · rename_i ha
        cases h1 : clEnterF2 d vs f c st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨f', st₁⟩ := p1
          obtain ⟨e1, s1⟩ := henter f hf c st hwf (some_of hF) (older hf hb) f' st₁ h1
          rw [h1] at hrun
          simp only at hrun
          rw [e1, s1] at hrun
          cases h2 : clEnterF2 d vs a c st with
          | none => rw [h2] at hrun; cases hrun
          | some p2 =>
            obtain ⟨a', st₂⟩ := p2
            obtain ⟨e2, s2⟩ := henter a ha c st hwf (some_of hA) (older ha hb) a' st₂ h2
            rw [h2] at hrun
            simp only at hrun
            rw [e2, s2] at hrun
            rw [hfound] at hrun
            cases hrun; exact ⟨rfl, rfl⟩
      · cases hrun
    · cases hrun
  | lam t b =>
    cases hT : st.decodeE t <;> cases hB : st.decodeE b <;>
      simp only [hT, hB, opt2, reduceCtorEq, Option.some.injEq] at hE
    rename_i T B
    subst hE
    simp only at hrun
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hb'
        split at hrun
        · cases h1 : clEnterF2 d vs t c st with
          | none => rw [h1] at hrun; cases hrun
          | some p1 =>
            obtain ⟨t', st₁⟩ := p1
            obtain ⟨e1, s1⟩ := henter t ht c st hwf (some_of hT) (older ht hb) t' st₁ h1
            rw [h1] at hrun
            simp only at hrun
            rw [e1, s1] at hrun
            cases h2 : clEnterF2 d vs b (c + 1) st with
            | none => rw [h2] at hrun; cases hrun
            | some p2 =>
              obtain ⟨b', st₂⟩ := p2
              obtain ⟨e2, s2⟩ := henter b hb' (c + 1) st hwf (some_of hB) (older hb' hb) b' st₂ h2
              rw [h2] at hrun
              simp only at hrun
              rw [e2, s2] at hrun
              rw [hfound] at hrun
              cases hrun; exact ⟨rfl, rfl⟩
        · cases hrun
      · cases hrun
    · cases hrun
  | forallE t b =>
    cases hT : st.decodeE t <;> cases hB : st.decodeE b <;>
      simp only [hT, hB, opt2, reduceCtorEq, Option.some.injEq] at hE
    rename_i T B
    subst hE
    simp only at hrun
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hb'
        split at hrun
        · cases h1 : clEnterF2 d vs t c st with
          | none => rw [h1] at hrun; cases hrun
          | some p1 =>
            obtain ⟨t', st₁⟩ := p1
            obtain ⟨e1, s1⟩ := henter t ht c st hwf (some_of hT) (older ht hb) t' st₁ h1
            rw [h1] at hrun
            simp only at hrun
            rw [e1, s1] at hrun
            cases h2 : clEnterF2 d vs b (c + 1) st with
            | none => rw [h2] at hrun; cases hrun
            | some p2 =>
              obtain ⟨b', st₂⟩ := p2
              obtain ⟨e2, s2⟩ := henter b hb' (c + 1) st hwf (some_of hB) (older hb' hb) b' st₂ h2
              rw [h2] at hrun
              simp only at hrun
              rw [e2, s2] at hrun
              rw [hfound] at hrun
              cases hrun; exact ⟨rfl, rfl⟩
        · cases hrun
      · cases hrun
    · cases hrun
  | letE t x b =>
    cases hT : st.decodeE t <;> cases hX : st.decodeE x <;> cases hB : st.decodeE b <;>
      simp only [hT, hX, hB, opt3, reduceCtorEq, Option.some.injEq] at hE
    rename_i T X B
    subst hE
    simp only at hrun
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hx
        split at hrun
        · rename_i hb'
          split at hrun
          · cases h1 : clEnterF2 d vs t c st with
            | none => rw [h1] at hrun; cases hrun
            | some p1 =>
              obtain ⟨t', st₁⟩ := p1
              obtain ⟨e1, s1⟩ := henter t ht c st hwf (some_of hT) (older ht hb) t' st₁ h1
              rw [h1] at hrun
              simp only at hrun
              rw [e1, s1] at hrun
              cases h2 : clEnterF2 d vs x c st with
              | none => rw [h2] at hrun; cases hrun
              | some p2 =>
                obtain ⟨x', st₂⟩ := p2
                obtain ⟨e2, s2⟩ := henter x hx c st hwf (some_of hX) (older hx hb) x' st₂ h2
                rw [h2] at hrun
                simp only at hrun
                rw [e2, s2] at hrun
                cases h3 : clEnterF2 d vs b (c + 1) st with
                | none => rw [h3] at hrun; cases hrun
                | some p3 =>
                  obtain ⟨b', st₃⟩ := p3
                  obtain ⟨e3, s3⟩ := henter b hb' (c + 1) st hwf (some_of hB) (older hb' hb) b' st₃ h3
                  rw [h3] at hrun
                  simp only at hrun
                  rw [e3, s3] at hrun
                  rw [hfound] at hrun
                  cases hrun; exact ⟨rfl, rfl⟩
          · cases hrun
        · cases hrun
      · cases hrun
    · cases hrun
  | proj sn i e =>
    cases hN : st.decodeN sn <;> cases hX : st.decodeE e <;>
      simp only [hN, hX, opt2, reduceCtorEq, Option.some.injEq] at hE
    rename_i N X
    subst hE
    simp only at hrun
    split at hrun
    · rename_i he
      cases h1 : clEnterF2 d vs e c st with
      | none => rw [h1] at hrun; cases hrun
      | some p1 =>
        obtain ⟨e', st₁⟩ := p1
        obtain ⟨e1, s1⟩ := henter e he c st hwf (some_of hX) (older he hb) e' st₁ h1
        rw [h1] at hrun
        simp only at hrun
        rw [e1, s1] at hrun
        rw [hfound] at hrun
        cases hrun; exact ⟨rfl, rfl⟩
    · cases hrun

/-- **Where the text walks a part that holds a variable, the entry is the walk on every success**: where the model cuts there, the part is older than the nest and
the walk gave it back. -/
theorem clE_go_of {d : Nat} {vs : List Handle} {x : Handle} {c : Nat} {st : Store} (hwf : st.WF) (hd : (st.decodeE x).isSome) (hv : fvCut st x = false)
    {p : Handle × Store} (hrun : clGoF2 d vs x c st = some p) : clEnterF2 d vs x c st = some p := by
  rw [clEnterF2]
  split
  · rename_i hcut
    obtain ⟨r, st1⟩ := p
    unfold clCut at hcut
    rw [hv, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at hcut
    have hnear : d + vs.length ≤ 65536 := of_decide_eq_true hcut.1
    have hb : ∀ w ∈ vs, x < w := fun w hw => of_decide_eq_true (hcut.2 w hw)
    obtain ⟨e1, s1⟩ := cl_self d vs hnear x c st hwf hd hb r st1 hrun
    rw [e1, s1]
  · exact hrun

/-! ## One arm at a time -/

namespace CtxGo
open_if_ns ConLecheX86.Prove.Walk.AbsGo ConLecheX86.F2.Prove.Walk.AbsGo

/-- The text walks the part (F_FVAR set, not older than the nest): on every success the entry is the walk. -/
theorem clE_go {d : Nat} {vs : List Handle} {st : Store} {x : Handle} {c : Nat} (hc : fvCut st x = false) (hwf : st.WF) (hd : (st.decodeE x).isSome)
    {p : Handle × Store} (hrun : clGoF2 d vs x c st = some p) : clEnterF2 d vs x c st = some p := clE_go_of hwf hd hc hrun

/-- A part without a variable is left as it is. -/
theorem clE_cut {d : Nat} {vs : List Handle} {st : Store} {x : Handle} {c : Nat} (hc : fvCut st x = true) : clEnterF2 d vs x c st = some (x, st) := by
  rw [clEnterF2, if_pos (by unfold clCut; rw [hc]; rfl)]

/-- **What the text's cut may use**: no variable of the nest is below the number `low`, and the nest ends below the depths without names; or `low` is 0, no cut. -/
def LowOK (d : Nat) (vs : List Handle) (low : Nat) : Prop := (d + vs.length ≤ 65536 ∧ ∀ w ∈ vs, low ≤ w) ∨ low = 0

/-- **A part below that number is left as it is.** -/
theorem clE_old {d : Nat} {vs : List Handle} {st : Store} {x : Handle} {c low : Nat} (hl : LowOK d vs low) (hx : x < low) :
    clEnterF2 d vs x c st = some (x, st) := by
  rcases hl with ⟨hnear, hl⟩ | h0
  · rw [clEnterF2, if_pos]
    unfold clCut
    rw [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true]
    exact Or.inr ⟨decide_eq_true hnear, fun w hw => decide_eq_true (Nat.lt_of_lt_of_le hx (hl w hw))⟩
  · rw [h0] at hx; exact absurd hx (Nat.not_lt_zero _)

theorem cl_leaf {d : Nat} {vs : List Handle} {st : Store} {h : Handle} {c : Nat} {v : NodeE} (hv : st.viewE? h = some v)
    (h2 : tagOf (.e v) ≠ 2) (h5 : tagOf (.e v) ≠ 5) (h6 : tagOf (.e v) ≠ 6) (h7 : tagOf (.e v) ≠ 7)
    (h8 : tagOf (.e v) ≠ 8) (h11 : tagOf (.e v) ≠ 11) :
    clGoF2 d vs h c st = some (h, st) := by
  rw [clGoF2]
  cases v <;> simp_all [tagOf]

/-- A named variable of the nest becomes a bound variable. -/
theorem cl_fvar_in {d : Nat} {vs : List Handle} {st : Store} {h : Handle} {c idx ty i : Nat} (hv : st.viewE? h = some (.fvar idx ty)) (hf : farNum idx = false)
    (hi : vs.idxOf? h = some i) : clGoF2 d vs h c st = st.internE2 (.bvar (c + (vs.length - 1 - i))) := by
  rw [clGoF2]
  simp only [hv, hf, hi, Bool.false_eq_true, if_false]

/-- A variable without a name, of the nest by its number, becomes a bound variable. -/
theorem cl_fvar_far {d : Nat} {vs : List Handle} {st : Store} {h : Handle} {c idx ty : Nat} (hv : st.viewE? h = some (.fvar idx ty)) (hf : farNum idx = true)
    (hi : d ≤ idx ∧ idx < d + vs.length) : clGoF2 d vs h c st = st.internE2 (.bvar (c + (d + vs.length - 1 - idx))) := by
  rw [clGoF2]
  simp only [hv, hf, hi, and_self, if_true]

/-- Every other variable is kept. -/
theorem cl_fvar_out {d : Nat} {vs : List Handle} {st : Store} {h : Handle} {c idx ty : Nat} (hv : st.viewE? h = some (.fvar idx ty))
    (hn : (farNum idx = true ∧ ¬ (d ≤ idx ∧ idx < d + vs.length)) ∨ (farNum idx = false ∧ vs.idxOf? h = none)) : clGoF2 d vs h c st = some (h, st) := by
  rw [clGoF2]
  rcases hn with ⟨hf, hn⟩ | ⟨hf, hn⟩
  · simp only [hv, hf, if_true, if_neg hn]
  · simp only [hv, hf, hn, Bool.false_eq_true, if_false]

theorem cl_app_run {d : Nat} {vs : List Handle} {st st1 st2 : Store} {h f a f' a' : Handle} {c : Nat}
    (hv : st.viewE? h = some (.app f a)) (hf : f < h) (ha : a < h)
    (h1 : clEnterF2 d vs f c st = some (f', st1)) (h2 : clEnterF2 d vs a c st1 = some (a', st2)) :
    clGoF2 d vs h c st = st2.mkApp2 f' a' := by
  rw [clGoF2]
  simp only [hv, dif_pos hf, dif_pos ha, h1, h2, Store.mkApp2]

theorem cl_lam_run {d : Nat} {vs : List Handle} {st st1 st2 : Store} {h ty b ty' b' : Handle} {c : Nat}
    (hv : st.viewE? h = some (.lam ty b)) (ht : ty < h) (hb : b < h) (hc1 : c + 1 < absLim)
    (h1 : clEnterF2 d vs ty c st = some (ty', st1)) (h2 : clEnterF2 d vs b (c + 1) st1 = some (b', st2)) :
    clGoF2 d vs h c st = st2.mkLam2 ty' b' := by
  rw [clGoF2]
  simp only [hv, dif_pos ht, dif_pos hb, if_pos hc1, h1, h2, Store.mkLam2]

theorem cl_forallE_run {d : Nat} {vs : List Handle} {st st1 st2 : Store} {h ty b ty' b' : Handle} {c : Nat}
    (hv : st.viewE? h = some (.forallE ty b)) (ht : ty < h) (hb : b < h) (hc1 : c + 1 < absLim)
    (h1 : clEnterF2 d vs ty c st = some (ty', st1)) (h2 : clEnterF2 d vs b (c + 1) st1 = some (b', st2)) :
    clGoF2 d vs h c st = st2.mkForallE2 ty' b' := by
  rw [clGoF2]
  simp only [hv, dif_pos ht, dif_pos hb, if_pos hc1, h1, h2, Store.mkForallE2]

theorem cl_letE_run {d : Nat} {vs : List Handle} {st st1 st2 st3 : Store} {h ty x b ty' x' b' : Handle} {c : Nat}
    (hv : st.viewE? h = some (.letE ty x b)) (ht : ty < h) (hx : x < h) (hb : b < h) (hc1 : c + 1 < absLim)
    (h1 : clEnterF2 d vs ty c st = some (ty', st1)) (h2 : clEnterF2 d vs x c st1 = some (x', st2))
    (h3 : clEnterF2 d vs b (c + 1) st2 = some (b', st3)) :
    clGoF2 d vs h c st = st3.mkLetE2 ty' x' b' := by
  rw [clGoF2]
  simp only [hv, dif_pos ht, dif_pos hx, dif_pos hb, if_pos hc1, h1, h2, h3, Store.mkLetE2]

theorem cl_proj_run {d : Nat} {vs : List Handle} {st st1 : Store} {h sn e e' : Handle} {i c : Nat}
    (hv : st.viewE? h = some (.proj sn i e)) (he : e < h) (h1 : clEnterF2 d vs e c st = some (e', st1)) :
    clGoF2 d vs h c st = st1.mkProj2 sn i e' := by
  rw [clGoF2]
  simp only [hv, dif_pos he, h1, Store.mkProj2]

/-- The maker on a viewed node's own content, in a well-formed larger store: the node, the store unchanged. -/
theorem internE2_self {st st2 : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) (hwf : st2.WF)
    (hx : Ext st st2) : st2.internE2 v = some (h, st2) :=
  internE_found hwf hx (node?_of_viewE hv)

theorem cl_app_same {d : Nat} {vs : List Handle} {st st1 st2 : Store} {h f a : Handle} {c : Nat}
    (hv : st.viewE? h = some (.app f a)) (hf : f < h) (ha : a < h)
    (h1 : clEnterF2 d vs f c st = some (f, st1)) (h2 : clEnterF2 d vs a c st1 = some (a, st2)) (hwf : st2.WF)
    (hx : Ext st st2) : clGoF2 d vs h c st = some (h, st2) := by
  rw [cl_app_run hv hf ha h1 h2]; exact internE2_self hv hwf hx

theorem cl_lam_same {d : Nat} {vs : List Handle} {st st1 st2 : Store} {h ty b : Handle} {c : Nat}
    (hv : st.viewE? h = some (.lam ty b)) (ht : ty < h) (hb : b < h) (hc1 : c + 1 < absLim)
    (h1 : clEnterF2 d vs ty c st = some (ty, st1)) (h2 : clEnterF2 d vs b (c + 1) st1 = some (b, st2)) (hwf : st2.WF)
    (hx : Ext st st2) : clGoF2 d vs h c st = some (h, st2) := by
  rw [cl_lam_run hv ht hb hc1 h1 h2]; exact internE2_self hv hwf hx

theorem cl_forallE_same {d : Nat} {vs : List Handle} {st st1 st2 : Store} {h ty b : Handle} {c : Nat}
    (hv : st.viewE? h = some (.forallE ty b)) (ht : ty < h) (hb : b < h) (hc1 : c + 1 < absLim)
    (h1 : clEnterF2 d vs ty c st = some (ty, st1)) (h2 : clEnterF2 d vs b (c + 1) st1 = some (b, st2)) (hwf : st2.WF)
    (hx : Ext st st2) : clGoF2 d vs h c st = some (h, st2) := by
  rw [cl_forallE_run hv ht hb hc1 h1 h2]; exact internE2_self hv hwf hx

theorem cl_letE_same {d : Nat} {vs : List Handle} {st st1 st2 st3 : Store} {h ty x b : Handle} {c : Nat}
    (hv : st.viewE? h = some (.letE ty x b)) (ht : ty < h) (hx' : x < h) (hb : b < h) (hc1 : c + 1 < absLim)
    (h1 : clEnterF2 d vs ty c st = some (ty, st1)) (h2 : clEnterF2 d vs x c st1 = some (x, st2))
    (h3 : clEnterF2 d vs b (c + 1) st2 = some (b, st3)) (hwf : st3.WF) (hx : Ext st st3) :
    clGoF2 d vs h c st = some (h, st3) := by
  rw [cl_letE_run hv ht hx' hb hc1 h1 h2 h3]; exact internE2_self hv hwf hx

theorem cl_proj_same {d : Nat} {vs : List Handle} {st st1 : Store} {h sn e : Handle} {i c : Nat}
    (hv : st.viewE? h = some (.proj sn i e)) (he : e < h) (h1 : clEnterF2 d vs e c st = some (e, st1))
    (hwf : st1.WF) (hx : Ext st st1) : clGoF2 d vs h c st = some (h, st1) := by
  rw [cl_proj_run hv he h1]; exact internE2_self hv hwf hx

end CtxGo

end ConLecheX86.F2.Prove.Walk
