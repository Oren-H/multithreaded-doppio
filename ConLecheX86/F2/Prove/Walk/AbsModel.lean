import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.Prove.Walk.AbsModel
import ConLecheX86.M3a.Abstract
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.Prove.F7.LeafGuardC
import ConLecheX86.Prove.F7.LeafModel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

/-- The intern at the end of a descent. -/
theorem pol_internW {W : SWalk} (F : WalkFacts W) {s : WS} {v : NodeE} (hv : (Node.e v).chunk2 = false)
    (hm : MValidW W s) (hwf : s.st.WF)
    (hfin : ∀ r st', s.st.internE2 v = some (r, st') → st'.WF) :
    PolOKW W (s.internF2 v) (s.st.internE2 v) := by
  cases hi : s.internF2 v with
  | none =>
    have hn : s.st.internE2 v = none := by
      unfold WS.internF2 at hi
      simp only [ConLecheX86.Model.Store.internEC2, ConLecheX86.Model.Store.internE2,
        ConLecheX86.Model.Store.internC2_fixed hv] at hi ⊢
      split at hi
      · cases hi
      · assumption
    exact ⟨by rw [hn]; rfl, fun _ _ h => nomatch h⟩
  | some p =>
    obtain ⟨r, s'⟩ := p
    obtain ⟨st', hst0, rfl⟩ := WS.intern_eqF2 hi
    have hst : s.st.internE2 v = some (r, st') := by
      simp only [ConLecheX86.Model.Store.internEC2, ConLecheX86.Model.Store.internE2,
        ConLecheX86.Model.Store.internC2_fixed hv] at hst0 ⊢
      exact hst0
    refine ⟨by rw [hst]; rfl, fun r' s'' h => ?_⟩
    cases h
    exact MValidW.mono F hm hwf (internE_ext hwf hst) (hfin r st' hst)

/-! ## `abstract1`: the memo-free walk -/

mutual

/-- `enter` of the memo-free `abstract1` walk: the fvar cutoff, else the walk. -/
def aw1E (d : Nat) (x : Handle) (k : Nat) (st : Store) : Option (Handle × Store) :=
  if absCut st d x then some (x, st) else aw1 d x k st
termination_by (x, 1)

/-- The memo-free `abstract1` walk on a node past the cutoff: `abs1Go` with no memo, on stores. -/
def aw1 (d : Nat) (h : Handle) (k : Nat) (st : Store) : Option (Handle × Store) :=
  match st.viewE? h with
  | none => none
  | some (.fvar idx _) => if idx = d then st.internE2 (.bvar k) else some (h, st)
  | some (.bvar _) | some (.sort _) | some (.const ..) | some (.natLit _) | some (.strLit _) =>
    some (h, st)
  | some (.app f a) =>
    if hf : f < h then if ha : a < h then
        match aw1E d f k st with
        | none => none
        | some (f', st) =>
        match aw1E d a k st with
        | none => none
        | some (a', st) => st.internE2 (.app f' a')
    else none else none
  | some (.lam ty b) =>
    if ht : ty < h then if hb : b < h then if k + 1 < absLim then
        match aw1E d ty k st with
        | none => none
        | some (ty', st) =>
        match aw1E d b (k + 1) st with
        | none => none
        | some (b', st) => st.internE2 (.lam ty' b')
    else none else none else none
  | some (.forallE ty b) =>
    if ht : ty < h then if hb : b < h then if k + 1 < absLim then
        match aw1E d ty k st with
        | none => none
        | some (ty', st) =>
        match aw1E d b (k + 1) st with
        | none => none
        | some (b', st) => st.internE2 (.forallE ty' b')
    else none else none else none
  | some (.letE ty x b) =>
    if ht : ty < h then if hx : x < h then if hb : b < h then if k + 1 < absLim then
        match aw1E d ty k st with
        | none => none
        | some (ty', st) =>
        match aw1E d x k st with
        | none => none
        | some (x', st) =>
        match aw1E d b (k + 1) st with
        | none => none
        | some (b', st) => st.internE2 (.letE ty' x' b')
    else none else none else none else none
  | some (.proj sn i e) =>
    if he : e < h then
        match aw1E d e k st with
        | none => none
        | some (e', st) => st.internE2 (.proj sn i e')
    else none
termination_by (h, 0)

end

/-- Every memo entry of an `abstract1` walk state is stable. -/
abbrev MValid1 (d : Nat) := MValidW (aw1 d)
/-- An `abstract1` step gives `aw1`'s answer and keeps its memo stable. -/
abbrev PolOK1 (d : Nat) := PolOKW (aw1 d)

/-! ### `aw1` keeps `WF`, grows the store, and its result decodes -/

theorem aw1_grows (d : Nat) : ∀ (h : Handle) (c : Nat) (st : Store) (r : Handle) (st1 : Store),
    st.WF → (st.decodeE h).isSome → aw1 d h c st = some (r, st1) → GrowsTo st r st1 := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → ∀ (c : Nat) (st : Store) (r : Handle) (st1 : Store),
      st.WF → (st.decodeE x).isSome → aw1E d x c st = some (r, st1) → GrowsTo st r st1 := by
    intro x hx c st r st1 hwf hd hrun
    rw [aw1E] at hrun
    split at hrun
    · cases hrun; exact GrowsTo.refl hwf hd
    · exact ih x hx c st r st1 hwf hd hrun
  intro c st r st1 hwf hd hrun
  obtain ⟨v, hv⟩ := view_of_isSome hd
  rw [aw1, hv] at hrun
  cases v with
  | fvar idx _ =>
    simp only at hrun
    split at hrun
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
        cases h1 : aw1E d f c st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨f', st₁⟩ := p1
          rw [h1] at hrun
          simp only at hrun
          obtain ⟨w1, x1, d1⟩ := henter f hf c st f' st₁ hwf kf h1
          cases h2 : aw1E d a c st₁ with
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
        · cases h1 : aw1E d t c st with
          | none => rw [h1] at hrun; cases hrun
          | some p1 =>
            obtain ⟨t', st₁⟩ := p1
            rw [h1] at hrun
            simp only at hrun
            obtain ⟨w1, x1, d1⟩ := henter t ht c st t' st₁ hwf kt h1
            cases h2 : aw1E d b (c + 1) st₁ with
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
        · cases h1 : aw1E d t c st with
          | none => rw [h1] at hrun; cases hrun
          | some p1 =>
            obtain ⟨t', st₁⟩ := p1
            rw [h1] at hrun
            simp only at hrun
            obtain ⟨w1, x1, d1⟩ := henter t ht c st t' st₁ hwf kt h1
            cases h2 : aw1E d b (c + 1) st₁ with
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
          · cases h1 : aw1E d t c st with
            | none => rw [h1] at hrun; cases hrun
            | some p1 =>
              obtain ⟨t', st₁⟩ := p1
              rw [h1] at hrun
              simp only at hrun
              obtain ⟨w1, x1, d1⟩ := henter t ht c st t' st₁ hwf kt h1
              cases h2 : aw1E d x c st₁ with
              | none => rw [h2] at hrun; cases hrun
              | some p2 =>
                obtain ⟨x', st₂⟩ := p2
                rw [h2] at hrun
                simp only at hrun
                obtain ⟨w2, x2, d2⟩ := henter x hx c st₁ x' st₂ w1 (isSome_ext x1 kx) h2
                cases h3 : aw1E d b (c + 1) st₂ with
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
      cases h1 : aw1E d e c st with
      | none => rw [h1] at hrun; cases hrun
      | some p1 =>
        obtain ⟨e', st₁⟩ := p1
        rw [h1] at hrun
        simp only at hrun
        obtain ⟨w1, x1, d1⟩ := henter e he c st e' st₁ hwf ke h1
        obtain ⟨w2, x2, d2⟩ := GrowsTo.intern w1 hrun ⟨isSomeN_ext x1 kn, d1⟩
        exact ⟨w2, x1.trans x2, d2⟩
    · cases hrun

theorem aw1E_grows (d : Nat) {x : Handle} {c : Nat} {st : Store} {r : Handle} {st1 : Store}
    (hwf : st.WF) (hd : (st.decodeE x).isSome) (hrun : aw1E d x c st = some (r, st1)) : GrowsTo st r st1 := by
  rw [aw1E] at hrun
  split at hrun
  · cases hrun; exact GrowsTo.refl hwf hd
  · exact aw1_grows d x c st r st1 hwf hd hrun

theorem aw1_rewalk (d : Nat) : ∀ (h : Handle) (c : Nat) (st : Store) (r : Handle) (st1 : Store),
    st.WF → (st.decodeE h).isSome → aw1 d h c st = some (r, st1) →
    ∀ st2 : Store, Ext st1 st2 → st2.WF → aw1 d h c st2 = some (r, st2) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → ∀ (c : Nat) (st : Store) (r : Handle) (st1 : Store),
      st.WF → (st.decodeE x).isSome → aw1E d x c st = some (r, st1) →
      ∀ st2 : Store, Ext st1 st2 → st2.WF → aw1E d x c st2 = some (r, st2) := by
    intro x hx c st r st1 hwf hd hrun st2 hx2 hwf2
    obtain ⟨v, hv⟩ := view_of_isSome hd
    rw [aw1E] at hrun ⊢
    split at hrun
    · rename_i hcut
      cases hrun
      rw [absCut_ext hwf hx2 hv hd d, ite_eq_left hcut]
    · rename_i hcut
      have hg := aw1_grows d x c st r st1 hwf hd hrun
      rw [absCut_ext hwf (hg.2.1.trans hx2) hv hd d, ite_eq_right hcut]
      exact ih x hx c st r st1 hwf hd hrun st2 hx2 hwf2
  intro c st r st1 hwf hd hrun st2 hx2 hwf2
  have hg := aw1_grows d h c st r st1 hwf hd hrun
  have hx02 : Ext st st2 := hg.2.1.trans hx2
  obtain ⟨v, hv⟩ := view_of_isSome hd
  have hv2 := hx02.viewE? hv
  rw [aw1, hv] at hrun
  rw [aw1, hv2]
  cases v with
  | fvar idx _ =>
    simp only at hrun ⊢
    split at hrun
    · rename_i hci
      rw [ite_eq_left hci]
      exact internE_found hwf2 hx2 (internE_node hwf hrun)
    · rename_i hci
      cases hrun
      rw [ite_eq_right hci]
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
        cases h1 : aw1E d f c st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨f', st₁⟩ := p1
          rw [h1] at hrun
          simp only at hrun
          have g1 := aw1E_grows d hwf kf h1
          cases h2 : aw1E d a c st₁ with
          | none => rw [h2] at hrun; cases hrun
          | some p2 =>
            obtain ⟨a', st₂⟩ := p2
            rw [h2] at hrun
            simp only at hrun
            have g2 := aw1E_grows d g1.1 (isSome_ext g1.2.1 ka) h2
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
          cases h1 : aw1E d t c st with
          | none => rw [h1] at hrun; cases hrun
          | some p1 =>
            obtain ⟨t', st₁⟩ := p1
            rw [h1] at hrun
            simp only at hrun
            have g1 := aw1E_grows d hwf kt h1
            cases h2 : aw1E d b (c + 1) st₁ with
            | none => rw [h2] at hrun; cases hrun
            | some p2 =>
              obtain ⟨b', st₂⟩ := p2
              rw [h2] at hrun
              simp only at hrun
              have g2 := aw1E_grows d g1.1 (isSome_ext g1.2.1 kb) h2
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
          cases h1 : aw1E d t c st with
          | none => rw [h1] at hrun; cases hrun
          | some p1 =>
            obtain ⟨t', st₁⟩ := p1
            rw [h1] at hrun
            simp only at hrun
            have g1 := aw1E_grows d hwf kt h1
            cases h2 : aw1E d b (c + 1) st₁ with
            | none => rw [h2] at hrun; cases hrun
            | some p2 =>
              obtain ⟨b', st₂⟩ := p2
              rw [h2] at hrun
              simp only at hrun
              have g2 := aw1E_grows d g1.1 (isSome_ext g1.2.1 kb) h2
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
            cases h1 : aw1E d t c st with
            | none => rw [h1] at hrun; cases hrun
            | some p1 =>
              obtain ⟨t', st₁⟩ := p1
              rw [h1] at hrun
              simp only at hrun
              have g1 := aw1E_grows d hwf kt h1
              cases h2 : aw1E d x c st₁ with
              | none => rw [h2] at hrun; cases hrun
              | some p2 =>
                obtain ⟨x', st₂⟩ := p2
                rw [h2] at hrun
                simp only at hrun
                have g2 := aw1E_grows d g1.1 (isSome_ext g1.2.1 kx) h2
                cases h3 : aw1E d b (c + 1) st₂ with
                | none => rw [h3] at hrun; cases hrun
                | some p3 =>
                  obtain ⟨b', st₃⟩ := p3
                  rw [h3] at hrun
                  simp only at hrun
                  have g3 := aw1E_grows d g2.1 (isSome_ext (g1.2.1.trans g2.2.1) kb) h3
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
      cases h1 : aw1E d e c st with
      | none => rw [h1] at hrun; cases hrun
      | some p1 =>
        obtain ⟨e', st₁⟩ := p1
        rw [h1] at hrun
        simp only at hrun
        have g1 := aw1E_grows d hwf ke h1
        have x2 := internE_ext g1.1 hrun
        rw [henter e he c st e' st₁ hwf ke h1 st2 (x2.trans hx2) hwf2]
        simp only
        exact internE_found hwf2 hx2 (internE_node g1.1 hrun)
    · cases hrun

/-- A run of `aw1` that succeeded starts at a node. -/
theorem isSome_of_aw1 {d : Nat} {h : Handle} {c : Nat} {st : Store} {p : Handle × Store}
    (hwf : st.WF) (hrun : aw1 d h c st = some p) : (st.decodeE h).isSome := by
  cases hv : st.viewE? h with
  | none => rw [aw1, hv] at hrun; cases hrun
  | some v => exact decodeE_isSome_view hwf hv

/-- The run facts of `aw1`. -/
theorem aw1_facts (d : Nat) : WalkFacts (aw1 d) :=
  ⟨aw1_grows d, aw1_rewalk d, fun _ _ _ _ hwf hrun => isSome_of_aw1 hwf hrun⟩

/-- **`abs1Go p` with a stable memo gives `aw1`'s handle and store, for every memo policy `p`**, and its memo
stays stable. -/
theorem abs1Go_policy (p : MemoPolicy) (d : Nat) : ∀ (h : Handle) (c : Nat) (s : WS),
    s.st.WF → (s.st.decodeE h).isSome → MValid1 d s →
    PolOK1 d (abs1GoF2 p d h c s) (aw1 d h c s.st) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have F := aw1_facts d
  have henter : ∀ x, x < h → ∀ (c : Nat) (s : WS), s.st.WF → (s.st.decodeE x).isSome → MValid1 d s →
      PolOK1 d (abs1EnterF2 p d x c s) (aw1E d x c s.st) := by
    intro x hx c s hwf hd hm
    rw [abs1EnterF2, aw1E]
    split
    · exact ⟨rfl, fun r s' he => by cases he; exact hm⟩
    · exact ih x hx c s hwf hd hm
  intro c s hwf hd hm
  obtain ⟨v, hv⟩ := view_of_isSome hd
  have leaf : PolOK1 d (some (h, s)) (some (h, s.st)) := ⟨rfl, fun r s' he => by cases he; exact hm⟩
  have nn : PolOK1 d none none := ⟨rfl, fun _ _ he => nomatch he⟩
  rw [abs1GoF2, hv]
  cases v with
  | fvar idx _ =>
    rw [aw1, hv]
    simp only
    by_cases hci : idx = d
    · rw [ite_eq_left hci, ite_eq_left hci]
      exact pol_internW F rfl hm hwf (fun r st' hi => (GrowsTo.intern hwf hi trivial).1)
    · rw [ite_eq_right hci, ite_eq_right hci]; exact leaf
  | bvar _ => rw [aw1, hv]; exact leaf
  | sort _ => rw [aw1, hv]; exact leaf
  | const _ _ => rw [aw1, hv]; exact leaf
  | natLit _ => rw [aw1, hv]; exact leaf
  | strLit _ => rw [aw1, hv]; exact leaf
  | app f a =>
    obtain ⟨kf, ka⟩ := kids_app hwf hv
    simp only
    by_cases hf : f < h
    · by_cases ha : a < h
      · rw [dite_eq_left hf, dite_eq_left ha]
        refine withMemo_polW F hwf hd hm ?_
        rw [aw1, hv]; simp only; rw [dite_eq_left hf, dite_eq_left ha]
        have e1 := henter f hf c s hwf kf hm
        cases h1 : abs1EnterF2 p d f c s with
        | none => simp only; rw [PolOKW.none_iff e1 h1]; exact nn
        | some q1 =>
          obtain ⟨f', s1⟩ := q1
          obtain ⟨l12, m1⟩ := PolOKW.some_eq e1 h1
          simp only; rw [l12]; simp only
          have g1 := aw1E_grows d hwf kf l12
          have e2 := henter a ha c s1 g1.1 (isSome_ext g1.2.1 ka) m1
          cases h2 : abs1EnterF2 p d a c s1 with
          | none => simp only; rw [PolOKW.none_iff e2 h2]; exact nn
          | some q2 =>
            obtain ⟨a', s2⟩ := q2
            obtain ⟨l2, m2⟩ := PolOKW.some_eq e2 h2
            simp only; rw [l2]; simp only
            have g2 := aw1E_grows d g1.1 (isSome_ext g1.2.1 ka) l2
            exact pol_internW F rfl m2 g2.1
              (fun r st' hi => (GrowsTo.intern g2.1 hi ⟨isSome_ext g2.2.1 g1.2.2, g2.2.2⟩).1)
      · rw [dite_eq_left hf, dite_eq_right ha, aw1, hv]; simp only; rw [dite_eq_left hf, dite_eq_right ha]
        exact nn
    · rw [dite_eq_right hf, aw1, hv]; simp only; rw [dite_eq_right hf]; exact nn
  | lam t b =>
    obtain ⟨kt, kb⟩ := kids_lam hwf hv
    simp only
    by_cases ht : t < h
    · by_cases hb : b < h
      · by_cases hc : c + 1 < absLim
        · rw [dite_eq_left ht, dite_eq_left hb, ite_eq_left hc]
          refine withMemo_polW F hwf hd hm ?_
          rw [aw1, hv]; simp only; rw [dite_eq_left ht, dite_eq_left hb, ite_eq_left hc]
          have e1 := henter t ht c s hwf kt hm
          cases h1 : abs1EnterF2 p d t c s with
          | none => simp only; rw [PolOKW.none_iff e1 h1]; exact nn
          | some q1 =>
            obtain ⟨t', s1⟩ := q1
            obtain ⟨l12, m1⟩ := PolOKW.some_eq e1 h1
            simp only; rw [l12]; simp only
            have g1 := aw1E_grows d hwf kt l12
            have e2 := henter b hb (c + 1) s1 g1.1 (isSome_ext g1.2.1 kb) m1
            cases h2 : abs1EnterF2 p d b (c + 1) s1 with
            | none => simp only; rw [PolOKW.none_iff e2 h2]; exact nn
            | some q2 =>
              obtain ⟨b', s2⟩ := q2
              obtain ⟨l2, m2⟩ := PolOKW.some_eq e2 h2
              simp only; rw [l2]; simp only
              have g2 := aw1E_grows d g1.1 (isSome_ext g1.2.1 kb) l2
              exact pol_internW F rfl m2 g2.1
                (fun r st' hi => (GrowsTo.intern g2.1 hi ⟨isSome_ext g2.2.1 g1.2.2, g2.2.2⟩).1)
        · rw [dite_eq_left ht, dite_eq_left hb, ite_eq_right hc, aw1, hv]; simp only
          rw [dite_eq_left ht, dite_eq_left hb, ite_eq_right hc]
          exact nn
      · rw [dite_eq_left ht, dite_eq_right hb, aw1, hv]; simp only; rw [dite_eq_left ht, dite_eq_right hb]
        exact nn
    · rw [dite_eq_right ht, aw1, hv]; simp only; rw [dite_eq_right ht]; exact nn
  | forallE t b =>
    obtain ⟨kt, kb⟩ := kids_forallE hwf hv
    simp only
    by_cases ht : t < h
    · by_cases hb : b < h
      · by_cases hc : c + 1 < absLim
        · rw [dite_eq_left ht, dite_eq_left hb, ite_eq_left hc]
          refine withMemo_polW F hwf hd hm ?_
          rw [aw1, hv]; simp only; rw [dite_eq_left ht, dite_eq_left hb, ite_eq_left hc]
          have e1 := henter t ht c s hwf kt hm
          cases h1 : abs1EnterF2 p d t c s with
          | none => simp only; rw [PolOKW.none_iff e1 h1]; exact nn
          | some q1 =>
            obtain ⟨t', s1⟩ := q1
            obtain ⟨l12, m1⟩ := PolOKW.some_eq e1 h1
            simp only; rw [l12]; simp only
            have g1 := aw1E_grows d hwf kt l12
            have e2 := henter b hb (c + 1) s1 g1.1 (isSome_ext g1.2.1 kb) m1
            cases h2 : abs1EnterF2 p d b (c + 1) s1 with
            | none => simp only; rw [PolOKW.none_iff e2 h2]; exact nn
            | some q2 =>
              obtain ⟨b', s2⟩ := q2
              obtain ⟨l2, m2⟩ := PolOKW.some_eq e2 h2
              simp only; rw [l2]; simp only
              have g2 := aw1E_grows d g1.1 (isSome_ext g1.2.1 kb) l2
              exact pol_internW F rfl m2 g2.1
                (fun r st' hi => (GrowsTo.intern g2.1 hi ⟨isSome_ext g2.2.1 g1.2.2, g2.2.2⟩).1)
        · rw [dite_eq_left ht, dite_eq_left hb, ite_eq_right hc, aw1, hv]; simp only
          rw [dite_eq_left ht, dite_eq_left hb, ite_eq_right hc]
          exact nn
      · rw [dite_eq_left ht, dite_eq_right hb, aw1, hv]; simp only; rw [dite_eq_left ht, dite_eq_right hb]
        exact nn
    · rw [dite_eq_right ht, aw1, hv]; simp only; rw [dite_eq_right ht]; exact nn
  | letE t x b =>
    obtain ⟨kt, kx, kb⟩ := kids_letE hwf hv
    simp only
    by_cases ht : t < h
    · by_cases hx : x < h
      · by_cases hb : b < h
        · by_cases hc : c + 1 < absLim
          · rw [dite_eq_left ht, dite_eq_left hx, dite_eq_left hb, ite_eq_left hc]
            refine withMemo_polW F hwf hd hm ?_
            rw [aw1, hv]; simp only; rw [dite_eq_left ht, dite_eq_left hx, dite_eq_left hb, ite_eq_left hc]
            have e1 := henter t ht c s hwf kt hm
            cases h1 : abs1EnterF2 p d t c s with
            | none => simp only; rw [PolOKW.none_iff e1 h1]; exact nn
            | some q1 =>
              obtain ⟨t', s1⟩ := q1
              obtain ⟨l12, m1⟩ := PolOKW.some_eq e1 h1
              simp only; rw [l12]; simp only
              have g1 := aw1E_grows d hwf kt l12
              have e2 := henter x hx c s1 g1.1 (isSome_ext g1.2.1 kx) m1
              cases h2 : abs1EnterF2 p d x c s1 with
              | none => simp only; rw [PolOKW.none_iff e2 h2]; exact nn
              | some q2 =>
                obtain ⟨x', s2⟩ := q2
                obtain ⟨l2, m2⟩ := PolOKW.some_eq e2 h2
                simp only; rw [l2]; simp only
                have g2 := aw1E_grows d g1.1 (isSome_ext g1.2.1 kx) l2
                have e3 := henter b hb (c + 1) s2 g2.1 (isSome_ext (g1.2.1.trans g2.2.1) kb) m2
                cases h3 : abs1EnterF2 p d b (c + 1) s2 with
                | none => simp only; rw [PolOKW.none_iff e3 h3]; exact nn
                | some q3 =>
                  obtain ⟨b', s3⟩ := q3
                  obtain ⟨l3, m3⟩ := PolOKW.some_eq e3 h3
                  simp only; rw [l3]; simp only
                  have g3 := aw1E_grows d g2.1 (isSome_ext (g1.2.1.trans g2.2.1) kb) l3
                  exact pol_internW F rfl m3 g3.1 (fun r st' hi => (GrowsTo.intern g3.1 hi
                    ⟨isSome_ext (g2.2.1.trans g3.2.1) g1.2.2, isSome_ext g3.2.1 g2.2.2, g3.2.2⟩).1)
          · rw [dite_eq_left ht, dite_eq_left hx, dite_eq_left hb, ite_eq_right hc, aw1, hv]; simp only
            rw [dite_eq_left ht, dite_eq_left hx, dite_eq_left hb, ite_eq_right hc]; exact nn
        · rw [dite_eq_left ht, dite_eq_left hx, dite_eq_right hb, aw1, hv]; simp only
          rw [dite_eq_left ht, dite_eq_left hx, dite_eq_right hb]
          exact nn
      · rw [dite_eq_left ht, dite_eq_right hx, aw1, hv]; simp only; rw [dite_eq_left ht, dite_eq_right hx]
        exact nn
    · rw [dite_eq_right ht, aw1, hv]; simp only; rw [dite_eq_right ht]; exact nn
  | proj sn i e =>
    obtain ⟨kn, ke⟩ := kids_proj hwf hv
    simp only
    by_cases he : e < h
    · rw [dite_eq_left he]
      refine withMemo_polW F hwf hd hm ?_
      rw [aw1, hv]; simp only; rw [dite_eq_left he]
      have e1 := henter e he c s hwf ke hm
      cases h1 : abs1EnterF2 p d e c s with
      | none => simp only; rw [PolOKW.none_iff e1 h1]; exact nn
      | some q1 =>
        obtain ⟨e', s1⟩ := q1
        obtain ⟨l12, m1⟩ := PolOKW.some_eq e1 h1
        simp only; rw [l12]; simp only
        have g1 := aw1E_grows d hwf ke l12
        exact pol_internW F rfl m1 g1.1
          (fun r st' hi => (GrowsTo.intern g1.1 hi ⟨isSomeN_ext g1.2.1 kn, g1.2.2⟩).1)
    · rw [dite_eq_right he, aw1, hv]; simp only; rw [dite_eq_right he]; exact nn

/-! ### The top: `abs1W` does not depend on the memo policy -/

/-- The `abstract1` walk from an empty memo, read as handle and store, is the memo-free walk. -/
theorem abs1Go_top (p : MemoPolicy) {st : Store} (hwf : st.WF) {e : Handle} (hd : (st.decodeE e).isSome)
    (d k : Nat) :
    (match abs1GoF2 p d e k { st := st } with
     | some (r, w) => some (r, w.st)
     | none => none) = aw1 d e k st := by
  have h := (abs1Go_policy p d e k { st := st } hwf hd (MValidW.empty _ st)).1
  rw [← h]; rcases abs1GoF2 p d e k { st := st } with _ | ⟨r, w⟩ <;> rfl

/-- **`abs1W` with any memo policy is the memo-free walk** (handle AND store): the cutoff, the cursor bound,
then `aw1`. -/
theorem abs1W_eq (p : MemoPolicy) {st : Store} (hwf : st.WF) {e : Handle} (hd : (st.decodeE e).isSome)
    (d k : Nat) :
    abs1WF2 p st e d k = if absCut st d e then some (e, st) else if k < absLim ∧ d < 2 ^ 28 then aw1 d e k st else none := by
  unfold abs1WF2
  by_cases h1 : absCut st d e = true
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : k < absLim ∧ d < 2 ^ 28
    · rw [ite_eq_left h2, ite_eq_left h2]; exact abs1Go_top p hwf hd d k
    · rw [ite_eq_right h2, ite_eq_right h2]

/-- Any two memo policies give the same `abstract1`. -/
theorem abs1W_policy_indep (p q : MemoPolicy) {st : Store} (hwf : st.WF) {e : Handle}
    (hd : (st.decodeE e).isSome) (d k : Nat) :
    abs1WF2 p st e d k = abs1WF2 q st e d k := by
  rw [abs1W_eq p hwf hd, abs1W_eq q hwf hd]

/-! ## `abstractRange`: the memo-free walk -/

mutual

/-- `enter` of the memo-free `abstractRange` walk: the fvar cutoff, else the walk. -/
def awrE (d k : Nat) (x : Handle) (c : Nat) (st : Store) : Option (Handle × Store) :=
  if absCut st d x then some (x, st) else awr d k x c st
termination_by (x, 1)

/-- The memo-free `abstractRange` walk on a node past the cutoff: `absRangeGo` with no memo, on stores. -/
def awr (d k : Nat) (h : Handle) (c : Nat) (st : Store) : Option (Handle × Store) :=
  match st.viewE? h with
  | none => none
  | some (.fvar idx _) =>
    if d ≤ idx ∧ idx < d + k then st.internE2 (.bvar (c + (d + k - 1 - idx))) else some (h, st)
  | some (.bvar _) | some (.sort _) | some (.const ..) | some (.natLit _) | some (.strLit _) =>
    some (h, st)
  | some (.app f a) =>
    if hf : f < h then if ha : a < h then
        match awrE d k f c st with
        | none => none
        | some (f', st) =>
        match awrE d k a c st with
        | none => none
        | some (a', st) => st.internE2 (.app f' a')
    else none else none
  | some (.lam ty b) =>
    if ht : ty < h then if hb : b < h then if c + 1 < absLim then
        match awrE d k ty c st with
        | none => none
        | some (ty', st) =>
        match awrE d k b (c + 1) st with
        | none => none
        | some (b', st) => st.internE2 (.lam ty' b')
    else none else none else none
  | some (.forallE ty b) =>
    if ht : ty < h then if hb : b < h then if c + 1 < absLim then
        match awrE d k ty c st with
        | none => none
        | some (ty', st) =>
        match awrE d k b (c + 1) st with
        | none => none
        | some (b', st) => st.internE2 (.forallE ty' b')
    else none else none else none
  | some (.letE ty x b) =>
    if ht : ty < h then if hx : x < h then if hb : b < h then if c + 1 < absLim then
        match awrE d k ty c st with
        | none => none
        | some (ty', st) =>
        match awrE d k x c st with
        | none => none
        | some (x', st) =>
        match awrE d k b (c + 1) st with
        | none => none
        | some (b', st) => st.internE2 (.letE ty' x' b')
    else none else none else none else none
  | some (.proj sn i e) =>
    if he : e < h then
        match awrE d k e c st with
        | none => none
        | some (e', st) => st.internE2 (.proj sn i e')
    else none
termination_by (h, 0)

end

/-- A memo entry of `abstractRange` (fvar range `d`, `k`) is stable. -/
abbrev StableR (d k : Nat) := StableW (awr d k)
/-- Every memo entry of an `abstractRange` walk state is stable. -/
abbrev MValidR (d k : Nat) := MValidW (awr d k)
/-- An `abstractRange` step gives `awr`'s answer and keeps its memo stable. -/
abbrev PolOKR (d k : Nat) := PolOKW (awr d k)

theorem awr_grows (d k : Nat) : ∀ (h : Handle) (c : Nat) (st : Store) (r : Handle) (st1 : Store),
    st.WF → (st.decodeE h).isSome → awr d k h c st = some (r, st1) → GrowsTo st r st1 := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → ∀ (c : Nat) (st : Store) (r : Handle) (st1 : Store),
      st.WF → (st.decodeE x).isSome → awrE d k x c st = some (r, st1) → GrowsTo st r st1 := by
    intro x hx c st r st1 hwf hd hrun
    rw [awrE] at hrun
    split at hrun
    · cases hrun; exact GrowsTo.refl hwf hd
    · exact ih x hx c st r st1 hwf hd hrun
  intro c st r st1 hwf hd hrun
  obtain ⟨v, hv⟩ := view_of_isSome hd
  rw [awr, hv] at hrun
  cases v with
  | fvar idx _ =>
    simp only at hrun
    split at hrun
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
                obtain ⟨w2, x2, d2⟩ := henter x hx c st₁ x' st₂ w1 (isSome_ext x1 kx) h2
                cases h3 : awrE d k b (c + 1) st₂ with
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
      cases h1 : awrE d k e c st with
      | none => rw [h1] at hrun; cases hrun
      | some p1 =>
        obtain ⟨e', st₁⟩ := p1
        rw [h1] at hrun
        simp only at hrun
        obtain ⟨w1, x1, d1⟩ := henter e he c st e' st₁ hwf ke h1
        obtain ⟨w2, x2, d2⟩ := GrowsTo.intern w1 hrun ⟨isSomeN_ext x1 kn, d1⟩
        exact ⟨w2, x1.trans x2, d2⟩
    · cases hrun

theorem awrE_grows (d k : Nat) {x : Handle} {c : Nat} {st : Store} {r : Handle} {st1 : Store}
    (hwf : st.WF) (hd : (st.decodeE x).isSome) (hrun : awrE d k x c st = some (r, st1)) : GrowsTo st r st1 := by
  rw [awrE] at hrun
  split at hrun
  · cases hrun; exact GrowsTo.refl hwf hd
  · exact awr_grows d k x c st r st1 hwf hd hrun

theorem awr_rewalk (d k : Nat) : ∀ (h : Handle) (c : Nat) (st : Store) (r : Handle) (st1 : Store),
    st.WF → (st.decodeE h).isSome → awr d k h c st = some (r, st1) →
    ∀ st2 : Store, Ext st1 st2 → st2.WF → awr d k h c st2 = some (r, st2) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → ∀ (c : Nat) (st : Store) (r : Handle) (st1 : Store),
      st.WF → (st.decodeE x).isSome → awrE d k x c st = some (r, st1) →
      ∀ st2 : Store, Ext st1 st2 → st2.WF → awrE d k x c st2 = some (r, st2) := by
    intro x hx c st r st1 hwf hd hrun st2 hx2 hwf2
    obtain ⟨v, hv⟩ := view_of_isSome hd
    rw [awrE] at hrun ⊢
    split at hrun
    · rename_i hcut
      cases hrun
      rw [absCut_ext hwf hx2 hv hd d, ite_eq_left hcut]
    · rename_i hcut
      have hg := awr_grows d k x c st r st1 hwf hd hrun
      rw [absCut_ext hwf (hg.2.1.trans hx2) hv hd d, ite_eq_right hcut]
      exact ih x hx c st r st1 hwf hd hrun st2 hx2 hwf2
  intro c st r st1 hwf hd hrun st2 hx2 hwf2
  have hg := awr_grows d k h c st r st1 hwf hd hrun
  have hx02 : Ext st st2 := hg.2.1.trans hx2
  obtain ⟨v, hv⟩ := view_of_isSome hd
  have hv2 := hx02.viewE? hv
  rw [awr, hv] at hrun
  rw [awr, hv2]
  cases v with
  | fvar idx _ =>
    simp only at hrun ⊢
    split at hrun
    · rename_i hci
      rw [ite_eq_left hci]
      exact internE_found hwf2 hx2 (internE_node hwf hrun)
    · rename_i hci
      cases hrun
      rw [ite_eq_right hci]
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
        cases h1 : awrE d k f c st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨f', st₁⟩ := p1
          rw [h1] at hrun
          simp only at hrun
          have g1 := awrE_grows d k hwf kf h1
          cases h2 : awrE d k a c st₁ with
          | none => rw [h2] at hrun; cases hrun
          | some p2 =>
            obtain ⟨a', st₂⟩ := p2
            rw [h2] at hrun
            simp only at hrun
            have g2 := awrE_grows d k g1.1 (isSome_ext g1.2.1 ka) h2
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
          cases h1 : awrE d k t c st with
          | none => rw [h1] at hrun; cases hrun
          | some p1 =>
            obtain ⟨t', st₁⟩ := p1
            rw [h1] at hrun
            simp only at hrun
            have g1 := awrE_grows d k hwf kt h1
            cases h2 : awrE d k b (c + 1) st₁ with
            | none => rw [h2] at hrun; cases hrun
            | some p2 =>
              obtain ⟨b', st₂⟩ := p2
              rw [h2] at hrun
              simp only at hrun
              have g2 := awrE_grows d k g1.1 (isSome_ext g1.2.1 kb) h2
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
          cases h1 : awrE d k t c st with
          | none => rw [h1] at hrun; cases hrun
          | some p1 =>
            obtain ⟨t', st₁⟩ := p1
            rw [h1] at hrun
            simp only at hrun
            have g1 := awrE_grows d k hwf kt h1
            cases h2 : awrE d k b (c + 1) st₁ with
            | none => rw [h2] at hrun; cases hrun
            | some p2 =>
              obtain ⟨b', st₂⟩ := p2
              rw [h2] at hrun
              simp only at hrun
              have g2 := awrE_grows d k g1.1 (isSome_ext g1.2.1 kb) h2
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
            cases h1 : awrE d k t c st with
            | none => rw [h1] at hrun; cases hrun
            | some p1 =>
              obtain ⟨t', st₁⟩ := p1
              rw [h1] at hrun
              simp only at hrun
              have g1 := awrE_grows d k hwf kt h1
              cases h2 : awrE d k x c st₁ with
              | none => rw [h2] at hrun; cases hrun
              | some p2 =>
                obtain ⟨x', st₂⟩ := p2
                rw [h2] at hrun
                simp only at hrun
                have g2 := awrE_grows d k g1.1 (isSome_ext g1.2.1 kx) h2
                cases h3 : awrE d k b (c + 1) st₂ with
                | none => rw [h3] at hrun; cases hrun
                | some p3 =>
                  obtain ⟨b', st₃⟩ := p3
                  rw [h3] at hrun
                  simp only at hrun
                  have g3 := awrE_grows d k g2.1 (isSome_ext (g1.2.1.trans g2.2.1) kb) h3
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
      cases h1 : awrE d k e c st with
      | none => rw [h1] at hrun; cases hrun
      | some p1 =>
        obtain ⟨e', st₁⟩ := p1
        rw [h1] at hrun
        simp only at hrun
        have g1 := awrE_grows d k hwf ke h1
        have x2 := internE_ext g1.1 hrun
        rw [henter e he c st e' st₁ hwf ke h1 st2 (x2.trans hx2) hwf2]
        simp only
        exact internE_found hwf2 hx2 (internE_node g1.1 hrun)
    · cases hrun

/-- A run of `awr` that succeeded starts at a node. -/
theorem isSome_of_awr {d k : Nat} {h : Handle} {c : Nat} {st : Store} {p : Handle × Store}
    (hwf : st.WF) (hrun : awr d k h c st = some p) : (st.decodeE h).isSome := by
  cases hv : st.viewE? h with
  | none => rw [awr, hv] at hrun; cases hrun
  | some v => exact decodeE_isSome_view hwf hv

/-- The run facts of `awr`. -/
theorem awr_facts (d k : Nat) : WalkFacts (awr d k) :=
  ⟨awr_grows d k, awr_rewalk d k, fun _ _ _ _ hwf hrun => isSome_of_awr hwf hrun⟩

/-- **`absRangeGo p` with a stable memo gives `awr`'s handle and store, for every memo policy `p`**, and its memo
stays stable. -/
theorem absRangeGo_policy (p : MemoPolicy) (d k : Nat) : ∀ (h : Handle) (c : Nat) (s : WS),
    s.st.WF → (s.st.decodeE h).isSome → MValidR d k s →
    PolOKR d k (absRangeGoF2 p d k h c s) (awr d k h c s.st) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have F := awr_facts d k
  have henter : ∀ x, x < h → ∀ (c : Nat) (s : WS), s.st.WF → (s.st.decodeE x).isSome → MValidR d k s →
      PolOKR d k (absRangeEnterF2 p d k x c s) (awrE d k x c s.st) := by
    intro x hx c s hwf hd hm
    rw [absRangeEnterF2, awrE]
    split
    · exact ⟨rfl, fun r s' he => by cases he; exact hm⟩
    · exact ih x hx c s hwf hd hm
  intro c s hwf hd hm
  obtain ⟨v, hv⟩ := view_of_isSome hd
  have leaf : PolOKR d k (some (h, s)) (some (h, s.st)) := ⟨rfl, fun r s' he => by cases he; exact hm⟩
  have nn : PolOKR d k none none := ⟨rfl, fun _ _ he => nomatch he⟩
  rw [absRangeGoF2, hv]
  cases v with
  | fvar idx _ =>
    rw [awr, hv]
    simp only
    by_cases hci : d ≤ idx ∧ idx < d + k
    · rw [ite_eq_left hci, ite_eq_left hci]
      exact pol_internW F rfl hm hwf (fun r st' hi => (GrowsTo.intern hwf hi trivial).1)
    · rw [ite_eq_right hci, ite_eq_right hci]; exact leaf
  | bvar _ => rw [awr, hv]; exact leaf
  | sort _ => rw [awr, hv]; exact leaf
  | const _ _ => rw [awr, hv]; exact leaf
  | natLit _ => rw [awr, hv]; exact leaf
  | strLit _ => rw [awr, hv]; exact leaf
  | app f a =>
    obtain ⟨kf, ka⟩ := kids_app hwf hv
    simp only
    by_cases hf : f < h
    · by_cases ha : a < h
      · rw [dite_eq_left hf, dite_eq_left ha]
        refine withMemo_polW F hwf hd hm ?_
        rw [awr, hv]; simp only; rw [dite_eq_left hf, dite_eq_left ha]
        have e1 := henter f hf c s hwf kf hm
        cases h1 : absRangeEnterF2 p d k f c s with
        | none => simp only; rw [PolOKW.none_iff e1 h1]; exact nn
        | some q1 =>
          obtain ⟨f', s1⟩ := q1
          obtain ⟨l12, m1⟩ := PolOKW.some_eq e1 h1
          simp only; rw [l12]; simp only
          have g1 := awrE_grows d k hwf kf l12
          have e2 := henter a ha c s1 g1.1 (isSome_ext g1.2.1 ka) m1
          cases h2 : absRangeEnterF2 p d k a c s1 with
          | none => simp only; rw [PolOKW.none_iff e2 h2]; exact nn
          | some q2 =>
            obtain ⟨a', s2⟩ := q2
            obtain ⟨l2, m2⟩ := PolOKW.some_eq e2 h2
            simp only; rw [l2]; simp only
            have g2 := awrE_grows d k g1.1 (isSome_ext g1.2.1 ka) l2
            exact pol_internW F rfl m2 g2.1
              (fun r st' hi => (GrowsTo.intern g2.1 hi ⟨isSome_ext g2.2.1 g1.2.2, g2.2.2⟩).1)
      · rw [dite_eq_left hf, dite_eq_right ha, awr, hv]; simp only; rw [dite_eq_left hf, dite_eq_right ha]
        exact nn
    · rw [dite_eq_right hf, awr, hv]; simp only; rw [dite_eq_right hf]; exact nn
  | lam t b =>
    obtain ⟨kt, kb⟩ := kids_lam hwf hv
    simp only
    by_cases ht : t < h
    · by_cases hb : b < h
      · by_cases hc : c + 1 < absLim
        · rw [dite_eq_left ht, dite_eq_left hb, ite_eq_left hc]
          refine withMemo_polW F hwf hd hm ?_
          rw [awr, hv]; simp only; rw [dite_eq_left ht, dite_eq_left hb, ite_eq_left hc]
          have e1 := henter t ht c s hwf kt hm
          cases h1 : absRangeEnterF2 p d k t c s with
          | none => simp only; rw [PolOKW.none_iff e1 h1]; exact nn
          | some q1 =>
            obtain ⟨t', s1⟩ := q1
            obtain ⟨l12, m1⟩ := PolOKW.some_eq e1 h1
            simp only; rw [l12]; simp only
            have g1 := awrE_grows d k hwf kt l12
            have e2 := henter b hb (c + 1) s1 g1.1 (isSome_ext g1.2.1 kb) m1
            cases h2 : absRangeEnterF2 p d k b (c + 1) s1 with
            | none => simp only; rw [PolOKW.none_iff e2 h2]; exact nn
            | some q2 =>
              obtain ⟨b', s2⟩ := q2
              obtain ⟨l2, m2⟩ := PolOKW.some_eq e2 h2
              simp only; rw [l2]; simp only
              have g2 := awrE_grows d k g1.1 (isSome_ext g1.2.1 kb) l2
              exact pol_internW F rfl m2 g2.1
                (fun r st' hi => (GrowsTo.intern g2.1 hi ⟨isSome_ext g2.2.1 g1.2.2, g2.2.2⟩).1)
        · rw [dite_eq_left ht, dite_eq_left hb, ite_eq_right hc, awr, hv]; simp only
          rw [dite_eq_left ht, dite_eq_left hb, ite_eq_right hc]
          exact nn
      · rw [dite_eq_left ht, dite_eq_right hb, awr, hv]; simp only; rw [dite_eq_left ht, dite_eq_right hb]
        exact nn
    · rw [dite_eq_right ht, awr, hv]; simp only; rw [dite_eq_right ht]; exact nn
  | forallE t b =>
    obtain ⟨kt, kb⟩ := kids_forallE hwf hv
    simp only
    by_cases ht : t < h
    · by_cases hb : b < h
      · by_cases hc : c + 1 < absLim
        · rw [dite_eq_left ht, dite_eq_left hb, ite_eq_left hc]
          refine withMemo_polW F hwf hd hm ?_
          rw [awr, hv]; simp only; rw [dite_eq_left ht, dite_eq_left hb, ite_eq_left hc]
          have e1 := henter t ht c s hwf kt hm
          cases h1 : absRangeEnterF2 p d k t c s with
          | none => simp only; rw [PolOKW.none_iff e1 h1]; exact nn
          | some q1 =>
            obtain ⟨t', s1⟩ := q1
            obtain ⟨l12, m1⟩ := PolOKW.some_eq e1 h1
            simp only; rw [l12]; simp only
            have g1 := awrE_grows d k hwf kt l12
            have e2 := henter b hb (c + 1) s1 g1.1 (isSome_ext g1.2.1 kb) m1
            cases h2 : absRangeEnterF2 p d k b (c + 1) s1 with
            | none => simp only; rw [PolOKW.none_iff e2 h2]; exact nn
            | some q2 =>
              obtain ⟨b', s2⟩ := q2
              obtain ⟨l2, m2⟩ := PolOKW.some_eq e2 h2
              simp only; rw [l2]; simp only
              have g2 := awrE_grows d k g1.1 (isSome_ext g1.2.1 kb) l2
              exact pol_internW F rfl m2 g2.1
                (fun r st' hi => (GrowsTo.intern g2.1 hi ⟨isSome_ext g2.2.1 g1.2.2, g2.2.2⟩).1)
        · rw [dite_eq_left ht, dite_eq_left hb, ite_eq_right hc, awr, hv]; simp only
          rw [dite_eq_left ht, dite_eq_left hb, ite_eq_right hc]
          exact nn
      · rw [dite_eq_left ht, dite_eq_right hb, awr, hv]; simp only; rw [dite_eq_left ht, dite_eq_right hb]
        exact nn
    · rw [dite_eq_right ht, awr, hv]; simp only; rw [dite_eq_right ht]; exact nn
  | letE t x b =>
    obtain ⟨kt, kx, kb⟩ := kids_letE hwf hv
    simp only
    by_cases ht : t < h
    · by_cases hx : x < h
      · by_cases hb : b < h
        · by_cases hc : c + 1 < absLim
          · rw [dite_eq_left ht, dite_eq_left hx, dite_eq_left hb, ite_eq_left hc]
            refine withMemo_polW F hwf hd hm ?_
            rw [awr, hv]; simp only; rw [dite_eq_left ht, dite_eq_left hx, dite_eq_left hb, ite_eq_left hc]
            have e1 := henter t ht c s hwf kt hm
            cases h1 : absRangeEnterF2 p d k t c s with
            | none => simp only; rw [PolOKW.none_iff e1 h1]; exact nn
            | some q1 =>
              obtain ⟨t', s1⟩ := q1
              obtain ⟨l12, m1⟩ := PolOKW.some_eq e1 h1
              simp only; rw [l12]; simp only
              have g1 := awrE_grows d k hwf kt l12
              have e2 := henter x hx c s1 g1.1 (isSome_ext g1.2.1 kx) m1
              cases h2 : absRangeEnterF2 p d k x c s1 with
              | none => simp only; rw [PolOKW.none_iff e2 h2]; exact nn
              | some q2 =>
                obtain ⟨x', s2⟩ := q2
                obtain ⟨l2, m2⟩ := PolOKW.some_eq e2 h2
                simp only; rw [l2]; simp only
                have g2 := awrE_grows d k g1.1 (isSome_ext g1.2.1 kx) l2
                have e3 := henter b hb (c + 1) s2 g2.1 (isSome_ext (g1.2.1.trans g2.2.1) kb) m2
                cases h3 : absRangeEnterF2 p d k b (c + 1) s2 with
                | none => simp only; rw [PolOKW.none_iff e3 h3]; exact nn
                | some q3 =>
                  obtain ⟨b', s3⟩ := q3
                  obtain ⟨l3, m3⟩ := PolOKW.some_eq e3 h3
                  simp only; rw [l3]; simp only
                  have g3 := awrE_grows d k g2.1 (isSome_ext (g1.2.1.trans g2.2.1) kb) l3
                  exact pol_internW F rfl m3 g3.1 (fun r st' hi => (GrowsTo.intern g3.1 hi
                    ⟨isSome_ext (g2.2.1.trans g3.2.1) g1.2.2, isSome_ext g3.2.1 g2.2.2, g3.2.2⟩).1)
          · rw [dite_eq_left ht, dite_eq_left hx, dite_eq_left hb, ite_eq_right hc, awr, hv]; simp only
            rw [dite_eq_left ht, dite_eq_left hx, dite_eq_left hb, ite_eq_right hc]; exact nn
        · rw [dite_eq_left ht, dite_eq_left hx, dite_eq_right hb, awr, hv]; simp only
          rw [dite_eq_left ht, dite_eq_left hx, dite_eq_right hb]
          exact nn
      · rw [dite_eq_left ht, dite_eq_right hx, awr, hv]; simp only; rw [dite_eq_left ht, dite_eq_right hx]
        exact nn
    · rw [dite_eq_right ht, awr, hv]; simp only; rw [dite_eq_right ht]; exact nn
  | proj sn i e =>
    obtain ⟨kn, ke⟩ := kids_proj hwf hv
    simp only
    by_cases he : e < h
    · rw [dite_eq_left he]
      refine withMemo_polW F hwf hd hm ?_
      rw [awr, hv]; simp only; rw [dite_eq_left he]
      have e1 := henter e he c s hwf ke hm
      cases h1 : absRangeEnterF2 p d k e c s with
      | none => simp only; rw [PolOKW.none_iff e1 h1]; exact nn
      | some q1 =>
        obtain ⟨e', s1⟩ := q1
        obtain ⟨l12, m1⟩ := PolOKW.some_eq e1 h1
        simp only; rw [l12]; simp only
        have g1 := awrE_grows d k hwf ke l12
        exact pol_internW F rfl m1 g1.1
          (fun r st' hi => (GrowsTo.intern g1.1 hi ⟨isSomeN_ext g1.2.1 kn, g1.2.2⟩).1)
    · rw [dite_eq_right he, awr, hv]; simp only; rw [dite_eq_right he]; exact nn

/-! ### The top: `absRangeW` does not depend on the memo policy -/

/-- The `abstractRange` walk from an empty memo, read as handle and store, is the memo-free walk. -/
theorem absRangeGo_top (p : MemoPolicy) {st : Store} (hwf : st.WF) {e : Handle} (hd : (st.decodeE e).isSome)
    (d k c : Nat) :
    (match absRangeGoF2 p d k e c { st := st } with
     | some (r, w) => some (r, w.st)
     | none => none) = awr d k e c st := by
  have h := (absRangeGo_policy p d k e c { st := st } hwf hd (MValidW.empty _ st)).1
  rw [← h]; rcases absRangeGoF2 p d k e c { st := st } with _ | ⟨r, w⟩ <;> rfl

/-- **`absRangeW` with any memo policy is the memo-free walk** (handle AND store): `k = 0`, the cutoff, the
cursor bound, then `awr`. -/
theorem absRangeW_eq (p : MemoPolicy) {st : Store} (hwf : st.WF) {e : Handle} (hd : (st.decodeE e).isSome)
    (d k c : Nat) :
    absRangeWF2 p st e d k c = if k = 0 then some (e, st) else if absCut st d e then some (e, st)
      else if c < absLim ∧ d < 2 ^ 28 ∧ k < 2 ^ 28 then awr d k e c st else none := by
  unfold absRangeWF2
  by_cases h0 : k = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  rw [ite_eq_right h0, ite_eq_right h0]
  by_cases h1 : absCut st d e = true
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : c < absLim ∧ d < 2 ^ 28 ∧ k < 2 ^ 28
    · rw [ite_eq_left h2, ite_eq_left h2]; exact absRangeGo_top p hwf hd d k c
    · rw [ite_eq_right h2, ite_eq_right h2]

/-- Any two memo policies give the same `abstractRange`. -/
theorem absRangeW_policy_indep (p q : MemoPolicy) {st : Store} (hwf : st.WF) {e : Handle}
    (hd : (st.decodeE e).isSome) (d k c : Nat) :
    absRangeWF2 p st e d k c = absRangeWF2 q st e d k c := by
  rw [absRangeW_eq p hwf hd, absRangeW_eq q hwf hd]

end ConLecheX86.F2.Prove.Walk
