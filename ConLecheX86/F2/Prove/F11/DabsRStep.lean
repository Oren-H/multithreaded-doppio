import ConLecheX86.F2.Prove.F11.DabsModel
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Roots.Prove.View.RBitsIntern

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Link
open ConLecheX86.Prove.Walk

namespace ConLecheX86.F2.Prove.F11.TargetAbs
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.TargetAbs

open_if_ns ConLecheX86.F2.Prove.F11

theorem rstep_internE2 {st st' : Store} {v : NodeE} {h : Handle} (hwf : st.WF)
    (hi : st.internE2 v = some (h, st')) (hk : st.KidsOK (.e v)) : ConLecheX86.Prove.View.RStep st st' := by
  refine ⟨?_, ?_, ?_, ConLecheX86.F2.Prove.View.storeStepR_intern hwf hk hi⟩ <;>
  · unfold Store.internE2 Store.intern2 at hi
    split at hi
    · cases hi; rfl
    · split at hi
      · cases hi; rfl
      · cases hi

theorem taw_grows_r (names : List Handle) (lvls : Handle) (holes : List Handle) :
    ∀ (h : Handle) (st : Store) (r : Handle) (st1 : Store), st.WF → HolesLive holes st →
    (st.decodeE h).isSome → taw names lvls holes h st = some (r, st1) → ConLecheX86.F2.Prove.Walk.GrowsTo st r st1 ∧ ConLecheX86.Prove.View.RStep st st1 := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro st r st1 hwf hl hd hrun
  obtain ⟨v, hv⟩ := view_of_isSome hd
  rw [taw, hv] at hrun
  cases v with
  | bvar _ => cases hrun; exact ⟨ConLecheX86.F2.Prove.Walk.GrowsTo.refl hwf hd, ConLecheX86.Prove.View.RStep.refl _⟩
  | fvar _ _ => cases hrun; exact ⟨ConLecheX86.F2.Prove.Walk.GrowsTo.refl hwf hd, ConLecheX86.Prove.View.RStep.refl _⟩
  | sort _ => cases hrun; exact ⟨ConLecheX86.F2.Prove.Walk.GrowsTo.refl hwf hd, ConLecheX86.Prove.View.RStep.refl _⟩
  | natLit _ => cases hrun; exact ⟨ConLecheX86.F2.Prove.Walk.GrowsTo.refl hwf hd, ConLecheX86.Prove.View.RStep.refl _⟩
  | strLit _ => cases hrun; exact ⟨ConLecheX86.F2.Prove.Walk.GrowsTo.refl hwf hd, ConLecheX86.Prove.View.RStep.refl _⟩
  | const n us => cases hrun; exact ⟨ConLecheX86.F2.Prove.Walk.GrowsTo.refl hwf (constVal_dec hl hd), ConLecheX86.Prove.View.RStep.refl _⟩
  | app f a =>
    obtain ⟨kf, ka⟩ := ConLecheX86.F2.Prove.Walk.kids_app hwf hv
    simp only at hrun
    split at hrun
    · rename_i hc
      cases h1 : taw names lvls holes f st with
      | none => rw [h1] at hrun; cases hrun
      | some p1 =>
        obtain ⟨f', st₁⟩ := p1
        rw [h1] at hrun
        simp only at hrun
        obtain ⟨⟨w1, x1, d1⟩, s1⟩ := ih f hc.1 st f' st₁ hwf hl kf h1
        cases h2 : taw names lvls holes a st₁ with
        | none => rw [h2] at hrun; cases hrun
        | some p2 =>
          obtain ⟨a', st₂⟩ := p2
          rw [h2] at hrun
          simp only at hrun
          obtain ⟨⟨w2, x2, d2⟩, s2⟩ := ih a hc.2 st₁ a' st₂ w1 (hl.ext x1) (isSome_ext x1 ka) h2
          obtain ⟨w3, x3, d3⟩ := ConLecheX86.F2.Prove.Walk.GrowsTo.intern w2 hrun ⟨isSome_ext x2 d1, d2⟩
          exact ⟨⟨w3, (x1.trans x2).trans x3, d3⟩,
            ConLecheX86.Prove.View.RStep.trans (x1.trans x2) (ConLecheX86.Prove.View.RStep.trans x1 s1 s2) (rstep_internE2 w2 hrun ⟨isSome_ext x2 d1, d2⟩)⟩
    · cases hrun
  | lam t b =>
    obtain ⟨kt, kb⟩ := ConLecheX86.F2.Prove.Walk.kids_lam hwf hv
    simp only at hrun
    split at hrun
    · rename_i hc
      cases h1 : taw names lvls holes t st with
      | none => rw [h1] at hrun; cases hrun
      | some p1 =>
        obtain ⟨t', st₁⟩ := p1
        rw [h1] at hrun
        simp only at hrun
        obtain ⟨⟨w1, x1, d1⟩, s1⟩ := ih t hc.1 st t' st₁ hwf hl kt h1
        cases h2 : taw names lvls holes b st₁ with
        | none => rw [h2] at hrun; cases hrun
        | some p2 =>
          obtain ⟨b', st₂⟩ := p2
          rw [h2] at hrun
          simp only at hrun
          obtain ⟨⟨w2, x2, d2⟩, s2⟩ := ih b hc.2 st₁ b' st₂ w1 (hl.ext x1) (isSome_ext x1 kb) h2
          obtain ⟨w3, x3, d3⟩ := ConLecheX86.F2.Prove.Walk.GrowsTo.intern w2 hrun ⟨isSome_ext x2 d1, d2⟩
          exact ⟨⟨w3, (x1.trans x2).trans x3, d3⟩,
            ConLecheX86.Prove.View.RStep.trans (x1.trans x2) (ConLecheX86.Prove.View.RStep.trans x1 s1 s2) (rstep_internE2 w2 hrun ⟨isSome_ext x2 d1, d2⟩)⟩
    · cases hrun
  | forallE t b =>
    obtain ⟨kt, kb⟩ := ConLecheX86.F2.Prove.Walk.kids_forallE hwf hv
    simp only at hrun
    split at hrun
    · rename_i hc
      cases h1 : taw names lvls holes t st with
      | none => rw [h1] at hrun; cases hrun
      | some p1 =>
        obtain ⟨t', st₁⟩ := p1
        rw [h1] at hrun
        simp only at hrun
        obtain ⟨⟨w1, x1, d1⟩, s1⟩ := ih t hc.1 st t' st₁ hwf hl kt h1
        cases h2 : taw names lvls holes b st₁ with
        | none => rw [h2] at hrun; cases hrun
        | some p2 =>
          obtain ⟨b', st₂⟩ := p2
          rw [h2] at hrun
          simp only at hrun
          obtain ⟨⟨w2, x2, d2⟩, s2⟩ := ih b hc.2 st₁ b' st₂ w1 (hl.ext x1) (isSome_ext x1 kb) h2
          obtain ⟨w3, x3, d3⟩ := ConLecheX86.F2.Prove.Walk.GrowsTo.intern w2 hrun ⟨isSome_ext x2 d1, d2⟩
          exact ⟨⟨w3, (x1.trans x2).trans x3, d3⟩,
            ConLecheX86.Prove.View.RStep.trans (x1.trans x2) (ConLecheX86.Prove.View.RStep.trans x1 s1 s2) (rstep_internE2 w2 hrun ⟨isSome_ext x2 d1, d2⟩)⟩
    · cases hrun
  | letE t u b =>
    obtain ⟨kt, ku, kb⟩ := ConLecheX86.F2.Prove.Walk.kids_letE hwf hv
    simp only at hrun
    split at hrun
    · rename_i hc
      cases h1 : taw names lvls holes t st with
      | none => rw [h1] at hrun; cases hrun
      | some p1 =>
        obtain ⟨t', st₁⟩ := p1
        rw [h1] at hrun
        simp only at hrun
        obtain ⟨⟨w1, x1, d1⟩, s1⟩ := ih t hc.1 st t' st₁ hwf hl kt h1
        cases h2 : taw names lvls holes u st₁ with
        | none => rw [h2] at hrun; cases hrun
        | some p2 =>
          obtain ⟨u', st₂⟩ := p2
          rw [h2] at hrun
          simp only at hrun
          obtain ⟨⟨w2, x2, d2⟩, s2⟩ := ih u hc.2.1 st₁ u' st₂ w1 (hl.ext x1) (isSome_ext x1 ku) h2
          cases h3 : taw names lvls holes b st₂ with
          | none => rw [h3] at hrun; cases hrun
          | some p3 =>
            obtain ⟨b', st₃⟩ := p3
            rw [h3] at hrun
            simp only at hrun
            obtain ⟨⟨w3, x3, d3⟩, s3⟩ :=
              ih b hc.2.2 st₂ b' st₃ w2 ((hl.ext x1).ext x2) (isSome_ext (x1.trans x2) kb) h3
            obtain ⟨w4, x4, d4⟩ := ConLecheX86.F2.Prove.Walk.GrowsTo.intern w3 hrun
              ⟨isSome_ext (x2.trans x3) d1, isSome_ext x3 d2, d3⟩
            exact ⟨⟨w4, ((x1.trans x2).trans x3).trans x4, d4⟩,
              ConLecheX86.Prove.View.RStep.trans ((x1.trans x2).trans x3) (ConLecheX86.Prove.View.RStep.trans (x1.trans x2) (ConLecheX86.Prove.View.RStep.trans x1 s1 s2) s3)
                (rstep_internE2 w3 hrun ⟨isSome_ext (x2.trans x3) d1, isSome_ext x3 d2, d3⟩)⟩
    · cases hrun
  | proj s i x =>
    obtain ⟨ks, kx⟩ := ConLecheX86.F2.Prove.Walk.kids_proj hwf hv
    simp only at hrun
    split at hrun
    · rename_i hc
      cases h1 : taw names lvls holes x st with
      | none => rw [h1] at hrun; cases hrun
      | some p1 =>
        obtain ⟨x', st₁⟩ := p1
        rw [h1] at hrun
        simp only at hrun
        obtain ⟨⟨w1, x1, d1⟩, s1⟩ := ih x hc st x' st₁ hwf hl kx h1
        obtain ⟨w2, x2, d2⟩ := ConLecheX86.F2.Prove.Walk.GrowsTo.intern w1 hrun ⟨isSomeN_ext x1 ks, d1⟩
        exact ⟨⟨w2, x1.trans x2, d2⟩, ConLecheX86.Prove.View.RStep.trans x1 s1 (rstep_internE2 w1 hrun ⟨isSomeN_ext x1 ks, d1⟩)⟩
    · cases hrun

/-- **The store facts of `taw`**: the name words, the literal bits and the R clause. -/
theorem taw_rstep (names : List Handle) (lvls : Handle) (holes : List Handle) {h : Handle} {st : Store}
    {r : Handle} {st1 : Store} (hwf : st.WF) (hl : HolesLive holes st) (hd : (st.decodeE h).isSome)
    (hrun : taw names lvls holes h st = some (r, st1)) : ConLecheX86.Prove.View.RStep st st1 :=
  (taw_grows_r names lvls holes h st r st1 hwf hl hd hrun).2

end ConLecheX86.F2.Prove.F11.TargetAbs
