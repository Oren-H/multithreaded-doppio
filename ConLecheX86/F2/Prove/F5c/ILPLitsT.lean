import ConLecheX86.F2.Prove.F5c.LPModelT
import ConLecheX86.F2.Roots.Prove.F5c.CtFacts

open Kraken.X64

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.F2.Prove.F5c

open ConLecheX86.Prove.F5c.CtAt.Facts (LitEq LitEq.refl LitEq.trans)

/-! ## The level part -/

theorem substLW_lits2 {ks us : List Handle} : ∀ (h : Handle) (st : Store) (r : Handle) (st1 : Store),
    substLWF2 st ks us h = some (r, st1) → LitEq st st1 := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro st r st1 hrun
  rw [substLWF2.eq_def] at hrun
  split at hrun
  · cases hrun; exact LitEq.refl _
  · split at hrun
    · cases hrun
    · cases hrun; exact LitEq.refl _
    · split at hrun
      · rename_i u _ hu
        split at hrun
        · cases hrun
        · rename_i u' st₁ h1
          exact (ih u hu st u' st₁ h1).trans (ConLecheX86.F2.Prove.F5c.CtAt.Facts.intern_lits hrun)
      · cases hrun
    · split at hrun
      · rename_i u v _ hu
        split at hrun
        · rename_i hv
          split at hrun
          · cases hrun
          · rename_i u' st₁ h1
            split at hrun
            · cases hrun
            · rename_i v' st₂ h2
              exact ((ih u hu st u' st₁ h1).trans (ih v hv st₁ v' st₂ h2)).trans
                (ConLecheX86.F2.Prove.F5c.CtAt.Facts.intern_lits hrun)
        · cases hrun
      · cases hrun
    · split at hrun
      · rename_i u v _ hu
        split at hrun
        · rename_i hv
          split at hrun
          · cases hrun
          · rename_i u' st₁ h1
            split at hrun
            · cases hrun
            · rename_i v' st₂ h2
              exact ((ih u hu st u' st₁ h1).trans (ih v hv st₁ v' st₂ h2)).trans
                (ConLecheX86.F2.Prove.F5c.CtAt.Facts.intern_lits hrun)
        · cases hrun
      · cases hrun
    · cases hrun; exact LitEq.refl _

/-- The list map `substLsWF2` keeps the literal flags. -/
theorem substLsW_lits2 {ks us : List Handle} {st st1 : Store} {l l' : List Handle}
    (h : substLsWF2 ks us st l = some (l', st1)) : LitEq st st1 := by
  induction l generalizing st l' with
  | nil =>
    rw [ConLecheX86.F2.Prove.F5c.substLsW_nil] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact LitEq.refl _
  | cons x xs ih =>
    rw [ConLecheX86.F2.Prove.F5c.lp_substLsW_cons] at h
    split at h
    · cases h
    · rename_i x' sa hx
      split at h
      · cases h
      · rename_i xs' sb hxs
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact (substLW_lits2 x st x' sa hx).trans (ih hxs)

theorem substLsNodeW_lits2 {ks us : List Handle} {h : Handle} {st : Store} {r : Handle} {st1 : Store}
    (hrun : substLsNodeWMkF2 st ks us h = some (r, st1)) : LitEq st st1 := by
  rw [ConLecheX86.F2.Prove.F5c.lp_lsnode_def] at hrun
  split at hrun
  · cases hrun; exact LitEq.refl _
  · split at hrun
    · cases hrun
    · split at hrun
      · cases hrun
      · rename_i hs' st₁ hr₁
        exact (substLsW_lits2 hr₁).trans (ConLecheX86.F2.Prove.F5c.CtAt.Facts.intern_litsC2 hrun)

/-! ## The walk -/

/-- `ILPS.internF2` (the store's `internE2`, the table untouched) keeps the literal flags. -/
theorem internF2_lits2 {s s' : ILPS} {v : NodeE} {r : Handle} (hi : s.internF2 v = some (r, s')) :
    LitEq s.st s'.st :=
  ConLecheX86.F2.Prove.F5c.CtAt.Facts.intern_lits (internF2_inv hi).1

/-- The arm's end `ilpOut` (the slot write `ILPS.put`, the store untouched) keeps what the arm kept. -/
theorem ilpOut_lits2 {s0 : ILPS} {h : Handle} {X : Option (Handle × ILPS)} {r : Handle} {s' : ILPS}
    (hdesc : ∀ r s, X = some (r, s) → LitEq s0.st s.st) (hrun : ilpOut h X = some (r, s')) :
    LitEq s0.st s'.st := by
  cases hq : X with
  | none => rw [hq] at hrun; cases hrun
  | some p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hq] at hrun
    simp only [ilpOut, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact hdesc r₁ s₁ hq

theorem instLPGoTF2_lits {ks us : List Handle} : ∀ (h : Handle) (s : ILPS) (r : Handle) (s' : ILPS),
    instLPGoTF2 ks us h s = some (r, s') → LitEq s.st s'.st := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → ∀ (s : ILPS) (r : Handle) (s' : ILPS),
      instLPEnterTF2 ks us x s = some (r, s') → LitEq s.st s'.st := by
    intro x hx s r s' hrun
    rw [instLPEnterTF2.eq_def] at hrun
    split at hrun
    · cases hrun; exact LitEq.refl _
    · exact ih x hx s r s' hrun
  intro s r s' hrun
  rw [instLPGoTF2.eq_def] at hrun
  cases hh : s.hit h with
  | some r₀ =>
    simp only [hh, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact LitEq.refl _
  | none =>
  cases hv : s.st.viewE? h with
  | none =>
    simp only [hh, hv] at hrun <;> cases hrun
  | some v =>
  cases v with
  | bvar _ =>
    simp only [hh, hv, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact LitEq.refl _
  | natLit _ =>
    simp only [hh, hv, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact LitEq.refl _
  | strLit _ =>
    simp only [hh, hv, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact LitEq.refl _
  | sort u =>
    simp only [hh, hv] at hrun
    refine ilpOut_lits2 ?_ hrun
    intro r s' hdesc
    split at hdesc
    · cases hdesc
    · rename_i u' st₁ h1
      exact (substLW_lits2 u s.st u' st₁ h1).trans (internF2_lits2 hdesc)
  | const n vs =>
    simp only [hh, hv] at hrun
    refine ilpOut_lits2 ?_ hrun
    intro r s' hdesc
    split at hdesc
    · cases hdesc
    · rename_i vs' st₁ h1
      exact (substLsNodeW_lits2 h1).trans (internF2_lits2 hdesc)
  | fvar idx ty =>
    simp only [hh, hv] at hrun
    split at hrun
    · rename_i ht
      refine ilpOut_lits2 ?_ hrun
      intro r s' hdesc
      split at hdesc
      · cases hdesc
      · rename_i ty' s₁ h1
        split at hdesc
        · exact (henter ty ht s ty' s₁ h1).trans (internF2_lits2 hdesc)
        · cases hdesc
    · cases hrun
  | app f a =>
    simp only [hh, hv] at hrun
    split at hrun
    · rename_i hf
      split at hrun
      · rename_i ha
        refine ilpOut_lits2 ?_ hrun
        intro r s' hdesc
        split at hdesc
        · cases hdesc
        · rename_i f' s₁ h1
          split at hdesc
          · cases hdesc
          · rename_i a' s₂ h2
            exact ((henter f hf s f' s₁ h1).trans (henter a ha s₁ a' s₂ h2)).trans (internF2_lits2 hdesc)
      · cases hrun
    · cases hrun
  | lam t b =>
    simp only [hh, hv] at hrun
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hb
        refine ilpOut_lits2 ?_ hrun
        intro r s' hdesc
        split at hdesc
        · cases hdesc
        · rename_i t' s₁ h1
          split at hdesc
          · cases hdesc
          · rename_i b' s₂ h2
            exact ((henter t ht s t' s₁ h1).trans (henter b hb s₁ b' s₂ h2)).trans (internF2_lits2 hdesc)
      · cases hrun
    · cases hrun
  | forallE t b =>
    simp only [hh, hv] at hrun
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hb
        refine ilpOut_lits2 ?_ hrun
        intro r s' hdesc
        split at hdesc
        · cases hdesc
        · rename_i t' s₁ h1
          split at hdesc
          · cases hdesc
          · rename_i b' s₂ h2
            exact ((henter t ht s t' s₁ h1).trans (henter b hb s₁ b' s₂ h2)).trans (internF2_lits2 hdesc)
      · cases hrun
    · cases hrun
  | letE t x b =>
    simp only [hh, hv] at hrun
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hx
        split at hrun
        · rename_i hb
          refine ilpOut_lits2 ?_ hrun
          intro r s' hdesc
          split at hdesc
          · cases hdesc
          · rename_i t' s₁ h1
            split at hdesc
            · cases hdesc
            · rename_i x' s₂ h2
              split at hdesc
              · cases hdesc
              · rename_i b' s₃ h3
                exact (((henter t ht s t' s₁ h1).trans (henter x hx s₁ x' s₂ h2)).trans
                  (henter b hb s₂ b' s₃ h3)).trans (internF2_lits2 hdesc)
        · cases hrun
      · cases hrun
    · cases hrun
  | proj sn i e =>
    simp only [hh, hv] at hrun
    split at hrun
    · rename_i he
      refine ilpOut_lits2 ?_ hrun
      intro r s' hdesc
      split at hdesc
      · cases hdesc
      · rename_i e' s₁ h1
        exact (henter e he s e' s₁ h1).trans (internF2_lits2 hdesc)
    · cases hrun

theorem instLPWTF2_lits {p : MemoPolicy} {st st1 : Store} {ks us : List Handle} {e r : Handle}
    (h : instLPWTF2 p st ks us e = some (r, st1)) : LitEq st st1 := by
  unfold instLPWTF2 at h
  split at h
  · cases h; exact LitEq.refl _
  · split at h
    · cases h; exact LitEq.refl _
    · split at h
      · rename_i r₁ w hw
        cases h
        exact instLPGoTF2_lits e _ _ _ hw
      · cases h

end ConLecheX86.F2.Prove.F5c
