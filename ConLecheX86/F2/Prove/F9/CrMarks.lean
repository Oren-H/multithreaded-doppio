import ConLecheX86.F2.Prove.F9.CrModel
import ConLecheX86.F2.Prove.F9.CrHrunR

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.F2.Prove.F9.CrHrun (crV rBitsOK_of_rbase)
open ConLecheX86.Prove.F9.Lp (andA)

namespace ConLecheX86.F2.Prove.F9.Cr
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

variable {st : Store} {V V' : EnvV} {nl nl' : Bool} {sl sl' : Bool × Bool}

theorem crV_mono (hf : ∀ n, (V.findV st n).isSome = true → (V'.findV st n).isSome = true) (hn : nl = true → nl' = true)
    (hs : ∀ w, litFlagAt sl w = true → litFlagAt sl' w = true) : ∀ h, crV st V nl sl h = true → crV st V' nl' sl' h = true := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro hc
  rw [crV] at hc ⊢
  cases hv : st.viewE? h with
  | none => simp only [hv] at hc; exact absurd hc (by decide)
  | some v =>
    simp only [hv] at hc ⊢
    cases v with
    | bvar _ | sort _ => rfl
    | natLit _ => exact hn hc
    | strLit w => exact hs w hc
    | const n _ => exact hf n hc
    | fvar _ ty =>
      by_cases h1 : ty < h
      · simp only [h1, ↓reduceDIte] at hc ⊢; exact ih _ h1 hc
      · simp only [h1, ↓reduceDIte] at hc; exact absurd hc (by decide)
    | app f a | lam f a | forallE f a =>
      by_cases h1 : f < h
      · by_cases h2 : a < h
        · simp only [h1, h2, ↓reduceDIte, Bool.and_eq_true] at hc ⊢; exact ⟨ih _ h1 hc.1, ih _ h2 hc.2⟩
        · simp only [h1, h2, ↓reduceDIte] at hc; exact absurd hc (by decide)
      · simp only [h1, ↓reduceDIte] at hc; exact absurd hc (by decide)
    | letE ty w b =>
      by_cases h1 : ty < h
      · by_cases h2 : w < h
        · by_cases h3 : b < h
          · simp only [h1, h2, h3, ↓reduceDIte, Bool.and_eq_true] at hc ⊢; exact ⟨⟨ih _ h1 hc.1.1, ih _ h2 hc.1.2⟩, ih _ h3 hc.2⟩
          · simp only [h1, h2, h3, ↓reduceDIte] at hc; exact absurd hc (by decide)
        · simp only [h1, h2, ↓reduceDIte] at hc; exact absurd hc (by decide)
      · simp only [h1, ↓reduceDIte] at hc; exact absurd hc (by decide)
    | proj s _ e =>
      by_cases h1 : e < h
      · simp only [h1, ↓reduceDIte, Bool.and_eq_true] at hc ⊢; exact ⟨hf _ hc.1, ih _ h1 hc.2⟩
      · simp only [h1, ↓reduceDIte] at hc; exact absurd hc (by decide)

theorem crAns_of_crV : ∀ h, crV st V nl sl h = true → crAns st V nl sl h = some true := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro hc
  by_cases hb : (crBase st V).contains h = true
  · exact crAns_base hb
  have hb' : (crBase st V).contains h = false := by simpa using hb
  rw [crV] at hc
  rw [crAns]
  simp only [hb', Bool.false_eq_true, ↓reduceIte]
  cases hv : st.viewE? h with
  | none => simp only [hv] at hc; exact absurd hc (by decide)
  | some v =>
    simp only [hv] at hc ⊢
    cases v with
    | bvar _ | sort _ => rfl
    | natLit _ => exact congrArg some hc
    | strLit w => exact congrArg some hc
    | const n _ => exact congrArg some hc
    | fvar _ ty =>
      by_cases h1 : ty < h
      · simp only [h1, ↓reduceDIte] at hc ⊢; exact ih _ h1 hc
      · simp only [h1, ↓reduceDIte] at hc; exact absurd hc (by decide)
    | app f a | lam f a | forallE f a =>
      by_cases h1 : f < h
      · by_cases h2 : a < h
        · simp only [h1, h2, ↓reduceDIte, Bool.and_eq_true] at hc ⊢; rw [ih _ h1 hc.1, ih _ h2 hc.2]; rfl
        · simp only [h1, h2, ↓reduceDIte] at hc; exact absurd hc (by decide)
      · simp only [h1, ↓reduceDIte] at hc; exact absurd hc (by decide)
    | letE ty w b =>
      by_cases h1 : ty < h
      · by_cases h2 : w < h
        · by_cases h3 : b < h
          · simp only [h1, h2, h3, ↓reduceDIte, Bool.and_eq_true] at hc ⊢; rw [ih _ h1 hc.1.1, ih _ h2 hc.1.2, ih _ h3 hc.2]; rfl
          · simp only [h1, h2, h3, ↓reduceDIte] at hc; exact absurd hc (by decide)
        · simp only [h1, h2, ↓reduceDIte] at hc; exact absurd hc (by decide)
      · simp only [h1, ↓reduceDIte] at hc; exact absurd hc (by decide)
    | proj s _ e =>
      by_cases h1 : e < h
      · simp only [h1, ↓reduceDIte, Bool.and_eq_true] at hc ⊢; rw [if_pos hc.1]; exact ih _ h1 hc.2
      · simp only [h1, ↓reduceDIte] at hc; exact absurd hc (by decide)

theorem findV_of_table (st : Store) (V : EnvV) (n : Handle) (h : ((EnvV.ofT V.base V.wk).findV st n).isSome = true) : (V.findV st n).isSome = true := by
  have h' : (V.base.findH st n).isSome = true := h
  unfold EnvV.findV
  split
  · rfl
  · exact h'

theorem natLitH_of_table (st : Store) (V : EnvV) (h : natLitH st (EnvV.ofT V.base V.wk) V.wk = true) : natLitH st V V.wk = true := by
  have hf := findV_of_table st V
  simp only [natLitH, Bool.and_eq_true] at h ⊢
  repeat' apply And.intro
  all_goals (apply hf; simp only [h])

theorem litFlagsH_of_table (st : Store) (V : EnvV) (w : Handle) (h : litFlagAt (litFlagsH st (EnvV.ofT V.base V.wk) V.wk) w = true) :
    litFlagAt (litFlagsH st V V.wk) w = true := by
  have hf := findV_of_table st V
  have h1 : (litFlagsH st (EnvV.ofT V.base V.wk) V.wk).1 = true → (litFlagsH st V V.wk).1 = true := by
    intro h
    simp only [litFlagsH, strLitH, byteLitH, natLitH, Bool.and_eq_true] at h ⊢
    repeat' apply And.intro
    all_goals (apply hf; simp only [h])
  have h2 : (litFlagsH st (EnvV.ofT V.base V.wk) V.wk).2 = true → (litFlagsH st V V.wk).2 = true := by
    intro h
    simp only [litFlagsH, strLitH, byteLitH, natLitH, Bool.and_eq_true] at h ⊢
    repeat' apply And.intro
    all_goals (apply hf; simp only [h])
  unfold litFlagAt at h ⊢
  split at h <;> rename_i hc
  · rw [if_pos hc]; first | exact h1 h | exact h2 h
  · rw [if_neg hc]; first | exact h1 h | exact h2 h

theorem marks_of_rbase [X86WP.XHost] (hwf : st.WF) (hR : ConLecheX86.Prove.View.RBase st V) {h : Handle} (hb : st.resBit h = true) :
    crAns st V (natLitH st V V.wk) (litFlagsH st V V.wk) h = some true := by
  have h1 := rBitsOK_of_rbase (fe := EnvV.ofT V.base V.wk) hwf (ConLecheX86.Prove.View.RBase.of_view rfl rfl hR) rfl h hb
  exact crAns_of_crV h (crV_mono (findV_of_table st V) (natLitH_of_table st V) (litFlagsH_of_table st V) h h1)

end ConLecheX86.F2.Prove.F9.Cr
