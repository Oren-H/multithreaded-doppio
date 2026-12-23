import ConLecheX86.Prove.Env.View

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Env

/-- Two word lists that agree below `lim`. -/
def AgreeBelow (ws ws' : List (BitVec 64)) (lim : Nat) : Prop := ∀ j, j < lim → ws'.getD j 0 = ws.getD j 0

theorem AgreeBelow.mono {ws ws' : List (BitVec 64)} {lim lim' : Nat} (h : AgreeBelow ws ws' lim')
    (hl : lim ≤ lim') : AgreeBelow ws ws' lim := fun j hj => h j (by omega)

theorem u32At_frame {ws ws' : List (BitVec 64)} {lim p m : Nat} (h : AgreeBelow ws ws' lim)
    (hb : p + m / 2 < lim) : u32At ws' p m = u32At ws p m := by
  unfold u32At; rw [h _ hb]

theorem ListAt.frame {ws ws' : List (BitVec 64)} {lim p : Nat} {hs : List Nat} (hl : ListAt ws lim p hs)
    (h : AgreeBelow ws ws' lim) : ListAt ws' lim p hs := by
  obtain ⟨hb, hc, he⟩ := hl
  refine ⟨hb, ?_, ?_⟩
  · rw [u32At_frame h (by unfold listWords at hb; omega)]; exact hc
  · intro i hi
    rw [u32At_frame h (by unfold listWords at hb; omega)]; exact he i hi

theorem FireAt.frame {ws ws' : List (BitVec 64)} {lim f : Nat} {fi : RecRuleFireH} (hf : FireAt ws lim f fi)
    (h : AgreeBelow ws ws' lim) : FireAt ws' lim f fi := by
  cases fi with
  | plain => exact hf
  | levels lvls =>
    obtain ⟨h0, hb, hk, hn, hl⟩ := hf
    refine ⟨h0, hb, ?_, ?_, ?_⟩
    · rw [h f (by omega)]; exact hk
    · rw [h f (by omega)]; exact hn
    · intro i hi; rw [u32At_frame h (by omega)]; exact hl i hi
  | nested lvls pins =>
    obtain ⟨h0, hb, hk, hn, hl, hp⟩ := hf
    refine ⟨h0, hb, ?_, ?_, ?_, hp.frame h⟩
    · rw [h f (by omega)]; exact hk
    · rw [h f (by omega)]; exact hn
    · intro i hi; rw [u32At_frame h (by omega)]; exact hl i hi

theorem RuleAt.frame {ws ws' : List (BitVec 64)} {lim r : Nat} {rl : RecRuleH} (hr : RuleAt ws lim r rl)
    (h : AgreeBelow ws ws' lim) : RuleAt ws' lim r rl := by
  obtain ⟨hb, h1, h2, h3, h4⟩ := hr
  have e0 := h r (by omega)
  have e1 := h (r + 1) (by omega)
  exact ⟨hb, e0 ▸ h1, e0 ▸ h2, e1 ▸ h3, e1 ▸ h4.frame h⟩

theorem KindAt.frame {ws ws' : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hk : KindAt ws lim o c)
    (hb : o + 6 ≤ lim) (h : AgreeBelow ws ws' lim) : KindAt ws' lim o c := by
  have e0 := h o (by omega)
  have e2 := h (o + 2) (by omega)
  have e3 := h (o + 3) (by omega)
  have e4 := h (o + 4) (by omega)
  cases c with
  | axiomInfo v => unfold KindAt at hk ⊢; rw [e0]; exact hk
  | thmInfo v => unfold KindAt at hk ⊢; rw [e0]; exact hk
  | defnInfo v x hint =>
    unfold KindAt at hk ⊢; rw [e0, e2, e3]; exact hk
  | indInfo v caps =>
    unfold KindAt at hk ⊢
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hk
    rw [e0, e3, e4]
    exact ⟨a1, a2, a3, a4, a5, a6, a7.frame h, a8.frame h⟩
  | ctorInfo v np nf ind =>
    unfold KindAt at hk ⊢; rw [e0, e2, e3]; exact hk
  | recInfo v mI rP isK rules =>
    unfold KindAt at hk ⊢
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hk
    rw [e0, e3, e4]
    exact ⟨a1, a2, a3, a4, a5, fun i hi => (a6 i hi).frame h⟩

/-- **A CREC is kept by any change of words at or above its bound.** -/
theorem CRecOK.frame {ws ws' : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (h : AgreeBelow ws ws' lim) : CRecOK ws' lim o c := by
  obtain ⟨hb, h1, h2, h3, h4⟩ := hc
  have e1 := h (o + 1) (by omega)
  have e2 := h (o + 2) (by omega)
  exact ⟨hb, e1 ▸ h1, e1 ▸ h2.frame h, e2 ▸ h3, h4.frame hb h⟩

/-- A CREC stays one under a larger bound (the area's top only grows). -/
theorem ListAt.mono {ws : List (BitVec 64)} {lim lim' p : Nat} {hs : List Nat} (hl : ListAt ws lim p hs)
    (hle : lim ≤ lim') : ListAt ws lim' p hs := ⟨by have := hl.1; omega, hl.2.1, hl.2.2⟩

theorem FireAt.mono {ws : List (BitVec 64)} {lim lim' f : Nat} {fi : RecRuleFireH} (hf : FireAt ws lim f fi)
    (hle : lim ≤ lim') : FireAt ws lim' f fi := by
  cases fi with
  | plain => exact hf
  | levels lvls => exact ⟨hf.1, by have := hf.2.1; omega, hf.2.2⟩
  | nested lvls pins =>
    obtain ⟨h0, hb, hk, hn, hl, hp⟩ := hf
    exact ⟨h0, by omega, hk, hn, hl, hp.mono hle⟩

theorem RuleAt.mono {ws : List (BitVec 64)} {lim lim' r : Nat} {rl : RecRuleH} (hr : RuleAt ws lim r rl)
    (hle : lim ≤ lim') : RuleAt ws lim' r rl :=
  ⟨by have := hr.1; omega, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.mono hle⟩

theorem KindAt.mono {ws : List (BitVec 64)} {lim lim' o : Nat} {c : CInfoH} (hk : KindAt ws lim o c)
    (hle : lim ≤ lim') : KindAt ws lim' o c := by
  cases c with
  | axiomInfo v => exact hk
  | thmInfo v => exact hk
  | defnInfo v x hint => exact hk
  | indInfo v caps =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hk
    exact ⟨a1, a2, a3, a4, a5, a6, a7.mono hle, a8.mono hle⟩
  | ctorInfo v np nf ind => exact hk
  | recInfo v mI rP isK rules =>
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hk
    exact ⟨a1, a2, a3, a4, a5, fun i hi => (a6 i hi).mono hle⟩

theorem CRecOK.mono {ws : List (BitVec 64)} {lim lim' o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (hle : lim ≤ lim') : CRecOK ws lim' o c :=
  ⟨by have := hc.1; omega, hc.2.1, hc.2.2.1.mono hle, hc.2.2.2.1, hc.2.2.2.2.mono hle⟩

/-- **A projection table is kept by any change of words at or above its end.** -/
theorem tableAt_frame {ws ws' : List (BitVec 64)} {lim p : Nat} (c : CInfoH)
    (hb : p + tableWords (fld (ws.getD p 0) 32 32) ≤ lim) (h : AgreeBelow ws ws' lim) :
    tableAt ws' p c = tableAt ws p c := by
  unfold tableWords at hb
  have e0 := h p (by omega)
  have e1 := h (p + 1) (by omega)
  unfold tableAt
  rw [e0, e1]
  congr 1
  apply Array.ext
  · simp
  · intro i hi _
    simp only [Array.getElem_ofFn]
    simp only [Array.size_ofFn] at hi
    exact u32At_frame h (by omega)

end ConLecheX86.Prove.Env
