import ConLecheX86.F2.Prove.Walk.AbsModel
import ConLecheX86.M3a.AbstractLink
import ConLecheX86.F2.Store.GenHit2

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

private theorem fb_of {st : Store} {x : Handle} {X : Expr} {d : Nat} (hX : st.decodeE x = some X)
    (h : X.fvarRange ≤ d) : ∀ E, st.decodeE x = some E → E.fvarB ≤ d := by
  intro E hE; rw [hX] at hE; cases hE; rw [Expr.fvarB_eq]; exact h

private theorem some_of {st : Store} {x : Handle} {X : Expr} (hX : st.decodeE x = some X) :
    (st.decodeE x).isSome := by
  rw [hX]; rfl

/-- **W8.** The memo-free `abstractRange` walk on a term whose free variables are all below `d` returns the term
itself and leaves the store unchanged (when it does not give up). -/
theorem awr_self (d k : Nat) : ∀ (h : Handle) (c : Nat) (st : Store), st.WF → (st.decodeE h).isSome →
    (∀ E, st.decodeE h = some E → E.fvarB ≤ d) → ∀ (r : Handle) (st1 : Store),
    awr d k h c st = some (r, st1) → r = h ∧ st1 = st := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → ∀ (c : Nat) (st : Store), st.WF → (st.decodeE x).isSome →
      (∀ E, st.decodeE x = some E → E.fvarB ≤ d) → ∀ (r : Handle) (st1 : Store),
      awrE d k x c st = some (r, st1) → r = x ∧ st1 = st := by
    intro x hx c st hwf hd hb r st1 hrun
    rw [awrE] at hrun
    split at hrun
    · cases hrun; exact ⟨rfl, rfl⟩
    · exact ih x hx c st hwf hd hb r st1 hrun
  intro c st hwf hd hb r st1 hrun
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.Walk.view_of_isSome hd
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  have hbE := hb E hE
  rw [Expr.fvarB_eq] at hbE
  rw [decodeE_of_view hwf hv] at hE
  have hfound : st.internE2 v = some (h, st) := by
    unfold Store.internE2; exact ConLecheX86.Prove.Store.intern2_hit hwf (node?_of_viewE hv)
  rw [awr, hv] at hrun
  cases v with
  | fvar idx ty =>
    simp only at hrun
    split at hrun
    · rename_i hin
      exfalso
      cases hT : st.decodeE ty <;> simp only [hT, Option.map_none, Option.map_some, reduceCtorEq,
        Option.some.injEq] at hE
      subst hE
      simp only [Expr.fvarRange] at hbE
      omega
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
    simp only [Expr.fvarRange] at hbE
    simp only at hrun
    split at hrun
    · rename_i hf
      split at hrun
      · rename_i ha
        cases h1 : awrE d k f c st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨f', st₁⟩ := p1
          obtain ⟨e1, s1⟩ := henter f hf c st hwf (some_of hF) (fb_of hF (by omega)) f' st₁ h1
          rw [h1] at hrun
          simp only at hrun
          rw [e1, s1] at hrun
          cases h2 : awrE d k a c st with
          | none => rw [h2] at hrun; cases hrun
          | some p2 =>
            obtain ⟨a', st₂⟩ := p2
            obtain ⟨e2, s2⟩ := henter a ha c st hwf (some_of hA) (fb_of hA (by omega)) a' st₂ h2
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
    simp only [Expr.fvarRange] at hbE
    simp only at hrun
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hb'
        split at hrun
        · cases h1 : awrE d k t c st with
          | none => rw [h1] at hrun; cases hrun
          | some p1 =>
            obtain ⟨t', st₁⟩ := p1
            obtain ⟨e1, s1⟩ := henter t ht c st hwf (some_of hT) (fb_of hT (by omega)) t' st₁ h1
            rw [h1] at hrun
            simp only at hrun
            rw [e1, s1] at hrun
            cases h2 : awrE d k b (c + 1) st with
            | none => rw [h2] at hrun; cases hrun
            | some p2 =>
              obtain ⟨b', st₂⟩ := p2
              obtain ⟨e2, s2⟩ := henter b hb' (c + 1) st hwf (some_of hB) (fb_of hB (by omega)) b' st₂ h2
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
    simp only [Expr.fvarRange] at hbE
    simp only at hrun
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hb'
        split at hrun
        · cases h1 : awrE d k t c st with
          | none => rw [h1] at hrun; cases hrun
          | some p1 =>
            obtain ⟨t', st₁⟩ := p1
            obtain ⟨e1, s1⟩ := henter t ht c st hwf (some_of hT) (fb_of hT (by omega)) t' st₁ h1
            rw [h1] at hrun
            simp only at hrun
            rw [e1, s1] at hrun
            cases h2 : awrE d k b (c + 1) st with
            | none => rw [h2] at hrun; cases hrun
            | some p2 =>
              obtain ⟨b', st₂⟩ := p2
              obtain ⟨e2, s2⟩ := henter b hb' (c + 1) st hwf (some_of hB) (fb_of hB (by omega)) b' st₂ h2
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
    simp only [Expr.fvarRange] at hbE
    simp only at hrun
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hx
        split at hrun
        · rename_i hb'
          split at hrun
          · cases h1 : awrE d k t c st with
            | none => rw [h1] at hrun; cases hrun
            | some p1 =>
              obtain ⟨t', st₁⟩ := p1
              obtain ⟨e1, s1⟩ := henter t ht c st hwf (some_of hT) (fb_of hT (by omega)) t' st₁ h1
              rw [h1] at hrun
              simp only at hrun
              rw [e1, s1] at hrun
              cases h2 : awrE d k x c st with
              | none => rw [h2] at hrun; cases hrun
              | some p2 =>
                obtain ⟨x', st₂⟩ := p2
                obtain ⟨e2, s2⟩ := henter x hx c st hwf (some_of hX) (fb_of hX (by omega)) x' st₂ h2
                rw [h2] at hrun
                simp only at hrun
                rw [e2, s2] at hrun
                cases h3 : awrE d k b (c + 1) st with
                | none => rw [h3] at hrun; cases hrun
                | some p3 =>
                  obtain ⟨b', st₃⟩ := p3
                  obtain ⟨e3, s3⟩ := henter b hb' (c + 1) st hwf (some_of hB) (fb_of hB (by omega)) b' st₃ h3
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
    simp only [Expr.fvarRange] at hbE
    simp only at hrun
    split at hrun
    · rename_i he
      cases h1 : awrE d k e c st with
      | none => rw [h1] at hrun; cases hrun
      | some p1 =>
        obtain ⟨e', st₁⟩ := p1
        obtain ⟨e1, s1⟩ := henter e he c st hwf (some_of hX) (fb_of hX (by omega)) e' st₁ h1
        rw [h1] at hrun
        simp only at hrun
        rw [e1, s1] at hrun
        rw [hfound] at hrun
        cases hrun; exact ⟨rfl, rfl⟩
    · cases hrun

theorem awrE_go_of {d k : Nat} {x : Handle} {c : Nat} {st : Store} (hwf : st.WF) (hd : (st.decodeE x).isSome)
    {p : Handle × Store} (hrun : awr d k x c st = some p) : awrE d k x c st = some p := by
  rw [awrE]
  split
  · rename_i hcut
    obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
    obtain ⟨r, st1⟩ := p
    obtain ⟨e1, s1⟩ := awr_self d k x c st hwf hd
      (fun E' hE' => absCut_range hwf hE' hcut) r st1 hrun
    rw [e1, s1]
  · exact hrun

theorem absRangeW_of_awr (p : MemoPolicy) {st : Store} (hwf : st.WF) {e : Handle} (hd : (st.decodeE e).isSome)
    {d k c : Nat} (h0 : k ≠ 0) (hc : c < absLim) {q : Handle × Store} (hrun : awr d k e c st = some q) :
    absRangeWF2 p st e d k c = some q := by
  rw [absRangeW_eq p hwf hd, ite_eq_right h0]
  split
  · rename_i hcut
    obtain ⟨r, st1⟩ := q
    obtain ⟨e1, s1⟩ := awr_self d k e c st hwf hd (fun E' hE' => absCut_range hwf hE' hcut) r st1 hrun
    rw [e1, s1]
  · exact hrun

end ConLecheX86.F2.Prove.Walk
