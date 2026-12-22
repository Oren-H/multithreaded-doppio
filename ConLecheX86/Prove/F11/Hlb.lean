module

public import ConLecheX86.M3b.ProjGuardLink
public import ConLecheX86.M4b.Shim
public import ConLecheX86.M4b.Proof.StructParts
public import ConLeche.Verify.LooseBVar
public import ConLeche.Verify.Cached.DiscC4

@[expose] public section

namespace ConLecheX86.Prove.F11.Hlb

open ConLeche ConLecheX86.Model

theorem bne_zero_eq_decide (n : Nat) : (n != 0) = decide (n ≠ 0) := by
  rw [Bool.eq_iff_iff]; simp

/-- **The two ways agree on the pure term.**  Where every loose index of `E` is below `w`, the
window query at depth `0` is "the loose-bvar bound is nonzero".

`≤` direction (the bound is `0`): the query's own cutoff, `E.bvarB ≤ 0`.
`≥` direction (the bound is `n + 1`): were the query `false`, `hasLooseBVarInP_false` would give
`E.hasLooseBVar n = false` (here `n < w` is used, and this is the ONLY place the hypothesis is
needed), and then `looseBVarsBounded_of_not_hasLooseBVar` would tighten the bound to `n`. -/
theorem hasLooseBVarInP_zero_window {w : Nat} {E : Expr} (hw : E.bvarBound ≤ w) :
    Expr.hasLooseBVarInP w E 0 = decide (E.bvarBound ≠ 0) := by
  cases hb : E.bvarBound with
  | zero =>
    have hcut : E.bvarB ≤ 0 := by rw [Expr.bvarB_eq]; omega
    simp [Expr.hasLooseBVarInP_cut hcut]
  | succ n =>
    have hq : Expr.hasLooseBVarInP w E 0 = true := by
      cases hf : Expr.hasLooseBVarInP w E 0 with
      | true => rfl
      | false =>
      exfalso
      have hnl : E.hasLooseBVar n = false :=
        Cached.Expr.hasLooseBVarInP_false E hf (Nat.zero_le n) (by omega)
      have hb1 : E.looseBVarsBounded (n + 1) = true :=
        Expr.looseBVarsBounded_iff.mpr (by omega)
      have hb0 : E.looseBVarsBounded n = true :=
        Expr.looseBVarsBounded_of_not_hasLooseBVar E hb1 hnl
      have := Expr.looseBVarsBounded_iff.mp hb0
      omega
    rw [hq]; simp

/-- The same for the cached query `Expr.hasLooseBVarInC`, which
`hasLooseBVarInH` transcribes. -/
theorem hasLooseBVarInC_zero_window {w : Nat} {E : Expr} (hw : E.bvarBound ≤ w) :
    Expr.hasLooseBVarInC 0 w E = decide (E.bvarBound ≠ 0) := by
  rw [Cached.Expr.hasLooseBVarInC_spec]
  exact hasLooseBVarInP_zero_window hw

def HWindowBound (E : Expr) (w : Nat) : Prop := E.bvarBound ≤ w

def HLbrExact (st : Store) (e : Handle) : Prop := st.lbr e ≠ satLbr

/-! ## 3. `Ind.bvarB` on the exact branch -/

/-- An expression that decodes has a node. -/
theorem viewE_isSome_of_decodeE {st : Store} {h : Handle} {E : Expr}
    (hd : st.decodeE h = some E) : (st.viewE? h).isSome := by
  cases hv : st.viewE? h with
  | none =>
    rw [Store.decodeE.eq_def, hv] at hd
    exact absurd hd (by simp)
  | some v => rfl

section Bvar

variable {σ : Type} [Ind.IndCtx σ]

theorem bvarB_run_lbr {s : σ} {fuel : Nat} {e : Handle}
    (hv : ((Ind.IndCtx.store s).viewE? e).isSome) (hsat : HLbrExact (Ind.IndCtx.store s) e) :
    Ind.bvarB fuel e s = .ok ((Ind.IndCtx.store s).lbr e, s) := by
  obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp hv
  unfold Ind.bvarB
  simp only [Ind.getStore, bind, StateT.bind, StateT.get, get, getThe,
    MonadStateOf.get, pure, StateT.pure, Except.pure, Except.bind, hv', HLbrExact] at *
  simp only [beq_iff_eq, hsat, ↓reduceIte]
  rfl

/-- **`Ind.bvarB` on the exact branch, against the decode**: the answer is `Expr.bvarBound` of the
decoded term (M1's `lbr_spec`: the field is at most `satLbr` and exact below it). -/
theorem bvarB_run_exact {s : σ} {fuel : Nat} {e : Handle} {E : Expr}
    (hwf : (Ind.IndCtx.store s).WF) (hd : (Ind.IndCtx.store s).decodeE e = some E)
    (hsat : HLbrExact (Ind.IndCtx.store s) e) :
    Ind.bvarB fuel e s = .ok (E.bvarBound, s) := by
  obtain ⟨hle, hlt⟩ := Link.lbr_spec hwf hd
  have hx : (Ind.IndCtx.store s).lbr e = E.bvarBound :=
    hlt (Nat.lt_of_le_of_ne hle hsat)
  rw [bvarB_run_lbr (viewE_isSome_of_decodeE hd) hsat, hx]

end Bvar

/-! ## 4. `hasLooseBVarInH` -/

/-- The inversion: an accepting run of the window test at depth `0` left the state and answered
`E.bvarBound != 0`. -/
theorem hasLooseBVarInH_zero_ok {s s' : RState} {w : Nat} {e : H} {E : Expr} {b : Bool}
    (hwf : s.store.WF) (hd : s.store.decodeE e = some E) (hw : HWindowBound E w)
    (h : hasLooseBVarInH 0 w e s = .ok (b, s')) :
    s' = s ∧ b = decide (E.bvarBound ≠ 0) := by
  obtain ⟨hs, hb⟩ := Link.pg_hasLooseBVarInH_ok hwf hd h
  exact ⟨hs, by rw [hb, hasLooseBVarInC_zero_window hw]⟩

section Entry

variable [Ind.IndCtx RState]

end Entry

end ConLecheX86.Prove.F11.Hlb
