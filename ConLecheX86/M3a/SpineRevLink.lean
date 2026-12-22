module

public import ConLecheX86.M3a.SpineLink
public import ConLecheX86.M3a.InstRevLink

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

/-- A list of handles that decodes pointwise gives the array form `ArgsDec`. -/
theorem argsDec_of_decodeEList {st : Store} :
    ∀ {args : List Handle} {As : List Expr}, st.decodeEList args = some As →
      ArgsDec st args.toArray As.toArray
  | [], As, h => by
    simp only [decodeEList, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun i h _ => absurd h (by simp)⟩
  | a :: as, As, h => by
    unfold decodeEList at h
    obtain ⟨A, As', ha, has, rfl⟩ := opt2_eq_some.1 h
    have ih := argsDec_of_decodeEList has
    refine ⟨by simp [decodeEList_length has], fun i hi hi' => ?_⟩
    cases i with
    | zero => simpa using ha
    | succ j =>
      have hj : j < as.toArray.size := by simpa using hi
      have hj' : j < As'.toArray.size := by simpa using hi'
      simpa using ih.2 j hj hj'

/-- **The bulk walk's theorem in the spine's premise form**, for every memo policy. -/
theorem instRevOK (useMemo : MemoPolicy) : InstRevOK useMemo := by
  intro st st' e r args E As d hwf he has hrun
  have h := instRevW_spec hwf he (argsDec_of_decodeEList has) hrun
  refine ⟨h.1, h.2.1, ?_⟩
  rw [h.2.2, Expr.instantiateRev_spec]

/-- `instSpineW` is con-leche's `Expr.instSpineC` (no premise). -/
theorem instSpineW_spec' {useMemo : MemoPolicy} {st st' : Store}
    {args : List Handle} {t : Nat} {e r : Handle} {E : Expr} {As : List Expr} (hwf : st.WF)
    (he : st.decodeE e = some E) (has : st.decodeEList args = some As)
    (hrun : instSpineW useMemo st args t e = some (r, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE r = some (Expr.instSpineC As t E) :=
  instSpineW_spec (instRevOK useMemo) hwf he has hrun

/-- The bulk flush of the accumulator is `instantiateListC e acc 0` (no premise). -/
theorem instListAccW_spec' {useMemo : MemoPolicy} {st st' : Store}
    {e r : Handle} {acc : List Handle} {E : Expr} {Acc : List Expr} (hwf : st.WF)
    (he : st.decodeE e = some E) (hacc : st.decodeEList acc = some Acc)
    (hrun : instListAccW useMemo st e acc = some (r, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE r = some (Expr.instantiateListC E Acc 0) :=
  instListAccW_spec (instRevOK useMemo) hwf he hacc hrun

/-- `piResidualW` is con-leche's `Expr.piResidual` (no premise). -/
theorem piResidualW_spec' {useMemo : MemoPolicy} {st st' : Store}
    {e : Handle} {args : List Handle} {o : Option Handle} {E : Expr} {As : List Expr}
    (hwf : st.WF) (he : st.decodeE e = some E) (has : st.decodeEList args = some As)
    (hrun : piResidualW useMemo st e args = some (o, st')) :
    st'.WF ∧ Kept.Grows st st' ∧
      OptRel (fun r R => st'.decodeE r = some R) o (Expr.piResidual E As) :=
  piResidualW_spec (instRevOK useMemo) hwf he has hrun

theorem instSpineW_spec'_ext {useMemo : MemoPolicy} {st st' : Store}
    {args : List Handle} {t : Nat} {e r : Handle} {E : Expr} {As : List Expr} (hwf : st.WF)
    (he : st.decodeE e = some E) (has : st.decodeEList args = some As)
    (hrun : instSpineW useMemo st args t e = some (r, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE r = some (Expr.instSpineC As t E) :=
  have h3 := instSpineW_spec' hwf he has hrun
  ⟨h3.1, h3.2.1.ext, h3.2.2⟩

theorem instListAccW_spec'_ext {useMemo : MemoPolicy} {st st' : Store}
    {e r : Handle} {acc : List Handle} {E : Expr} {Acc : List Expr} (hwf : st.WF)
    (he : st.decodeE e = some E) (hacc : st.decodeEList acc = some Acc)
    (hrun : instListAccW useMemo st e acc = some (r, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE r = some (Expr.instantiateListC E Acc 0) :=
  have h3 := instListAccW_spec' hwf he hacc hrun
  ⟨h3.1, h3.2.1.ext, h3.2.2⟩

theorem piResidualW_spec'_ext {useMemo : MemoPolicy} {st st' : Store}
    {e : Handle} {args : List Handle} {o : Option Handle} {E : Expr} {As : List Expr}
    (hwf : st.WF) (he : st.decodeE e = some E) (has : st.decodeEList args = some As)
    (hrun : piResidualW useMemo st e args = some (o, st')) :
    st'.WF ∧ Ext st st' ∧ OptRel (fun r R => st'.decodeE r = some R) o (Expr.piResidual E As) :=
  have h3 := piResidualW_spec' hwf he has hrun
  ⟨h3.1, h3.2.1.ext, h3.2.2⟩

end ConLecheX86.Link
