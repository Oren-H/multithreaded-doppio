import ConLecheX86.Prove.F9.PinView

open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link

namespace ConLecheX86.Prove.F9.Pin

def closedCI (c : ConstantInfo) : Bool :=
  !c.toConstantVal.type.hasFvar && match c with
    | .recInfo _ _ _ _ rules => rules.all fun r => !r.rhs.hasFvar
    | _ => true

def recsClosed (H : Nat → Option BV) : Bool :=
  (List.range 124).all fun r => match recG H (recBase r) with
    | some c => closedCI c
    | none => true

theorem recs_closed_run : ((runG biStrs biSteps ⟨emptyG, []⟩).map fun g => recsClosed g.H) = some true := by
  decide +kernel

theorem recs_closed : recsClosed gH = true := by
  obtain ⟨g, hg, -, -⟩ := gRun_some
  have h := recs_closed_run
  unfold gH; rw [hg]
  unfold gRun at hg; rw [hg] at h
  simpa using h

/-- **A pinned record is closed.** -/
theorem recG_closed {r : Nat} {c : ConstantInfo} (h : recG gH (recBase r) = some c) : closedCI c = true := by
  have hb : recBase r < cBIH := by
    refine Nat.lt_of_not_le fun hi => ?_
    have hn : ¬ recBase r < cBIH := Nat.not_lt.mpr hi
    have e : gR gH (recBase r) = none := by rw [gR_eq]; delta rdS; simp only [hn, ↓reduceIte]; rfl
    delta recG at h
    rw [e] at h; cases h
  have hr : r < 124 := by unfold recBase cBIH at hb; omega
  have h1 := List.all_eq_true.mp recs_closed r (List.mem_range.mpr hr)
  rw [h] at h1; exact h1

theorem type_closed {c : ConstantInfo} (h : closedCI c = true) : c.toConstantVal.type.hasFvar = false := by
  unfold closedCI at h
  simpa using (Bool.and_eq_true_iff.mp h).1

theorem rule_closed {cv : ConstantVal} {m p : Nat} {k : Bool} {rules : List RecRule} (h : closedCI (.recInfo cv m p k rules) = true)
    {r : RecRule} (hr : r ∈ rules) : r.rhs.hasFvar = false := by
  unfold closedCI at h
  simpa using List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 r hr

/-- Where nothing is open a slot decodes to its term, one with a variable too. -/
theorem PinsOK.exprC {st : Store} {hs : List (BitVec 32)} (h : PinsOK st hs) (hc : st.ctx = []) {i : Nat} {x : Expr}
    (hi : gE gH i = some x) : st.decodeE (hs.getD i 0#32).toNat = some x := by
  rw [gE_eq] at hi
  exact h.dec hc (rdS_some (eOf_some hi))

end ConLecheX86.Prove.F9.Pin
