module

public import ConLecheX86.M3a.WalkBase
public import ConLecheX86.M1.Link

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

/-- A walk's memo is BACKED for the spec `S`: every entry (k, c) ↦ r says that `k` decodes to some `K`
and `r` decodes to `S K c`. -/
def MemoOK (S : Expr → Nat → Expr) (s : WS) : Prop :=
  ∀ k c r, s.memo[(k, c)]? = some r → ∃ K, s.st.decodeE k = some K ∧ s.st.decodeE r = some (S K c)

theorem MemoOK.empty (S : Expr → Nat → Expr) (st : Store) : MemoOK S { st := st } := by
  intro k c r h
  simp at h

/-- A larger store keeps a backed memo backed. -/
theorem MemoOK.ext {S : Expr → Nat → Expr} {s : WS} (hm : MemoOK S s) {st' : Store}
    (hx : Ext s.st st') : MemoOK S { s with st := st' } := by
  intro k c r h
  obtain ⟨K, hk, hr⟩ := hm k c r h
  exact ⟨K, decodeE_ext hx hk, decodeE_ext hx hr⟩

/-- Recording a backed answer keeps the memo backed. -/
theorem MemoOK.record {S : Expr → Nat → Expr} {s : WS} (hm : MemoOK S s) {h : Handle} {c : Nat}
    {r : Handle} {E : Expr} (hh : s.st.decodeE h = some E) (hr : s.st.decodeE r = some (S E c)) :
    MemoOK S (s.record h c r) := by
  intro k c' r' hl
  simp only [WS.record, Std.HashMap.getElem?_insert] at hl
  split at hl
  · rename_i heq
    simp only [beq_iff_eq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    cases hl
    exact ⟨E, hh, hr⟩
  · exact hm k c' r' hl

/-- `WS.intern` is the store's intern with the memo untouched. -/
theorem WS.intern_eq {s : WS} {v : NodeE} {r : Handle} {s' : WS} (hi : s.intern v = some (r, s')) :
    ∃ st', s.st.internE v = some (r, st') ∧ s' = { s with st := st' } := by
  unfold WS.intern at hi
  split at hi
  · rename_i h st' heq
    cases hi
    exact ⟨st', heq, rfl⟩
  · cases hi

/-- Below the saturation value the cut is ONE compare: every walk keeps its cursor
below `satLbr`, so the written test `stored <= c` is the model's cut. -/
theorem lbrCut_of_lt {st : Store} {h : Handle} {c : Nat} (hc : c < satLbr) :
    lbrCut st h c = decide (st.lbr h ≤ c) := by
  simp only [lbrCut]
  by_cases h1 : st.lbr h ≤ c
  · have h2 : st.lbr h < satLbr := Nat.lt_of_le_of_lt h1 hc
    simp [h1, h2]
  · simp [h1]

/-- The cutoff is sound: a cut node has its loose bvars below the cursor. -/
theorem lbrCut_bvarB {st : Store} (hwf : st.WF) {h : Handle} {E : Expr} {c : Nat}
    (hd : st.decodeE h = some E) (hcut : lbrCut st h c = true) : E.bvarB ≤ c := by
  simp only [lbrCut, Bool.and_eq_true, decide_eq_true_eq] at hcut
  have := (lbr_spec hwf hd).2 hcut.1
  rw [Expr.bvarB_eq, ← this]
  exact hcut.2

end ConLecheX86.Link
