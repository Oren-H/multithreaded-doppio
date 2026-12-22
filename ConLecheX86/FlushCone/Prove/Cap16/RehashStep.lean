import ConLecheX86.FlushCone.Prove.Cap16.RehashWord

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Cap16

variable [XHost]

omit [XHost] in
/-- The walk's own node is in the wider cut. -/
theorem cutTo_step_at {st : Store} {i sz : Nat} {ent : Entry} (hsz : 1 ≤ sz)
    (hP : st.nodes[i]? = some ent) : (cutTo st (i + sz)).nodes[i]? = some ent := by
  have hlt : i < i + sz := by omega
  simp [cutTo, ConLecheX86.Link.restrict_nodes, hlt, hP]

omit [XHost] in
/-- Below the walk's handle the two cuts have the same F_RES bits. -/
theorem cutTo_step_resBit_lt {st : Store} {i sz q : Nat} (h : q < i) :
    (cutTo st (i + sz)).resBit q = (cutTo st i).resBit q := by
  have h2 : q < i + sz := by omega
  simp [cutTo, ConLecheX86.Link.restrict_resBit, h, h2]

omit [XHost] in
/-- The F_RES bit of the walk's node is the store's. -/
theorem cutTo_step_resBit {st : Store} {i sz : Nat} (hsz : 1 ≤ sz) :
    (cutTo st (i + sz)).resBit i = st.resBit i := by
  have hlt : i < i + sz := by omega
  simp [cutTo, ConLecheX86.Link.restrict_resBit, hlt]

/-! ## The table views carry to a store with one node more -/

omit [XHost] in
/-- **A hot table stands for a store with one node more**, as long as that node is of another kind: every
occupied slot still names a node (the new handle is in no slot, since it named nothing before), and the new
node owes no slot (`keyOf` is none at it). -/
theorem HotOK.grow {keyOf : Node → Option (BitVec 64)} {A B : Store} {t : HotImg} {i : Nat}
    (h : HotOK keyOf A t) (he : ∀ g : Handle, (g : Nat) ≠ i → B.node? g = A.node? g)
    (hA : A.node? i = none) (hk : ∀ v, B.node? i = some v → keyOf v = none) : HotOK keyOf B t :=
  { h with
    sound := fun j hj hne => by
      obtain ⟨v, hv, hks⟩ := h.sound j hj hne
      refine ⟨v, ?_, hks⟩
      by_cases hi : t.slot j = i
      · rw [hi] at hv
        rw [hA] at hv
        exact absurd hv (by simp)
      · rw [he (t.slot j) hi]
        exact hv
    complete := fun hh v k hv hks => by
      by_cases hi : (hh : Nat) = i
      · exfalso
        rw [hi] at hv
        rw [hk v hv] at hks
        exact absurd hks (by simp)
      · exact h.complete hh v k ((he hh hi).symm.trans hv) hks }

omit [XHost] in
/-- **T_GEN stands for a store with one node more**, as long as that node is none of T_GEN's. -/
theorem GenOK.grow {A B : Store} {t : GenImg} {i : Nat} (h : GenOK A t)
    (he : ∀ g : Handle, (g : Nat) ≠ i → B.node? g = A.node? g) (hA : A.node? i = none)
    (hk : ∀ v, B.node? i = some v → inGen v = false) : GenOK B t :=
  { h with
    sound := fun j hj hne => by
      obtain ⟨v, hv, hg, hsw⟩ := h.sound j hj hne
      refine ⟨v, ?_, hg, hsw⟩
      by_cases hi : t.hdl j = i
      · rw [hi, hA] at hv
        exact absurd hv (by simp)
      · rw [he (t.hdl j) hi]
        exact hv
    complete := fun hh v hv hg => by
      by_cases hi : (hh : Nat) = i
      · exfalso
        rw [hi] at hv
        rw [hk v hv] at hg
        exact absurd hg (by simp)
      · exact h.complete hh v ((he hh hi).symm.trans hv) hg }

/-! ## The step of a node no table holds -/

end ConLecheX86.Prove.Cap16
