import ConLecheX86.FlushCone.Cap16.PromoteGo
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Cap16.GoLeafArms

open ConLecheX86.Prove.Cap16 (KeepsBelow)
open ConLecheX86.F2.Flush.Promote (CacheZero2)

/-- An expression that is not 12 bytes spans six units at least (`Node.units` is `2 * Node.words` there; the
record footprint `Node.words` is named only because `Node.units` is defined by it). -/
theorem cz_units_e (e : NodeE) (hs : (Node.e e).small = false) : 6 ≤ (Node.e e).units := by
  have hw : 3 ≤ (Node.e e).words := by
    cases e with
    | natLit v =>
      simp only [Node.words]
      split <;> omega
    | _ => simp [Node.words]
  have hu : (Node.e e).units = 2 * (Node.e e).words := by simp only [Node.units, hs]; rfl
  omega

/-- A level spans six units at least. -/
theorem cz_units_l (l : NodeL) : 6 ≤ (Node.l l).units := by
  have hw : 3 ≤ (Node.l l).words := by cases l <;> simp [Node.words]
  have hu : (Node.l l).units = 2 * (Node.l l).words := by simp [Node.units, Node.small]
  omega

/-- A name spans six units at least. -/
theorem cz_units_n (v : NodeN) : 6 ≤ (Node.n v).units := by
  have hw : 3 ≤ (Node.n v).words := by cases v <;> simp [Node.words]
  have hu : (Node.n v).units = 2 * (Node.n v).words := by simp [Node.units, Node.small]
  omega

/-- A node of a `WF` store starts at handle 1 or above. -/
theorem cz_span {st : Store} (hwf : st.WF) {h : Nat} {v : Node} (hn : st.node? h = some v) :
    1 ≤ h ∧ h + v.words ≤ st.top := by
  unfold Store.node? at hn
  obtain ⟨ent, he, rfl⟩ := Option.map_eq_some_iff.mp hn
  exact hwf.span h ent he

/-- A node's units lie in `[2, top)`. -/
theorem cz_span2 {st : Store} (hwf : st.WF2) {h : Nat} {v : Node} (hn : st.node? h = some v) :
    2 ≤ h ∧ h + v.units ≤ st.top := by
  unfold Store.node? at hn
  obtain ⟨ent, he, rfl⟩ := Option.map_eq_some_iff.mp hn
  exact hwf.span h ent he

/-- Units 4 and 5 of an expression that is not 12 bytes, a level or a name lie below the top (six units at
least). -/
theorem cz_below2 {st : Store} (hwf : st.WF2) {h : Nat}
    (hk : (∃ e, st.node? h = some (.e e) ∧ (Node.e e).small = false) ∨ (∃ l, st.node? h = some (.l l)) ∨
      (∃ v, st.node? h = some (.n v))) : h + 5 < st.top := by
  rcases hk with ⟨e, hn, hs⟩ | ⟨l, hn⟩ | ⟨v, hn⟩
  · have hsp := (cz_span2 hwf hn).2; have hu := cz_units_e e hs
    omega
  · have hsp := (cz_span2 hwf hn).2; have hu := cz_units_l l
    omega
  · have hsp := (cz_span2 hwf hn).2; have hu := cz_units_n v
    omega

/-- Units 6 and 7 of a constant lie below the top (eight units). -/
theorem cz_below3 {st : Store} (hwf : st.WF2) {h : Nat} {n us : Handle}
    (hn : st.node? h = some (.e (.const n us))) : h + 7 < st.top := by
  have hsp := (cz_span2 hwf hn).2
  have hw : (Node.e (.const n us)).units = 8 := rfl
  omega

/-- A 64-bit read of two units below the old top is kept by `Grow2`. -/
theorem cz_u64_old {img1 img2 : StoreImg2} (hgr : Grow2 img1 img2) {j : Nat} (hj : j + 1 < img1.top) :
    u64At img2.us j = u64At img1.us j := by
  unfold u64At; rw [hgr.old (j + 1) hj, hgr.old j (by omega)]

/-- The cache clause at the entry store: vacuous, no
handle is both at or above `st.top` and below it. -/
theorem cacheZero_refl (st : Store) (us : List (BitVec 32)) : CacheZero2 st us st.top :=
  fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)

theorem cz_old {st1 : Store} {img1 img2 : StoreImg2} {P : Nat} (_hwf1 : st1.WF) (hok1 : StoreImgOK2 st1 img1)
    (hgr : Grow2 img1 img2) (h1 : CacheZero2 st1 img1.us P) : CacheZero2 st1 img2.us P := by
  intro h hP ht
  obtain ⟨hA, hB⟩ := h1 h hP ht
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · have hlt : h + 5 < img1.top := by rw [hok1.top]; exact cz_below2 hok1.wf2 hk
    rw [cz_u64_old hgr (j := h + 4) (by omega)]; exact hA hk
  · obtain ⟨n, us, hn⟩ := hk
    have hlt : h + 7 < img1.top := by rw [hok1.top]; exact cz_below3 hok1.wf2 hn
    rw [cz_u64_old hgr (j := h + 6) (by omega)]; exact hB ⟨n, us, hn⟩

theorem cz_trans {st1 st2 : Store} {img1 img2 : StoreImg2} {P sb : Nat} (hwf1 : st1.WF)
    (hok1 : StoreImgOK2 st1 img1) (hgr : Grow2 img1 img2) (hwf2 : st2.WF) (hK : KeepsBelow st1 st2 sb)
    (h1 : CacheZero2 st1 img1.us P) (h2 : CacheZero2 st2 img2.us st1.top) : CacheZero2 st2 img2.us P := by
  have h1' := cz_old hwf1 hok1 hgr h1
  intro h hP ht
  by_cases hlt : h < st1.top
  · by_cases h0 : 1 ≤ h
    · have hnode : st2.node? h = st1.node? h := by unfold Store.node?; rw [hK h h0 hlt]
      have hc := h1' h hP hlt
      rw [← hnode] at hc
      exact hc
    · have hn : ∀ w, st2.node? h ≠ some w := fun w hw => by
        have h1h : 1 ≤ h := (cz_span hwf2 hw).1
        omega
      refine ⟨fun hk => ?_, fun hk => ?_⟩
      · rcases hk with ⟨e, he⟩ | ⟨l, hl⟩ | ⟨v, hv⟩
        · exact absurd he.1 (hn _)
        · exact absurd hl (hn _)
        · exact absurd hv (hn _)
      · obtain ⟨n, us, hc⟩ := hk
        exact absurd hc (hn _)
  · exact h2 h (Nat.not_lt.mp hlt) ht

end ConLecheX86.F2.Prove.Cap16.GoLeafArms
