import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.Prove.Store.GenLemmas
import ConLecheX86.F2.Store.GenBehind

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.Prove.Store

variable {st : Store}

/-- The tag of a live node, read in its header unit. -/
theorem tag_of_live2 {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) : fld (hdrAt us h) 0 8 = tagOf v := by
  obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
  exact (har.node h ent hent).1.tag

/-- A HIT: the slot's hash, the node's tag, word 1 and (when key) word 3 are
`v`'s, so the slot holds `v`. -/
theorem GenOKx.hit_fix2 {t : GenImg} {us : List (BitVec 32)} (hg : GenOKx st t) (hwf : st.WF) (har : ArenaOK2 st us)
    (hp : PayloadOK2 st us) {v : Node} (hfx : genFixed v = true) (hb : FixBounds v) {i : Nat} (hi : i < t.n)
    (hs : t.slot i ≠ 0#64) (hh : (t.slot i).toNat % 2 ^ 32 = hash32 v)
    (htag : fld (hdrAt us (t.hdl i)) 0 8 = tagOf v) (hw1 : u64At us (t.hdl i + 2) = genW1 v)
    (hw3 : genKey3 v = true → u64At us (t.hdl i + 6) = genW3 v) :
    st.node? (t.hdl i) = some v := by
  obtain ⟨v', hv', hin', hsw⟩ := hg.sound i hi hs
  have hb' := handle_bounds hwf hv'
  simp only [Handle] at hb'
  have hlow : hash32 v' = hash32 v := by rw [← hh, hsw, slotWord_low hb'.2]
  have hvar : genVar v' = genVar v := by
    have c1 := hash32_class v
    have c2 := hash32_class v'
    rw [hlow] at c2
    have e := c2.symm.trans c1
    cases h1 : genVar v <;> cases h2 : genVar v' <;> simp_all
  have hf' : genFixed v' = true := by
    rw [gen_genFixed_genVar hfx] at hvar
    simp only [inGen, Bool.or_eq_true] at hin'
    rcases hin' with h | h
    · exact h
    · rw [hvar] at h; cases h
  have htag' := tag_of_live2 har hv'
  obtain ⟨hw1', hw3'⟩ := hp.fixW2 _ _ hv' hf'
  have ht : tagOf v' = tagOf v := htag'.symm.trans htag
  have heq : v' = v := fix_inj hfx hf' hb (fixBounds_of_live hwf hv' hf') ht (hw1'.symm.trans hw1)
    (fun hk => (hw3' (genKey3_of_tag hf' ht hk)).symm.trans (hw3 hk))
  rw [← heq]
  exact hv'

/-- A NEXT: one of the four compares failed, so the slot does not hold
`v`. -/
theorem GenOKx.next_fix2 {t : GenImg} {us : List (BitVec 32)} (hg : GenOKx st t) (hwf : st.WF)
    (har : ArenaOK2 st us) (hp : PayloadOK2 st us) {v : Node} (hfx : genFixed v = true) {i : Nat} (hi : i < t.n)
    (hs : t.slot i ≠ 0#64)
    (hne : (t.slot i).toNat % 2 ^ 32 ≠ hash32 v ∨ fld (hdrAt us (t.hdl i)) 0 8 ≠ tagOf v ∨
      u64At us (t.hdl i + 2) ≠ genW1 v ∨ (genKey3 v = true ∧ u64At us (t.hdl i + 6) ≠ genW3 v)) :
    st.node? (t.hdl i) ≠ some v := by
  intro hv
  obtain ⟨v', hv', -, hsw⟩ := hg.sound i hi hs
  have hvv : v' = v := Option.some.inj (hv'.symm.trans hv)
  rw [hvv] at hsw
  have hb := handle_bounds hwf hv
  simp only [Handle] at hb
  have htag := tag_of_live2 har hv
  obtain ⟨hw1, hw3⟩ := hp.fixW2 _ _ hv hfx
  rcases hne with h | h | h | ⟨hk, h⟩
  · exact h (by rw [hsw, slotWord_low hb.2])
  · exact h htag
  · exact h hw1
  · exact h (hw3 hk)

/-- A HIT gives `intern2`'s answer. -/
theorem intern2_hit (hwf : st.WF) {h : Handle} {v : Node} (hv : st.node? h = some v) :
    st.intern2 v = some (h, st) := by
  have hi : st.index[v]? = some h := (hwf.index _ _).mpr hv
  unfold Store.intern2
  rw [hi]

end ConLecheX86.Prove.Store
