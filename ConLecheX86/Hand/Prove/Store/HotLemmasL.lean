import ConLecheX86.Prove.Store.HotLemmas
import ConLecheX86.Hand.Prove.Store.HomeRange

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Hand.Prove.Store.HomeRange

namespace ConLecheX86.Hand.Prove.Store.HotLemmasL

variable {st : Store} {t : HotImg}

/-- T_APP after the miss path, its homes in the first `limit` slots: the empty slot the probe from the range
key's home reached holds the new node `st.top`. -/
theorem HotOK.put_appL (hwf : st.WF) (ht : HotOK (keyAppL t) st t) {f a : Nat}
    (hmiss : ∀ h v, st.node? h = some v → keyApp v ≠ some (pack f a))
    {st' : Store} (hst' : st'.nodes = st.nodes.insert st.top ⟨.e (.app f a), hdrOf st (.e (.app f a))⟩)
    (htop : st.top < 2 ^ 32)
    {d0 : Nat} (hd0 : d0 < t.n) (hz : t.slot (t.walk (t.home (rangeKey t (pack f a))) d0) = 0)
    (hnz : ∀ e, e < d0 → t.slot (t.walk (t.home (rangeKey t (pack f a))) e) ≠ 0) (hlim : t.count < t.limit) :
    HotOK (keyAppL t) st' (t.put (t.walk (t.home (rangeKey t (pack f a))) d0) st.top) := by
  obtain ⟨j, hj⟩ : ∃ j, j = t.walk (t.home (rangeKey t (pack f a))) d0 := ⟨_, rfl⟩
  rw [← hj] at hz ⊢
  have hjn : j < t.n := by rw [hj]; exact HotImg.walk_lt _ _ _
  have hlen := ht.len
  have hjl : j < t.slots.length := by rw [hlen]; exact hjn
  have htop1 := hwf.top_pos
  have hself : (t.put j st.top).slot j = st.top := t.put_slot_self hjl htop
  have hnode' : ∀ h, st'.node? h = if h = st.top then some (.e (.app f a)) else st.node? h := by
    intro h
    unfold Store.node?
    rw [nodes_insert hst']
    split <;> rfl
  have hkeep : ∀ m, t.slot m ≠ 0 → (t.put j st.top).slot m ≠ 0 := by
    intro m hm
    by_cases hmj : m = j
    · subst hmj; rw [hself]; omega
    · rw [t.put_slot_ne hmj]; exact hm
  refine ⟨ht.lg_pos, ht.lg_le, ?_, ?_, ?_, ht.limit_lt, ?_, ?_⟩
  · show (t.slots.set j _).length = t.n
    rw [List.length_set]; exact hlen
  · show t.count + 1 = ((List.range t.n).filter (fun i => (t.put j st.top).slot i != 0)).length
    rw [ht.count]
    symm
    apply filter_range_update (j := j)
    · simp [hz]
    · simp only [hself, bne_iff_ne, ne_eq]; omega
    · intro i hij
      rw [t.put_slot_ne hij]
    · exact hjn
  · show t.count + 1 ≤ t.limit
    omega
  · intro i hi hs
    by_cases hij : i = j
    · subst hij
      rw [hself]
      refine ⟨.e (.app f a), ?_, rfl⟩
      rw [hnode', ite_eq_left rfl]
    · rw [t.put_slot_ne hij] at hs ⊢
      obtain ⟨v, hv, hk⟩ := ht.sound i hi hs
      refine ⟨v, ?_, hk⟩
      obtain ⟨ent, hent, -⟩ := node?_eq_some hv
      rw [hnode', ite_eq_right (Nat.ne_of_lt (lt_top_of_nodes hwf hent))]
      exact hv
  · intro h v k hv hk
    rw [hnode'] at hv
    rw [HotImg.put_walk, HotImg.put_home]
    by_cases hh : h = st.top
    · rw [ite_eq_left hh] at hv
      obtain rfl := Option.some.inj hv
      have hk' : rangeKey t (pack f a) = k := Option.some.inj hk
      subst hk'
      refine ⟨d0, hd0, ?_, ?_⟩
      · rw [← hj, hself, hh]
      · intro e he
        exact hkeep _ (hnz e he)
    · rw [ite_eq_right hh] at hv
      obtain ⟨d, hd, hsl, hpre⟩ := ht.complete h v k hv hk
      have hb := handle_bounds hwf hv
      simp only [Handle] at hb hsl
      have hne : t.walk (t.home k) d ≠ j := by
        intro e
        rw [e, hz] at hsl
        omega
      refine ⟨d, hd, ?_, ?_⟩
      · rw [t.put_slot_ne hne]; exact hsl
      · intro e he
        exact hkeep _ (hpre e he)

end ConLecheX86.Hand.Prove.Store.HotLemmasL
