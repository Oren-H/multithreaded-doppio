import ConLecheX86.FlushCone.Prove.Cap16.RehashStep

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Cap16

variable [XHost]

omit [XHost] in
/-- **A hot table after its put**, for any key function and any store that adds one node at the old top: the
general form of `HotOK.put_app`, whose proof this follows step for step. -/
theorem HotOK.put_at {keyOf : Node → Option (BitVec 64)} {st st' : Store} {t : HotImg}
    (ht : HotOK keyOf st t) (hwf : st.WF) {v : Node} {k : BitVec 64} (hk : keyOf v = some k)
    (hnode' : ∀ g : Handle, st'.node? g = if (g : Nat) = st.top then some v else st.node? g)
    (htop : st.top < 2 ^ 32)
    {d0 : Nat} (hd0 : d0 < t.n) (hz : t.slot (t.walk (t.home k) d0) = 0)
    (hnz : ∀ e, e < d0 → t.slot (t.walk (t.home k) e) ≠ 0) (hlim : t.count < t.limit) :
    HotOK keyOf st' (t.put (t.walk (t.home k) d0) st.top) := by
  obtain ⟨j, hj⟩ : ∃ j, j = t.walk (t.home k) d0 := ⟨_, rfl⟩
  rw [← hj] at hz ⊢
  have hjn : j < t.n := by rw [hj]; exact HotImg.walk_lt _ _ _
  have hlen := ht.len
  have hjl : j < t.slots.length := by rw [hlen]; exact hjn
  have htop1 := hwf.top_pos
  have hself : (t.put j st.top).slot j = st.top := t.put_slot_self hjl htop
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
      refine ⟨v, ?_, by rw [hk]; rfl⟩
      rw [hnode', ite_eq_left rfl]
    · rw [t.put_slot_ne hij] at hs ⊢
      obtain ⟨w, hw, hkw⟩ := ht.sound i hi hs
      refine ⟨w, ?_, hkw⟩
      obtain ⟨ent, hent, -⟩ := node?_eq_some hw
      rw [hnode', ite_eq_right (Nat.ne_of_lt (lt_top_of_nodes hwf hent))]
      exact hw
  · intro g w k' hw hkw
    rw [hnode'] at hw
    rw [HotImg.put_walk, HotImg.put_home]
    by_cases hg : (g : Nat) = st.top
    · rw [ite_eq_left hg] at hw
      obtain rfl := Option.some.inj hw
      have hk' : k = k' := by rw [hk] at hkw; exact Option.some.inj hkw
      subst hk'
      refine ⟨d0, hd0, ?_, ?_⟩
      · rw [← hj, hself, hg]
      · intro e he
        exact hkeep _ (hnz e he)
    · rw [ite_eq_right hg] at hw
      obtain ⟨d, hd, hsl, hpre⟩ := ht.complete g w k' hw hkw
      have hb := handle_bounds hwf hw
      simp only [Handle] at hb hsl
      have hne : t.walk (t.home k') d ≠ j := by
        intro e
        rw [e, hz] at hsl
        omega
      refine ⟨d, hd, ?_, ?_⟩
      · rw [t.put_slot_ne hne]; exact hsl
      · intro e he
        exact hkeep _ (hpre e he)

end ConLecheX86.Prove.Cap16
