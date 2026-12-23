import ConLecheX86.Prove.Store.HotLemmas

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Hand.Prove.Store.HotNear

variable {keyOf : Node → Option (BitVec 64)} {Ex : HotImg → Nat → Node → Prop} {st st' : Store} {t : HotImg}

/-- The slot `d` steps from the home of `k` holds `h`, and every slot before it is occupied. -/
def OnPath (t : HotImg) (k : BitVec 64) (h : Nat) : Prop :=
  ∃ d, d < t.n ∧ t.slot (t.walk (t.home k) d) = h ∧ ∀ e, e < d → t.slot (t.walk (t.home k) e) ≠ 0

/-- `HotOK`, but for the nodes with `Ex t h v`. -/
structure HotOKx (keyOf : Node → Option (BitVec 64)) (Ex : HotImg → Nat → Node → Prop) (st : Store) (t : HotImg) :
    Prop where
  lg_pos : 1 ≤ t.lg
  lg_le : t.lg ≤ 56
  len : t.slots.length = t.n
  occ : t.occ ≤ t.count
  limit : t.count ≤ t.limit
  limit_lt : t.limit < t.n
  sound : ∀ i, i < t.n → t.slot i ≠ 0 → ∃ v, st.node? (t.slot i) = some v ∧ (keyOf v).isSome
  complete : ∀ (h : Handle) (v : Node) (k : BitVec 64), st.node? h = some v → keyOf v = some k →
    Ex t h v ∨ OnPath t k h

theorem nodup_len_le : ∀ {l₁ l₂ : List Nat}, l₁.Nodup → l₁ ⊆ l₂ → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, l₂, hnd, hsub => by
    have ha : a ∈ l₂ := hsub (List.mem_cons_self ..)
    have hnd' := List.nodup_cons.mp hnd
    have hs' : l ⊆ l₂.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun e => hnd'.1 (by subst e; exact hx))).mpr (hsub (List.mem_cons_of_mem a hx))
    have ih := nodup_len_le hnd'.2 hs'
    rw [List.length_erase_of_mem ha] at ih
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-- A `HotOK` table is one, whatever `Ex` is. -/
theorem HotOKx.of_hotOK (ht : HotOK keyOf st t) : HotOKx keyOf Ex st t :=
  ⟨ht.lg_pos, ht.lg_le, ht.len, Nat.le_of_eq ht.count.symm, ht.limit, ht.limit_lt, ht.sound,
    fun h v k hv hk => Or.inr (ht.complete h v k hv hk)⟩

/-- **Room for all others**: the live nodes of the kind that are not in their second place are no more than the limit. -/
theorem HotOKx.others_le (hwf : st.WF) (ht : HotOKx keyOf Ex st t) {hs : List Handle} (hnd : hs.Nodup)
    (hin : ∀ h ∈ hs, ∃ v k, st.node? h = some v ∧ keyOf v = some k ∧ ¬ Ex t h v) : hs.length ≤ t.limit := by
  have hn : 0 < t.n := Nat.two_pow_pos _
  have hsub : hs ⊆ ((List.range t.n).filter (fun i => t.slot i != 0)).map t.slot := by
    intro h hh
    obtain ⟨v, k, hv, hk, hx⟩ := hin h hh
    obtain ⟨d, -, hsl, -⟩ := (ht.complete h v k hv hk).resolve_left hx
    have h1 : h ≠ 0 := by
      have hb := handle_bounds hwf hv
      simp only [Handle] at hb ⊢
      omega
    refine List.mem_map.mpr ⟨t.walk (t.home k) d,
      List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩, hsl⟩
    show (t.slot (t.walk (t.home k) d) != 0) = true
    rw [hsl]
    exact bne_iff_ne.mpr h1
  have hle := nodup_len_le hnd hsub
  rw [List.length_map] at hle
  exact Nat.le_trans hle (Nat.le_trans ht.occ ht.limit)

/-- An empty slot is reachable from every slot. -/
theorem HotOKx.exists_empty (ht : HotOKx keyOf Ex st t) (x : Nat) :
    ∃ de, de < t.n ∧ t.slot (t.walk x de) = 0 := by
  have hn : 0 < t.n := Nat.two_pow_pos _
  obtain ⟨i, hi, hk⟩ : ∃ i, i < t.n ∧ t.slot i = 0 := by
    apply Classical.byContradiction
    intro hno
    have hall : ∀ i, i < t.n → (t.slot i != 0) = true := by
      intro i hi
      have : t.slot i ≠ 0 := fun h0 => hno ⟨i, hi, h0⟩
      simpa using this
    have hocc : t.occ = t.n := filter_range_all hall
    have h1 := ht.occ
    have h2 := ht.limit
    have h3 := ht.limit_lt
    omega
  refine ⟨(i + t.n - x % t.n) % t.n, Nat.mod_lt _ hn, ?_⟩
  unfold HotImg.walk
  rw [Nat.add_mod_mod]
  have e : x + (i + t.n - x % t.n) = i + t.n * (x / t.n + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.div_add_mod x t.n
    have := Nat.mod_lt x hn
    omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  exact hk

/-- **A new node is entered**: the empty slot `j` gets the handle `st.top` of the new node `v`. The slot is one of its
second places, or the end of its path. The nodes in a second place stay there. -/
theorem HotOKx.put (hwf : st.WF) (ht : HotOKx keyOf Ex st t) {v : Node} {k : BitVec 64} (hk : keyOf v = some k)
    (hnode' : ∀ g : Handle, st'.node? g = if (g : Nat) = st.top then some v else st.node? g)
    (htop : st.top < 2 ^ 32) {j : Nat} (hj : j < t.n) (hz : t.slot j = 0) (hlim : t.count < t.limit)
    (hplace : Ex (t.put j st.top) st.top v ∨
      ∃ d0, d0 < t.n ∧ t.walk (t.home k) d0 = j ∧ ∀ e, e < d0 → t.slot (t.walk (t.home k) e) ≠ 0)
    (hkeepX : ∀ (g : Handle) (w : Node), st.node? g = some w → Ex t g w → Ex (t.put j st.top) g w) :
    HotOKx keyOf Ex st' (t.put j st.top) := by
  have hlen := ht.len
  have hjl : j < t.slots.length := by rw [hlen]; exact hj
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
  · show ((List.range t.n).filter (fun i => (t.put j st.top).slot i != 0)).length ≤ t.count + 1
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.add_le_add_right ht.occ 1)
    apply filter_range_update (j := j)
    · simp [hz]
    · simp only [hself, bne_iff_ne, ne_eq]; omega
    · intro i hij
      rw [t.put_slot_ne hij]
    · exact hj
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
    by_cases hg : (g : Nat) = st.top
    · rw [ite_eq_left hg] at hw
      obtain rfl := Option.some.inj hw
      have hk' : k = k' := by rw [hk] at hkw; exact Option.some.inj hkw
      subst hk'
      rcases hplace with hx | ⟨d0, hd0, hjd, hnz⟩
      · left
        rw [show (g : Nat) = st.top from hg]
        exact hx
      · right
        refine ⟨d0, hd0, ?_, ?_⟩
        · rw [HotImg.put_walk, HotImg.put_home, hjd, hself]
          exact hg.symm
        · intro e he
          rw [HotImg.put_walk, HotImg.put_home]
          exact hkeep _ (hnz e he)
    · rw [ite_eq_right hg] at hw
      rcases ht.complete g w k' hw hkw with hx | ⟨d, hd, hsl, hpre⟩
      · exact Or.inl (hkeepX g w hw hx)
      · right
        have hb := handle_bounds hwf hw
        simp only [Handle] at hb hsl
        have hne : t.walk (t.home k') d ≠ j := by
          intro e
          rw [e, hz] at hsl
          omega
        refine ⟨d, hd, ?_, ?_⟩
        · rw [HotImg.put_walk, HotImg.put_home, t.put_slot_ne hne]; exact hsl
        · intro e he
          rw [HotImg.put_walk, HotImg.put_home]
          exact hkeep _ (hpre e he)

/-- **A new node in its second place, not entered**: the table and its count stay. -/
theorem HotOKx.add_place (hwf : st.WF) (ht : HotOKx keyOf Ex st t) {v : Node}
    (hnode' : ∀ g : Handle, st'.node? g = if (g : Nat) = st.top then some v else st.node? g)
    (hplace : Ex t st.top v) : HotOKx keyOf Ex st' t := by
  refine ⟨ht.lg_pos, ht.lg_le, ht.len, ht.occ, ht.limit, ht.limit_lt, ?_, ?_⟩
  · intro i hi hs
    obtain ⟨w, hw, hkw⟩ := ht.sound i hi hs
    refine ⟨w, ?_, hkw⟩
    obtain ⟨ent, hent, -⟩ := node?_eq_some hw
    show st'.node? (t.slot i) = some w
    rw [hnode', ite_eq_right (Nat.ne_of_lt (lt_top_of_nodes hwf hent))]
    exact hw
  · intro g w k hw hk
    rw [hnode'] at hw
    by_cases hg : (g : Nat) = st.top
    · rw [ite_eq_left hg] at hw
      obtain rfl := Option.some.inj hw
      left
      rw [show (g : Nat) = st.top from hg]
      exact hplace
    · rw [ite_eq_right hg] at hw
      exact ht.complete g w k hw hk

/-- **The same nodes**: a store with the same nodes, whatever else it changed. -/
theorem HotOKx.congr (ht : HotOKx keyOf Ex st t) (he : ∀ g : Handle, st'.node? g = st.node? g) : HotOKx keyOf Ex st' t :=
  ⟨ht.lg_pos, ht.lg_le, ht.len, ht.occ,
    ht.limit, ht.limit_lt,
    fun i hi hs => by obtain ⟨v, hv, hk⟩ := ht.sound i hi hs; exact ⟨v, (he _).trans hv, hk⟩,
    fun h v k hv hk => ht.complete h v k ((he h).symm.trans hv) hk⟩

/-- **Nodes of another kind are added**: the table and its count stay. -/
theorem HotOKx.add_other (ht : HotOKx keyOf Ex st t)
    (hold : ∀ h v, st.node? h = some v → st'.node? h = some v)
    (hnew : ∀ h v, st'.node? h = some v → st.node? h = some v ∨ keyOf v = none) : HotOKx keyOf Ex st' t := by
  refine ⟨ht.lg_pos, ht.lg_le, ht.len, ht.occ, ht.limit, ht.limit_lt, ?_, ?_⟩
  · intro i hi hs
    obtain ⟨v, hv, hk⟩ := ht.sound i hi hs
    exact ⟨v, hold _ _ hv, hk⟩
  · intro h v k hv hk
    rcases hnew h v hv with hv' | hn
    · exact ht.complete h v k hv' hk
    · rw [hn] at hk; exact absurd hk (by simp)

/-! ## The two second places -/

/-- The node stands in the arena at `place v`. -/
def BehindEx (place : Node → Nat) (_ : HotImg) (h : Nat) (v : Node) : Prop := h = place v

/-- **One node more, not entered**: the stores agree but at `i`, where the old one has none and the new one a node of another
kind, or one that stands at its second place. -/
theorem HotOKx.grow {place : Node → Nat} {A B : Store} {i : Nat} (h : HotOKx keyOf (BehindEx place) A t)
    (he : ∀ g : Handle, (g : Nat) ≠ i → B.node? g = A.node? g) (hA : A.node? i = none)
    (hk : ∀ v, B.node? i = some v → keyOf v = none ∨ i = place v) : HotOKx keyOf (BehindEx place) B t := by
  refine ⟨h.lg_pos, h.lg_le, h.len, h.occ, h.limit, h.limit_lt, ?_, ?_⟩
  · intro j hj hne
    obtain ⟨v, hv, hks⟩ := h.sound j hj hne
    refine ⟨v, ?_, hks⟩
    by_cases hi : t.slot j = i
    · rw [hi, hA] at hv
      exact absurd hv (by simp)
    · rw [he (t.slot j) hi]
      exact hv
  · intro g v k hv hks
    by_cases hi : (g : Nat) = i
    · have hg : g = i := hi
      rw [hg] at hv ⊢
      rcases hk v hv with h0 | h0
      · rw [h0] at hks; exact absurd hks (by simp)
      · exact Or.inl h0
    · rw [he g hi] at hv
      exact h.complete g v k hv hks

end ConLecheX86.Hand.Prove.Store.HotNear
