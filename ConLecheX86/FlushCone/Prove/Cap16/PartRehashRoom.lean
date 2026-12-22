import ConLecheX86.Prove.Store.FixMakers

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Cap16.RehashRoom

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

/-- A live node's handle is at least 1 and below `2 ^ 32` (`Store.WF.span`, `top ≤ cap ≤ 2 ^ 32`). -/
theorem handle_range {st : Store} (hwf : st.WF) {h : Handle} {v : Node} (hv : st.node? h = some v) :
    1 ≤ h ∧ h < 2 ^ 32 := by
  unfold ConLecheX86.Model.Store.node? at hv
  obtain ⟨ent, he, -⟩ := Option.map_eq_some_iff.mp hv
  have hs := hwf.span h ent he
  exact ⟨hs.1, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Node.words_pos ent.node))
    (Nat.le_trans hs.2 (Nat.le_trans hwf.top_le hwf.cap_le))⟩

theorem hot_len_le {keyOf : Node → Option (BitVec 64)} {st : Store} {t : HotImg} (hwf : st.WF)
    (hok : HotOK keyOf st t) {hs : List Handle} (hnd : hs.Nodup)
    (hin : ∀ h ∈ hs, ∃ v k, st.node? h = some v ∧ keyOf v = some k) : hs.length ≤ t.limit := by
  have hn : 0 < t.n := Nat.two_pow_pos _
  have hsub : hs ⊆ ((List.range t.n).filter (fun i => t.slot i != 0)).map t.slot := by
    intro h hh
    obtain ⟨v, k, hv, hk⟩ := hin h hh
    obtain ⟨d, -, hsl, -⟩ := hok.complete h v k hv hk
    have h1 : h ≠ 0 := Nat.pos_iff_ne_zero.mp (handle_range hwf hv).1
    refine List.mem_map.mpr ⟨t.walk (t.home k) d,
      List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩, hsl⟩
    show (t.slot (t.walk (t.home k) d) != 0) = true
    rw [hsl]
    exact bne_iff_ne.mpr h1
  have hle := nodup_len_le hnd hsub
  rw [List.length_map] at hle
  have hocc : ((List.range t.n).filter (fun i => t.slot i != 0)).length = t.occ := rfl
  have := hok.count
  have := hok.limit
  omega

/-- `hash32` is a 32-bit number. -/
theorem hash32_lt (v : Node) : hash32 v < 2 ^ 32 := by
  unfold hash32
  have := Nat.mod_lt ((genH64 v).toNat / 2 ^ 32) (show 0 < 2 ^ 31 by decide)
  split <;> omega

/-- The slot word of a node at a 32-bit handle, as a number. -/
theorem slotWord_toNat (v : Node) {h : Nat} (hh : h < 2 ^ 32) :
    (slotWord v h).toNat = hash32 v + h * 2 ^ 32 := by
  unfold slotWord
  rw [BitVec.toNat_ofNat]
  have := hash32_lt v
  apply Nat.mod_eq_of_lt
  omega

/-- The slot word's high half is the handle. -/
theorem slotWord_hi (v : Node) {h : Nat} (hh : h < 2 ^ 32) : (slotWord v h).toNat / 2 ^ 32 = h := by
  rw [slotWord_toNat v hh]
  have := hash32_lt v
  omega

/-- A slot word of a live handle is not the empty word. -/
theorem slotWord_ne (v : Node) {h : Nat} (h1 : 1 ≤ h) (hh : h < 2 ^ 32) : slotWord v h ≠ 0#64 := by
  intro e
  have e' := congrArg BitVec.toNat e
  rw [slotWord_toNat v hh, show (0#64 : BitVec 64).toNat = 0 from rfl] at e'
  have : 2 ^ 32 ≤ h * 2 ^ 32 := Nat.le_mul_of_pos_left _ h1
  omega

theorem gen_len_le {st : Store} {t : GenImg} (hwf : st.WF) (hok : GenOK st t) {hs : List Handle}
    (hnd : hs.Nodup) (hin : ∀ h ∈ hs, ∃ v, st.node? h = some v ∧ inGen v = true) :
    hs.length ≤ t.limit := by
  have hn : 0 < t.n := Nat.two_pow_pos _
  have hsub : hs ⊆ ((List.range t.n).filter (fun i => t.slot i != 0#64)).map t.hdl := by
    intro h hh
    obtain ⟨v, hv, hg⟩ := hin h hh
    obtain ⟨d, -, hsl, -⟩ := hok.complete h v hv hg
    obtain ⟨h1, h32⟩ := handle_range hwf hv
    refine List.mem_map.mpr ⟨t.walk (t.home v) d,
      List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩, ?_⟩
    · show (t.slot (t.walk (t.home v) d) != 0#64) = true
      rw [hsl]
      exact bne_iff_ne.mpr (slotWord_ne v h1 h32)
    · show (t.slot (t.walk (t.home v) d)).toNat / 2 ^ 32 = h
      rw [hsl]
      exact slotWord_hi v h32
  have hle := nodup_len_le hnd hsub
  rw [List.length_map] at hle
  have hocc : ((List.range t.n).filter (fun i => t.slot i != 0#64)).length = t.occ := rfl
  have := hok.count
  have := hok.limit
  omega

/-- **A hot table's conjunct**: `kindCount st P keyOf ≤ t.limit`, spelled out. -/
theorem kindCount_le {keyOf : Node → Option (BitVec 64)} {st : Store} {t : HotImg} (hwf : st.WF)
    (hok : HotOK keyOf st t) (P : Nat) :
    ((List.range P).filter (fun h => match st.node? h with
      | some v => (keyOf v).isSome
      | none => false)).length ≤ t.limit := by
  refine hot_len_le hwf hok (List.nodup_range.filter _) fun h hh => ?_
  obtain ⟨-, hk⟩ := List.mem_filter.mp hh
  revert hk
  cases hv : st.node? h with
  | none => intro hk; cases hk
  | some v =>
    intro hk
    dsimp only at hk
    obtain ⟨k, hkv⟩ := Option.isSome_iff_exists.mp hk
    exact ⟨v, k, rfl, hkv⟩

/-- **T_GEN's conjunct**: `genCount st P ≤ t.limit`, spelled out. -/
theorem genCount_le {st : Store} {t : GenImg} (hwf : st.WF) (hok : GenOK st t) (P : Nat) :
    ((List.range P).filter (fun h => match st.node? h with
      | some v => inGen v
      | none => false)).length ≤ t.limit := by
  refine gen_len_le hwf hok (List.nodup_range.filter _) fun h hh => ?_
  obtain ⟨-, hk⟩ := List.mem_filter.mp hh
  revert hk
  cases hv : st.node? h with
  | none => intro hk; cases hk
  | some v => intro hk; exact ⟨v, rfl, hk⟩

end ConLecheX86.Prove.Cap16.RehashRoom
