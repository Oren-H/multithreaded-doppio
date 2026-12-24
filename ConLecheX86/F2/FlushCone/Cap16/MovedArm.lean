import ConLecheX86.F2.FlushCone.Cap16.PromoteGoTable2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Cap16.Moved

open ConLecheX86.F2.Prove.Cap16

theorem wpS_open4 [XHost] {α β γ δ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A B F : SepProp}
    {φ : α → β → γ → δ → Prop} {C : α → β → γ → δ → SepProp} (h : ∀ a b c d, φ a b c d → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c d ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d) ∗ F))) := by
  intro m hm
  have e : (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d) ∗ F)) = ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d) ∗ (A ∗ B ∗ F)) := by ac_rfl
  rw [e] at hm
  simp only [sepExists_sepConj_left] at hm
  obtain ⟨hp, ⟨a, b, c, d, hy⟩, hk⟩ := hm
  replace hy : (((⌜φ a b c d⌝ ∗ C a b c d) ∗ (A ∗ B ∗ F) : SepProp)).holds hp := hy
  rw [sepConj_assoc, pure_sepConj] at hy
  exact h a b c d hy.1 m (Satisfies.mono (Entails.of_eq (by ac_rfl)) ⟨hp, hy.2, hk⟩)

theorem keep_kid {src : Store} (hwf : src.WF2) {lim c' c h : Nat} {a b : List (BitVec 32)} (hk : KeepFrom lim (c' + 2) a b) (e : c' = c)
    (hc : (src.node? c).isSome) (hh : (src.node? h).isSome) (hlt : c < h) : KeepFrom lim h a b := by
  subst e
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hc
  exact hk.above hwf hw hh hlt

theorem kid_limit {src st st1 : Store} {img img1 : StoreImg2} {sb h h' : Nat} (hok : StoreImgOK2 st img) (hok1 : StoreImgOK2 st1 img1)
    (hp : PromotedW src st st1 sb h h') : img1.limit = img.limit := by
  rcases Nat.lt_or_ge h sb with hlo | hhi
  · rw [hok1.limit, hok.limit, (hp.1 hlo).2]
  · rw [hok1.limit, hok.limit, (hp.2 hhi).ext.cap]

theorem fields_of_src {src : Store} {us old cur : List (BitVec 32)} {lim : Nat} (hs : ScratchOK src us old) {h : Handle} {v : Node}
    (hn : src.node? h = some v) (hw : Whole lim old cur h v) (hl : us.length = lim) (hh : lim ≤ h) : FieldsOK2 (us ++ cur) h v :=
  (hw.fields hl hs hn hh).2

theorem hdr_of_src {us old cur : List (BitVec 32)} {lim : Nat} {h : Handle} {v : Node} (hw : Whole lim old cur h v) (hl : us.length = lim) (hh : lim ≤ h) :
    hdrAt (us ++ cur) h = hdrAt (us ++ old) h := by
  unfold hdrAt
  rw [hw.join hl hh h (Nat.le_refl _) (Nat.lt_add_of_pos_right (Node.units_pos v))]

theorem getD_keep {a a' b b' : List (BitVec 32)} {lim h j : Nat} (hl : a.length = lim) (hl' : a'.length = a.length) (hk : KeepFrom lim h b b') (hh : lim ≤ h)
    (hj : h ≤ j) : (a' ++ b').getD j 0#32 = (a ++ b).getD j 0#32 := by
  have h1 := suAt_join (us := a') (su := b') (hl'.trans hl) (Nat.le_trans hh hj)
  have h2 := suAt_join (us := a) (su := b) hl (Nat.le_trans hh hj)
  exact h1.trans ((hk j (Nat.le_trans hh hj) hj).trans h2.symm)

theorem u64_keep {a a' b b' : List (BitVec 32)} {lim h j : Nat} (hl : a.length = lim) (hl' : a'.length = a.length) (hk : KeepFrom lim h b b') (hh : lim ≤ h)
    (hj : h ≤ j) : u64At (a' ++ b') j = u64At (a ++ b) j := by
  have h1 : (a' ++ b').getD j 0 = (a ++ b).getD j 0 := getD_keep hl hl' hk hh hj
  have h2 : (a' ++ b').getD (j + 1) 0 = (a ++ b).getD (j + 1) 0 := getD_keep hl hl' hk hh (Nat.le_succ_of_le hj)
  unfold u64At
  rw [h1, h2]

/-- The joined list is as long as the read store's capacity. -/
theorem joined_len {src st : Store} {us old cur : List (BitVec 32)} {lim sb : Nat} (hs : ScratchOK src us old) (hm : Marks src st lim sb old cur) :
    (us ++ cur).length = src.cap := by
  rw [List.length_append, hm.len, ← List.length_append]
  exact hs.2.1.len

theorem marks_intern {src st st' : Store} {lim sb : Nat} {old cur : List (BitVec 32)} {v : Node} {g : Handle} (hwf : st.WF) (hi : st.intern2 v = some (g, st'))
    (hm : Marks src st lim sb old cur) : Marks src st' lim sb old cur := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact hm
  · have hp := ConLecheX86.Model.top_le_place st.top v
    refine hm.ext_low hwf ⟨fun k hk => ?_, rfl⟩ ?_
    · rw [ConLecheX86.Link.addNode2_nodes, ite_eq_right]
      intro he
      rw [he] at hp
      exact absurd hk (Nat.not_lt.mpr hp)
    · show st.top ≤ ConLecheX86.Model.placeU st.top v + v.units
      lia

theorem markAt_join {us cur : List (BitVec 32)} {lim : Nat} (hl : us.length = lim) {h : Handle} (hh : lim ≤ h) (w r : BitVec 32) :
    ((us ++ cur).set h w).set (h + 1) r = us ++ markAt lim cur h w r := by
  subst hl
  unfold markAt
  rw [List.set_append_right _ _ hh, List.set_append_right _ _ (Nat.le_succ_of_le hh)]

end ConLecheX86.F2.Prove.Cap16.Moved
