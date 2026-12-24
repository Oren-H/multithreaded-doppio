import ConLecheX86.F2.Store.BehindKeep
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.FvrFacts2

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Ctx.PlaceWrite

/-- A 64-bit load at unit `j` reads units `j` and `j + 1` only. -/
private theorem u64At_congr' {us us' : List (BitVec 32)} {j : Nat} (h0 : us'.getD j 0 = us.getD j 0)
    (h1 : us'.getD (j + 1) 0 = us.getD (j + 1) 0) : u64At us' j = u64At us j := by
  unfold u64At; rw [h0, h1]

/-- `FieldsOK2` reads only units strictly inside the node. -/
theorem fieldsOK_in {us us' : List (BitVec 32)} {h : Nat} {v : Node}
    (H : ∀ m, h < m → m < h + v.units → us'.getD m 0 = us.getD m 0) (hf : FieldsOK2 us h v) :
    FieldsOK2 us' h v := by
  have hU : ∀ j, h < j → j + 1 < h + v.units → u64At us' j = u64At us j := fun j h1 h2 =>
    u64At_congr' (H j h1 (by lia)) (H (j + 1) (by lia) h2)
  cases v with
  | e v =>
    cases v <;> delta FieldsOK2 at hf ⊢ <;> dsimp only at hf ⊢ <;>
      first
        | (rw [H (h + 1) (by lia) (by show h + 1 < h + 3; lia),
            H (h + 2) (by lia) (by show h + 2 < h + 3; lia)]; exact hf)
        | (rw [hU (h + 2) (by lia) (by show h + 2 + 1 < h + 2 * 4; lia),
            hU (h + 6) (by lia) (by show h + 6 + 1 < h + 2 * 4; lia)]; exact hf)
        | (rw [hU (h + 2) (by lia) (by show h + 2 + 1 < h + 2 * 3; lia), H (h + 1) (by lia) (by show h + 1 < h + 2 * 3; lia)]; exact hf)
        | (rw [hU (h + 2) (by lia) (by show h + 2 + 1 < h + 2 * 4; lia)]; exact hf)
        | (rw [hU (h + 2) (by lia) (by show h + 2 + 1 < h + 2 * 3; lia)]; exact hf)
        | (intro hv
           rw [hU (h + 2) (by lia)
             (by show h + 2 + 1 < h + 2 * (if _ < 2 ^ 64 then 3 else 5 + limbs _); split <;> lia)]
           exact hf hv)
  | l v =>
    cases v <;> delta FieldsOK2 at hf ⊢ <;> dsimp only at hf ⊢ <;>
      first
        | (rw [hU (h + 2) (by lia) (by show h + 2 + 1 < h + 2 * 3; lia)]; exact hf)
        | exact True.intro
  | ls hs =>
    delta FieldsOK2 at hf ⊢; dsimp only at hf ⊢
    have hu : (Node.ls hs).units = 2 * (2 + (hs.length + 1) / 2) := rfl
    refine ⟨by rw [hU (h + 2) (by lia) (by rw [hu]; lia)]; exact hf.1, fun i hi => ?_⟩
    rw [H (h + 4 + i) (by lia) (by rw [hu]; lia)]
    exact hf.2 i hi
  | n v =>
    cases v <;> delta FieldsOK2 at hf ⊢ <;> dsimp only at hf ⊢ <;>
      first
        | exact True.intro
        | (rw [hU (h + 2) (by lia) (by show h + 2 + 1 < h + 2 * 4; lia),
            hU (h + 6) (by lia) (by show h + 6 + 1 < h + 2 * 4; lia)]; exact hf)
        | (rw [hU (h + 2) (by lia) (by show h + 2 + 1 < h + 2 * 3; lia)]; exact hf)
  | s x =>
    delta FieldsOK2 at hf ⊢; dsimp only at hf ⊢
    have hu : (Node.s x).units = 2 * (2 + (x.utf8ByteSize + 7) / 8) := rfl
    refine ⟨by rw [hU (h + 2) (by lia) (by rw [hu]; lia)]; exact hf.1, fun j hj => ?_⟩
    rw [hU (h + 4 + 2 * j) (by lia) (by rw [hu]; lia)]
    exact hf.2 j hj
  | bs x =>
    delta FieldsOK2 at hf ⊢; dsimp only at hf ⊢
    have hu : (Node.bs x).units = 2 * (2 + (x.size + 7) / 8) := rfl
    refine ⟨by rw [hU (h + 2) (by lia) (by rw [hu]; lia)]; exact hf.1, fun j hj => ?_⟩
    rw [hU (h + 4 + 2 * j) (by lia) (by rw [hu]; lia)]
    exact hf.2 j hj

/-- The fields of an expression node do not read its units `h + 4`, `h + 5` (its T1 / T2 cache units). -/
theorem fieldsOK_e_w2 {us us' : List (BitVec 32)} {h : Nat} {n : NodeE}
    (hother : ∀ j, j ≠ h + 4 → j ≠ h + 5 → us'.getD j 0 = us.getD j 0) (hf : FieldsOK2 us h (.e n)) :
    FieldsOK2 us' h (.e n) := by
  have h1 : us'.getD (h + 1) 0 = us.getD (h + 1) 0 := hother _ (by lia) (by lia)
  have h2 : us'.getD (h + 2) 0 = us.getD (h + 2) 0 := hother _ (by lia) (by lia)
  have u2 : u64At us' (h + 2) = u64At us (h + 2) :=
    u64At_congr' h2 (hother _ (by lia) (by lia))
  have u6 : u64At us' (h + 6) = u64At us (h + 6) :=
    u64At_congr' (hother _ (by lia) (by lia)) (hother _ (by lia) (by lia))
  cases n <;> delta FieldsOK2 at hf ⊢ <;> dsimp only at hf ⊢ <;>
    first
      | (rw [h1, h2]; exact hf)
      | (rw [u2, u6]; exact hf)
      | (rw [u2, h1]; exact hf)
      | (rw [u2]; exact hf)
      | (intro hv; rw [u2]; exact hf hv)

/-- An expression node that is not 12 bytes takes at least six units. -/
private theorem six_le_units_e {n : NodeE} (hs : (Node.e n).small = false) : 6 ≤ (Node.e n).units := by
  have h3 : 3 ≤ (Node.e n).words := by
    cases n <;> simp only [Node.words] <;> first | lia | (split <;> lia)
  have hu : (Node.e n).units = 2 * (Node.e n).words := by unfold Node.units; rw [hs]; rfl
  lia

/-- **The arena view after a write of units `h + 4` / `h + 5` of an expression node `h` that is not 12 bytes** (no
node's header and no node's field). -/
theorem arena_w2 {st : Store} {us us' : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h : Nat}
    {n : NodeE} (hn : st.node? h = some (.e n)) (hsn : (Node.e n).small = false) (hlen : us'.length = us.length)
    (hother : ∀ j, j ≠ h + 4 → j ≠ h + 5 → us'.getD j 0 = us.getD j 0) :
    ArenaOK2 st us' := by
  obtain ⟨en, hen, hen'⟩ := node?_eq_some hn
  have hu6 : 6 ≤ en.node.units := by rw [hen']; exact six_le_units_e hsn
  have hspan := hwf.span h en hen
  have hfvr' : ∀ (j : Handle) (ej : Entry), st.nodes[j]? = some ej → FvrW (hdrAt us' j) us' ej.node := by
    intro j ej hj
    refine fvr_frame hwf.toWF (fun g eg hg => ?_) hj (har.fvr j ej hj)
    have hnot : ∀ d : Nat, 0 < d → d < 6 → (g : Nat) ≠ h + d := by
      intro d hd0 hd6 e
      subst e
      have := hwf.apart h en (h + d) eg hen hg (Nat.lt_add_of_pos_right hd0)
      simp only [Handle] at this
      lia
    exact hother g (hnot 4 (by lia) (by lia)) (hnot 5 (by lia) (by lia))
  refine ⟨by rw [hlen]; exact har.len, ?_, ?_, ?_, hfvr'⟩
  · rw [hother 0 (by lia) (by lia)]; exact har.unit0
  · rw [hother 1 (by lia) (by lia)]; exact har.unit1
  intro j ej hj
  obtain ⟨hH, hF⟩ := har.node j ej hj
  have hnot : ∀ d : Nat, 0 < d → d < 6 → (j : Nat) ≠ h + d := by
    intro d hd0 hd6 e
    subst e
    have := hwf.apart h en (h + d) ej hen hj (Nat.lt_add_of_pos_right hd0)
    simp only [Handle] at this
    lia
  have hj45 : j ≠ h + 4 ∧ j ≠ h + 5 := ⟨hnot 4 (by lia) (by lia), hnot 5 (by lia) (by lia)⟩
  refine ⟨by unfold hdrAt; rw [hother j hj45.1 hj45.2]; unfold hdrAt at hH; exact hH, ?_⟩
  by_cases hjh : j = h
  · subst hjh
    rw [hen] at hj
    cases hj
    rw [hen'] at hF ⊢
    exact fieldsOK_e_w2 hother hF
  · apply fieldsOK_in _ hF
    intro m hjm hm
    have hj2 := hwf.span j ej hj
    apply hother <;>
    · intro e
      subst e
      rcases Nat.lt_or_gt_of_ne hjh with hlt | hgt
      · have := hwf.apart j ej h en hj hen hlt
        simp only [Handle] at this
        lia
      · have := hwf.apart h en j ej hen hj hgt
        simp only [Handle] at this
        lia

/-- Units 4 and 5 of an expression node that is not 12 bytes lie inside it. -/
theorem inside_e {st : Store} {h : Nat} {n : NodeE} (hn : st.node? h = some (.e n)) (hsn : (Node.e n).small = false) {j : Nat} (h1 : h < j) (h2 : j < h + 6) :
    ∃ (g : Handle) (e : Entry), st.nodes[g]? = some e ∧ g < j ∧ j < g + e.node.units := by
  obtain ⟨e, he, hen⟩ := node?_eq_some hn
  have h6 : 6 ≤ e.node.units := by rw [hen]; exact six_le_units_e hsn
  exact ⟨h, e, he, h1, Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left h6 _)⟩

/-- **The place word of a variable written: the image stands for the same store.** -/
theorem place_ok {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h i T : Nat} (hv : st.viewE? h = some (.fvar i T)) (w : BitVec 32) :
    StoreImgOK2 st { img with us := img.us.set (h + 5) w } := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  have hne : ∀ m, m ≠ h + 5 → (img.us.set (h + 5) w).getD m 0 = img.us.getD m 0 := fun m hm => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
    split
    · lia
    · rfl
  exact
    { wf2 := hok.wf2, arena := arena_w2 hok.wf2 hok.arena hn rfl (List.length_set ..) fun j _ hj => hne j hj
      top := hok.top, limit := hok.limit, tapp := hok.tapp, tlam := hok.tlam, tpi := hok.tpi
      behind := hok.behind.write_in hok.wf2 (List.length_set ..) (inside_e hn rfl (by lia) (by lia)) hne
      floor := hok.floor
      tie := hok.tie }

end ConLecheX86.F2.Prove.Ctx.PlaceWrite
