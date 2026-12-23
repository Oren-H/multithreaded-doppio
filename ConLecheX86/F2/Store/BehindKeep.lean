import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.PadsN2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Store

/-- **Behind every node of three units that ends below `P` three more units lie below `L`** (`P` the promotion top, `L`
the scratch base: the promotion's look-ups behind a persistent node stay in the zone). -/
def RoomAt (st : Store) (P L : Nat) : Prop :=
  ∀ (y : Handle) (v : Node), st.node? y = some v → v.small = true → y + 3 < P → y + 6 ≤ L

end ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Store.BehindOK

variable {st st' : Store} {us us' : List (BitVec 32)}

/-- A live node ends at or below the top. -/
theorem end_units (hwf : st.WF2) {y : Handle} {v : Node} (hv : st.node? y = some v) :
    2 ≤ y ∧ y + v.units ≤ st.top := by
  obtain ⟨ent, he, rfl⟩ := node?_eq_some hv
  exact hwf.span y ent he

/-- A live node of three units ends at or below the top. -/
theorem end_le (hwf : st.WF2) {y : Handle} {v : Node} (hv : st.node? y = some v) (hs : v.small = true) :
    2 ≤ y ∧ y + 3 ≤ st.top := by
  have h := end_units hwf hv
  have hu : v.units = 3 := by unfold Node.units; rw [hs]; rfl
  rw [hu] at h
  exact h

/-- **The same nodes and the same top**, over units that agree below the top. -/
theorem congr (h : BehindOK st us) (hn : ∀ g : Handle, st'.node? g = st.node? g) (htop : st'.top = st.top)
    (hlen : us'.length = us.length) (hag : ∀ j, j < st.top → us'.getD j 0 = us.getD j 0) : BehindOK st' us' := by
  refine ⟨fun y v hv hs hlt => ?_, fun y v hv hs hlt => ?_⟩
  · rw [hn] at hv
    rw [htop] at hlt
    obtain ⟨h1, h2⟩ := h.three y v hv hs hlt
    refine ⟨by rw [hlen]; exact h1, ?_⟩
    rw [hn, hag _ hlt]
    exact h2
  · rw [hn] at hv
    rw [htop] at hlt
    rw [hn, hag _ hlt]
    refine (h.lets y v hv hs hlt).imp id (fun h2 => ⟨h2.1, fun ho hl => ?_⟩)
    rw [htop] at hl
    rw [hn, hag _ hl]
    exact h2.2 ho hl

/-- **Only units of nodes are written** (their headers' bits, their kept words): every unit in no node is as it was. -/
theorem nodes_only (h : BehindOK st us) (hn : ∀ g : Handle, st'.node? g = st.node? g) (htop : st'.top = st.top)
    (hlen : us'.length = us.length)
    (hag : ∀ j, j < st.top → st.node? j = none → us'.getD j 0 = us.getD j 0) : BehindOK st' us' := by
  have key : ∀ {j : Handle} {P : BitVec 32 → Prop}, j < st.top →
      ((∃ w, st.node? j = some w) ∨ P (us.getD j 0)) → ((∃ w, st'.node? j = some w) ∨ P (us'.getD j 0)) := by
    intro j P hj hx
    rw [hn]
    cases hc : st.node? j with
    | some w => exact Or.inl ⟨w, rfl⟩
    | none =>
      right
      rcases hx with ⟨w, hw⟩ | h0
      · rw [hc] at hw; cases hw
      · rw [hag _ hj hc]; exact h0
  refine ⟨fun y v hv hs hlt => ?_, fun y v hv hs hlt => ?_⟩
  · rw [hn] at hv
    rw [htop] at hlt
    obtain ⟨h1, h2⟩ := h.three y v hv hs hlt
    exact ⟨by rw [hlen]; exact h1, key (P := fun u => u.toNat % 256 = 0) hlt h2⟩
  · rw [hn] at hv
    rw [htop] at hlt
    have h2 := key (P := fun u => u = 0 ∧ ((y + v.units) % 2 = 1 → y + v.units + 1 < st.top →
        (∃ w, st.node? (y + v.units + 1) = some w) ∨ (us.getD (y + v.units + 1) 0).toNat % 256 = 0)) hlt
      (h.lets y v hv hs hlt)
    refine h2.imp id (fun h3 => ⟨h3.1, fun ho hl => ?_⟩)
    rw [htop] at hl
    exact key (P := fun u => u.toNat % 256 = 0) hl (h3.2 ho hl)

/-- **One unit inside a node is written** (a kept result, a name's word): it is behind no node. -/
theorem write_in (hwf : st.WF2) (h : BehindOK st us) (hlen : us'.length = us.length) {j : Nat}
    (hin : ∃ (g : Handle) (e : Entry), st.nodes[g]? = some e ∧ g < j ∧ j < g + e.node.units)
    (hag : ∀ m, m ≠ j → us'.getD m 0 = us.getD m 0) : BehindOK st us' := by
  obtain ⟨g, e, he, hg1, hg2⟩ := hin
  have hend : ∀ {y : Handle} {v : Node}, st.node? y = some v → y + v.units ≠ j := by
    intro y v hv hj
    obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
    rcases Nat.lt_trichotomy y g with hyg | hyg | hyg
    · have := hwf.apart y ent g e hent he hyg
      simp only [Handle] at *
      omega
    · subst hyg
      rw [hent] at he
      cases he
      simp only [Handle] at *
      omega
    · have := hwf.apart g e y ent he hent hyg
      have := Node.units_pos ent.node
      simp only [Handle] at *
      omega
  have hend1 : ∀ {y : Handle} {v : Node}, st.node? y = some v → (¬ ∃ w, st.node? (y + v.units) = some w) →
      y + v.units + 1 ≠ j := by
    intro y v hv hno hj
    obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
    rcases Nat.lt_trichotomy y g with hyg | hyg | hyg
    · have := hwf.apart y ent g e hent he hyg
      have hge : g = y + ent.node.units := by simp only [Handle] at *; omega
      exact hno ⟨e.node, by rw [← hge]; simp only [Store.node?, he, Option.map_some]⟩
    · subst hyg
      rw [hent] at he
      cases he
      simp only [Handle] at *
      omega
    · have := hwf.apart g e y ent he hent hyg
      have := Node.units_pos ent.node
      simp only [Handle] at *
      omega
  refine ⟨fun y v hv hs hlt => ?_, fun y v hv hs hlt => ?_⟩
  · obtain ⟨h1, h2⟩ := h.three y v hv hs hlt
    have hu : v.units = 3 := by unfold Node.units; rw [hs]; rfl
    have h3 := hend hv
    rw [hu] at h3
    exact ⟨by rw [hlen]; exact h1, by rw [hag _ h3]; exact h2⟩
  · by_cases hno : ∃ w, st.node? (y + v.units) = some w
    · exact Or.inl hno
    · obtain ⟨h0, h2⟩ := (h.lets y v hv hs hlt).resolve_left hno
      refine Or.inr ⟨by rw [hag _ (hend hv)]; exact h0, fun ho hl => ?_⟩
      rw [hag _ (hend1 hv hno)]
      exact h2 ho hl

/-- **The top moves up over units that hold no node** (a maker's pad step; the scratch part's first unit after
`cap_tiers`; the end of `cap_promote`): the same nodes, the unit at the old top is 0, two more units are there behind it, and
when the old top is odd and the top moves over two units, the second has tag byte 0. The units may have become more. -/
theorem raise (hwf : st.WF2) (h : BehindOK st us) (hn : ∀ g : Handle, st'.node? g = st.node? g)
    (hlen : us.length ≤ us'.length) (hag : ∀ j, j < st.top → us'.getD j 0 = us.getD j 0)
    (hpad : st.top < st'.top → us'.getD st.top 0 = 0 ∧ st.top + 3 ≤ us'.length ∧
      (st.top % 2 = 1 → st.top + 1 < st'.top → (us'.getD (st.top + 1) 0).toNat % 256 = 0)) : BehindOK st' us' := by
  refine ⟨fun y v hv hs hlt => ?_, fun y v hv hs hlt => ?_⟩
  · rw [hn] at hv
    obtain ⟨-, he⟩ := end_le hwf hv hs
    rcases Nat.lt_or_eq_of_le he with hlt' | heq
    · obtain ⟨h1, h2⟩ := h.three y v hv hs hlt'
      refine ⟨Nat.le_trans h1 hlen, ?_⟩
      rw [hn, hag _ hlt']
      exact h2
    · obtain ⟨h1, h2, -⟩ := hpad (by simp only [Handle] at *; omega)
      refine ⟨by simp only [Handle] at *; omega, Or.inr ?_⟩
      rw [heq, h1]
      rfl
  · rw [hn] at hv
    obtain ⟨-, he⟩ := end_units hwf hv
    rcases Nat.lt_or_eq_of_le he with hlt' | heq
    · rw [hn, hag _ hlt']
      refine (h.lets y v hv hs hlt').imp id (fun h2 => ⟨h2.1, fun ho hl => ?_⟩)
      rcases Nat.lt_or_ge (y + v.units + 1) st.top with h3 | h3
      · rw [hn, hag _ h3]
        exact h2.2 ho h3
      · have h4 : y + v.units + 1 = st.top := by simp only [Handle] at *; omega
        obtain ⟨h5, -⟩ := hpad (by rw [← h4]; exact hl)
        exact Or.inr (by rw [h4, h5]; rfl)
    · obtain ⟨h1, -, h2⟩ := hpad (by rw [← heq]; exact hlt)
      refine Or.inr ⟨by rw [heq]; exact h1, fun ho hl => Or.inr ?_⟩
      rw [heq] at ho hl ⊢
      exact h2 ho hl

/-- **A node is made at its placement**: the new top is its end, below the length; when the placement is above the old
top, the old top's unit is left 0. -/
theorem add (hwf : st.WF2) (h : BehindOK st us) {v0 : Node}
    (hn : ∀ g : Handle, st'.node? g = if g = placeU st.top v0 then some v0 else st.node? g)
    (htop : st'.top = placeU st.top v0 + v0.units) (hroom : placeU st.top v0 + v0.units ≤ us.length)
    (hlen : us'.length = us.length) (hag : ∀ j, j < st.top → us'.getD j 0 = us.getD j 0)
    (hpad : st.top < placeU st.top v0 → us'.getD st.top 0 = 0) : BehindOK st' us' := by
  have hle := top_le_place st.top v0
  have hle1 := place_le_succ st.top v0
  have hu := Store.two_le_units v0
  have hodd : st.top < placeU st.top v0 → st.top % 2 = 1 ∧ placeU st.top v0 = st.top + 1 := by
    intro hl
    refine ⟨?_, by omega⟩
    unfold placeU at hl
    split at hl <;> omega
  have hself : st'.node? (placeU st.top v0) = some v0 := by rw [hn, ite_eq_left rfl]
  have hold : ∀ {g : Handle} {w : Node}, g < st.top → st.node? g = some w → st'.node? g = some w := by
    intro g w hg hw
    rw [hn, ite_eq_right (by simp only [Handle] at *; omega)]
    exact hw
  refine ⟨fun y v hv hs hlt => ?_, fun y v hv hs hlt => ?_⟩
  · rw [hn] at hv
    by_cases hy : y = placeU st.top v0
    · rw [ite_eq_left hy] at hv
      obtain rfl := Option.some.inj hv
      have hu3 : v0.units = 3 := by unfold Node.units; rw [hs]; rfl
      rw [htop, hu3] at hlt
      simp only [Handle] at *
      omega
    · rw [ite_eq_right hy] at hv
      obtain ⟨-, he⟩ := end_le hwf hv hs
      rcases Nat.lt_or_eq_of_le he with hlt' | heq
      · obtain ⟨h1, h2⟩ := h.three y v hv hs hlt'
        refine ⟨by rw [hlen]; exact h1, ?_⟩
        rcases h2 with ⟨w, hw⟩ | h0
        · exact Or.inl ⟨w, hold hlt' hw⟩
        · exact Or.inr (by rw [hag _ hlt']; exact h0)
      · rcases Nat.lt_or_eq_of_le hle with hl | hl
        ·
          have hb : v0.small = false := by
            cases hb : v0.small with
            | false => rfl
            | true => unfold placeU at hl; rw [hb] at hl; simp at hl
          have hu4 : 4 ≤ v0.units := by
            have h2 : v0.units % 2 = 0 := Node.units_even hb
            have h3 : v0.units = 2 * v0.words := by unfold Node.units; rw [hb]; rfl
            have h4 := gen_two_le_words v0
            omega
          refine ⟨by rw [hlen]; simp only [Handle] at *; omega, Or.inr ?_⟩
          rw [heq, hpad hl]
          rfl
        · refine ⟨?_, Or.inl ⟨v0, ?_⟩⟩
          · rw [hlen]
            have hu3 : 3 ≤ v0.units := by
              cases hb : v0.small with
              | false =>
                have h3 : v0.units = 2 * v0.words := by unfold Node.units; rw [hb]; rfl
                have h4 := gen_two_le_words v0
                omega
              | true => unfold Node.units; rw [hb]; exact Nat.le_refl _
            simp only [Handle] at *
            omega
          · rw [heq, hl]; exact hself
  · rw [hn] at hv
    by_cases hy : y = placeU st.top v0
    · rw [ite_eq_left hy] at hv
      obtain rfl := Option.some.inj hv
      rw [htop, hy] at hlt
      exact absurd hlt (Nat.lt_irrefl _)
    · rw [ite_eq_right hy] at hv
      obtain ⟨-, he⟩ := end_units hwf hv
      rcases Nat.lt_or_eq_of_le he with hlt' | heq
      · rcases h.lets y v hv hs hlt' with ⟨w, hw⟩ | ⟨h0, h2⟩
        · exact Or.inl ⟨w, hold hlt' hw⟩
        · refine Or.inr ⟨by rw [hag _ hlt']; exact h0, fun ho hl => ?_⟩
          rcases Nat.lt_or_ge (y + v.units + 1) st.top with h3 | h3
          · rcases h2 ho h3 with ⟨w, hw⟩ | h4
            · exact Or.inl ⟨w, hold h3 hw⟩
            · exact Or.inr (by rw [hag _ h3]; exact h4)
          ·
            have h4 : y + v.units + 1 = st.top := by simp only [Handle] at *; omega
            have h5 : st.top = placeU st.top v0 := by
              rcases Nat.lt_or_eq_of_le hle with hl' | hl'
              · have := (hodd hl').1
                simp only [Handle] at *
                omega
              · exact hl'
            exact Or.inl ⟨v0, by rw [h4, h5]; exact hself⟩
      · rcases Nat.lt_or_eq_of_le hle with hl | hl
        · refine Or.inr ⟨by rw [heq]; exact hpad hl, fun _ _ => Or.inl ⟨v0, ?_⟩⟩
          rw [heq, ← (hodd hl).2]
          exact hself
        · exact Or.inl ⟨v0, by rw [heq, hl]; exact hself⟩

/-- **The store cut below `P`**, over units that are the old ones or 0: no node crosses `P`. -/
theorem cut (h : BehindOK st us) {P : Nat} (hP : P ≤ st.top) (htop : st'.top = P)
    (hn : ∀ g : Handle, g < P → st'.node? g = st.node? g) (hlt : ∀ (g : Handle) (v : Node), st'.node? g = some v → g < P)
    (hroom : RoomAt st P us'.length) (hag : ∀ j, j < P → us'.getD j 0 = us.getD j 0 ∨ us'.getD j 0 = 0) :
    BehindOK st' us' := by
  refine ⟨fun y v hv hs hl => ?_, fun y v hv hs hl => ?_⟩
  · have hyP := hlt y v hv
    rw [hn _ hyP] at hv
    rw [htop] at hl
    refine ⟨hroom y v hv hs hl, ?_⟩
    rw [hn _ hl]
    refine (h.three y v hv hs (Nat.lt_of_lt_of_le hl hP)).2.imp id (fun h0 => ?_)
    rcases hag _ hl with h1 | h1
    · rw [h1]; exact h0
    · rw [h1]; rfl
  · have hyP := hlt y v hv
    rw [hn _ hyP] at hv
    rw [htop] at hl
    rw [hn _ hl]
    refine (h.lets y v hv hs (Nat.lt_of_lt_of_le hl hP)).imp id (fun h0 => ⟨?_, fun ho hl1 => ?_⟩)
    · rcases hag _ hl with h1 | h1
      · rw [h1]; exact h0.1
      · exact h1
    · rw [htop] at hl1
      rw [hn _ hl1]
      refine (h0.2 ho (Nat.lt_of_lt_of_le hl1 hP)).imp id (fun h2 => ?_)
      rcases hag _ hl1 with h1 | h1
      · rw [h1]; exact h2
      · rw [h1]; rfl

end ConLecheX86.Prove.Store.BehindOK

namespace ConLecheX86.Prove.Store.RoomAt

variable {st st' : Store}

/-- Kept by a step that keeps the nodes below the bound. -/
theorem of_below {P L : Nat} (h : RoomAt st P L) (hn : ∀ g : Handle, g < P → st'.node? g = st.node? g) :
    RoomAt st' P L := fun y v hv hs hlt =>
  h y v (by rw [← hn y (by simp only [Handle] at *; omega)]; exact hv) hs hlt

/-- With two units between the two bounds it says nothing. -/
theorem of_room {P L : Nat} (h : P + 2 ≤ L) : RoomAt st P L := fun y v _ _ hlt => by
  simp only [Handle] at *; omega

/-- The upper bound may grow. -/
theorem mono {P L L' : Nat} (h : RoomAt st P L) (hl : L ≤ L') : RoomAt st P L' :=
  fun y v hv hs hlt => Nat.le_trans (h y v hv hs hlt) hl

end ConLecheX86.Prove.Store.RoomAt

/-- At the top, from `BehindOK`. -/
theorem ConLecheX86.Prove.Store.BehindOK.room {st : Store} {us : List (BitVec 32)} (h : BehindOK st us) :
    ConLecheX86.Prove.Store.RoomAt st st.top us.length :=
  fun y v hv hs hlt => (h.three y v hv hs hlt).1
