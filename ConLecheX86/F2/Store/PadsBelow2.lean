import ConLecheX86.F2.Store.PackedEdge2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.Model.Store

/-- **The pads below `PT` between two nodes have tag byte 0.** -/
def PadsBelow (st : Store) (us : List (BitVec 32)) (PT : Nat) : Prop :=
  ∀ u, u < PT → st.PadAt u → (∃ (h : Handle) (e : Entry), st.nodes[h]? = some e ∧ h + e.node.units = u) →
    (∃ e : Entry, st.nodes[u + 1]? = some e) → (us.getD u 0).toNat % 256 = 0

/-- **From the parse's pads fact**, below a bound at most the top. -/
theorem PadsBelow.of_padsZero2N {st : Store} {us : List (BitVec 32)} {PT : Nat} (hz : PadsZero2N st us)
    (hPT : PT ≤ st.top) : PadsBelow st us PT :=
  fun u hu hp hl hr => hz u (Nat.lt_of_lt_of_le hu hPT) hp hl hr

/-- **From a packed store**: a store tiled with zero pads to `T ≥ PT`. -/
theorem PadsBelow.of_tiled {st : Store} {us : List (BitVec 32)} {PT T : Nat} (hwf : st.WF2)
    (ht : TiledTo2 st us T) (hPT : PT ≤ T) : PadsBelow st us PT := by
  intro u hu hpad hl _
  obtain ⟨g, e, hg, hge⟩ := hl
  have hsp := hwf.span g e hg
  have hpos := Node.units_pos e.node
  exact ConLecheX86.F2.Store.PackedEdge.tiles2_pad_zero hwf ht
    (fun q e' hq hlt => by have := (hwf.span q e' hq).1; ((try simp only [Handle] at *); omega))
    u (by ((try simp only [Handle] at *); omega)) (by omega) hpad.2

/-- **The flush's walk from the pads below `PT` and the edge at `PT`**: `TiledS2 st PT`, `PadsBelow st us PT`,
`EdgeZAt st us PT` and `st.WF2` give `TiledTo2 st us PT`. -/
theorem TiledTo2.of_padsBelow {st : Store} {us : List (BitVec 32)} {PT : Nat} (hwf : st.WF2) (ht : TiledS2 st PT)
    (hz : PadsBelow st us PT) (hedge : EdgeZAt st us PT) : TiledTo2 st us PT := by
  refine TilesS2.toTiles2W hwf ht (fun u h2 hu hpad => ?_)
    (fun g e hg hlt => by have := (hwf.span g e hg).1; ((try simp only [Handle] at *); omega))
  obtain ⟨⟨g, e, hg, hge⟩, hnext⟩ := TiledS2.pad_class ht u h2 hu hpad
  rcases hnext with hr | hb
  · exact hz u hu hpad ⟨g, e, hg, hge⟩ hr
  · have h0 := hedge g e hg (by ((try simp only [Handle] at *); omega))
    rw [show PT - 1 = u by omega] at h0
    exact h0

theorem PadsBelow.of_grow {st st' : Store} {us us' : List (BitVec 32)} {PT : Nat} (hz : PadsBelow st us PT)
    (hedge : EdgeZAt st us PT) (hPT : PT ≤ st.top)
    (hold : ∀ (h : Handle) (e : Entry), st.nodes[h]? = some e → st'.nodes[h]? = some e)
    (hnew : ∀ (h : Handle) (e : Entry), st'.nodes[h]? = some e → st.nodes[h]? = some e ∨ st.top ≤ h)
    (hk : ∀ u, u < st.top → st'.PadAt u → us'.getD u 0 = us.getD u 0) : PadsBelow st' us' PT := by
  intro u hu hpad' hl hr
  have hut : u < st.top := Nat.lt_of_lt_of_le hu hPT
  rw [hk u hut hpad']
  have hpad : st.PadAt u := ⟨hpad'.1, fun h e he hcov => hpad'.2 h e (hold h e he) hcov⟩
  obtain ⟨g, e, hg, hge⟩ := hl
  have hg0 : st.nodes[g]? = some e := by
    rcases hnew g e hg with h0 | hge'
    · exact h0
    · exfalso; have := Node.units_pos e.node; ((try simp only [Handle] at *); omega)
  obtain ⟨e1, he1⟩ := hr
  rcases hnew (u + 1) e1 he1 with h1 | hge1
  · exact hz u hu hpad ⟨g, e, hg0, hge⟩ ⟨e1, h1⟩
  ·
    have h0 := hedge g e hg0 (by ((try simp only [Handle] at *); omega))
    rw [show PT - 1 = u by omega] at h0
    exact h0

/-- A node of `st'` below `PT` is a node of `st` with the same `Node`, when the two agree on `node?` below `PT`. -/
theorem nodes_of_node?_below {st st' : Store} {PT : Nat} (hk : ∀ h, h < PT → st'.node? h = st.node? h)
    {h : Handle} {e : Entry} (hh : h < PT) (he : st'.nodes[h]? = some e) :
    ∃ e0 : Entry, st.nodes[h]? = some e0 ∧ e0.node = e.node := by
  have h1 := hk h hh
  simp only [Store.node?, he, Option.map_some] at h1
  cases hc : st.nodes[h]? with
  | none => rw [hc] at h1; cases h1
  | some e0 => rw [hc] at h1; exact ⟨e0, rfl, (Option.some.inj h1).symm⟩

/-- **Kept by a step that keeps the nodes below `PT` (`node?`) and the units below `PT`**, with the edge at `PT`
for the unit `PT - 1` (a retop, the zero step, a keep step of the flush). -/
theorem PadsBelow.of_below {st st' : Store} {us us' : List (BitVec 32)} {PT : Nat} (hz : PadsBelow st us PT)
    (hedge : EdgeZAt st us PT) (hk : ∀ h, h < PT → st'.node? h = st.node? h)
    (hus : ∀ u, u < PT → us'.getD u 0 = us.getD u 0) : PadsBelow st' us' PT := by
  intro u hu hpad' hl hr
  rw [hus u hu]
  have hpad : st.PadAt u := by
    refine ⟨hpad'.1, fun h e0 he0 hcov => ?_⟩
    have hh : h < PT := by ((try simp only [Handle] at *); omega)
    have h1 := hk h hh
    simp only [Store.node?, he0, Option.map_some] at h1
    cases hc : st'.nodes[h]? with
    | none => rw [hc] at h1; cases h1
    | some e' =>
      rw [hc] at h1
      have hee : e'.node = e0.node := Option.some.inj h1
      exact hpad'.2 h e' hc (by rw [hee]; exact hcov)
  obtain ⟨g, e, hg, hge⟩ := hl
  have hpos := Node.units_pos e.node
  obtain ⟨e0, hg0, hee⟩ := nodes_of_node?_below hk (by ((try simp only [Handle] at *); omega)) hg
  have hge0 : g + e0.node.units = u := by rw [hee]; exact hge
  obtain ⟨e1, he1⟩ := hr
  rcases Nat.lt_or_ge (u + 1) PT with hlt | hge1
  · obtain ⟨e2, he2, -⟩ := nodes_of_node?_below hk hlt he1
    exact hz u hu hpad ⟨g, e0, hg0, hge0⟩ ⟨e2, he2⟩
  · have h0 := hedge g e0 hg0 (by ((try simp only [Handle] at *); omega))
    rw [show PT - 1 = u by omega] at h0
    exact h0

end ConLecheX86.Model.Store
