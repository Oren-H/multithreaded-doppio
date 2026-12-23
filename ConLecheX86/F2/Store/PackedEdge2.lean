import ConLecheX86.F2.Store.TiledEnd2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Store.PackedEdge

/-- **A pad of the store inside a unit tiling has tag byte 0**, for a tiling whose start no node crosses. -/
theorem tiles2_pad_zero {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) {a b : Nat} (ht : Tiles2 st us a b) :
    (∀ (q : Handle) (e : Entry), st.nodes[q]? = some e → q < a → q + e.node.units ≤ a) →
    ∀ u, a ≤ u → u < b → (∀ (q : Handle) (e : Entry), st.nodes[q]? = some e → ¬ (q ≤ u ∧ u < q + e.node.units)) →
      (us.getD u 0).toNat % 256 = 0 := by
  induction ht with
  | refl a => intro _ u h1 h2; omega
  | node a b ent hn _ ih =>
    intro hbelow u hau hub hcov
    rcases Nat.lt_or_ge u (a + ent.node.units) with hlt | hge
    · exact absurd ⟨hau, hlt⟩ (hcov a ent hn)
    · refine ih ?_ u hge hub hcov
      intro q e hq hlt
      rcases Nat.lt_trichotomy q a with hqa | hqa | hqa
      · have := hbelow q e hq hqa; ((try simp only [Handle] at *); omega)
      · subst hqa; rw [hn] at hq; cases hq; ((try simp only [Handle] at *); omega)
      · have := hwf.apart a ent q e hn hq hqa; ((try simp only [Handle] at *); omega)
  | pad a b _ hnone htag _ ih =>
    intro hbelow u hau hub hcov
    rcases Nat.eq_or_lt_of_le hau with heq | hlt
    · subst heq; exact htag
    · refine ih ?_ u hlt hub hcov
      intro q e hq hlt'
      rcases Nat.lt_or_ge q a with hqa | hqa
      · have := hbelow q e hq hqa; ((try simp only [Handle] at *); omega)
      · have : q = a := by ((try simp only [Handle] at *); omega)
        subst this; rw [hnone] at hq; cases hq

/-- **A store packed to its top has the top edge**: the unit below the top after a node's end has tag byte 0. -/
theorem topEdgeZ2_of_tiled {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (ht : TiledTo2 st us st.top) :
    TopEdgeZ2 st us := by
  intro h e he hend
  have hsp := hwf.span h e he
  have h2u := two_le_units e.node
  refine tiles2_pad_zero hwf ht
    (fun q e' hq hlt => by have := (hwf.span q e' hq).1; ((try simp only [Handle] at *); omega))
    (st.top - 1) (by ((try simp only [Handle] at *); omega)) (by ((try simp only [Handle] at *); omega)) ?_
  intro q e' hq ⟨hle, hlt⟩
  have hsq := hwf.span q e' hq
  have h2q := two_le_units e'.node
  rcases Nat.lt_trichotomy q h with hqh | hqh | hqh
  · have := hwf.apart q e' h e hq he hqh; ((try simp only [Handle] at *); omega)
  · subst hqh; rw [he] at hq; cases hq; ((try simp only [Handle] at *); omega)
  · have := hwf.apart h e q e' he hq hqh; ((try simp only [Handle] at *); omega)

/-- **A node that starts inside a walk ends inside it** (the walk's tiles and the store's nodes do not overlap). -/
theorem TilesS2.node_end_le {st : Store} (hwf : st.WF2) {a b : Nat} (ht : TilesS2 st a b) :
    ∀ (x : Handle) (e : Entry), st.nodes[x]? = some e → a ≤ x → x < b → x + e.node.units ≤ b := by
  induction ht with
  | refl a => intro x e _ h1 h2; ((try simp only [Handle] at *); omega)
  | node a b ent hn hrest ih =>
    intro x e hx hax hxb
    have hle := hrest.le
    rcases Nat.eq_or_lt_of_le hax with heq | hlt
    · subst heq; rw [hn] at hx; cases hx; exact hle
    · exact ih x e hx (hwf.apart a ent x e hn hx hlt) hxb
  | pad a b _ hnone hrest ih =>
    intro x e hx hax hxb
    rcases Nat.eq_or_lt_of_le hax with heq | hlt
    · subst heq; rw [hnone] at hx; cases hx
    · exact ih x e hx hlt hxb

/-- **A unit of a walk is a node's or odd** (the pad tiles are odd). -/
theorem TilesS2.cover_or_odd {st : Store} {a b : Nat} (ht : TilesS2 st a b) :
    ∀ u, a ≤ u → u < b →
      (∃ (x : Handle) (e : Entry), st.nodes[x]? = some e ∧ x ≤ u ∧ u < x + e.node.units) ∨ u % 2 = 1 := by
  induction ht with
  | refl a => intro u h1 h2; omega
  | node a b ent hn _ ih =>
    intro u hau hub
    by_cases hin : u < a + ent.node.units
    · exact Or.inl ⟨a, ent, hn, hau, hin⟩
    · exact ih u (by omega) hub
  | pad a b hodd _ _ ih =>
    intro u hau hub
    rcases Nat.eq_or_lt_of_le hau with heq | hlt
    · subst heq; exact Or.inr hodd
    · exact ih u hlt hub

/-- **The unit below a walk's end after a node's end is a pad of the store** (`TiledW.pt_edge`'s keeper over a
declaration step reads `GrowsW`'s `KPadsKept` at it): no node covers `PT - 1` (one before it would overlap the node
ending there; one starting at it would cross the walk's end, a node being at least 2 units), and the walk's tile at
`PT - 1` is then a pad, odd. -/
theorem TiledS2.padAt_edge {st : Store} (hwf : st.WF2) {PT : Nat} (ht : TiledS2 st PT) {h : Handle} {e : Entry}
    (he : st.nodes[h]? = some e) (hend : h + e.node.units + 1 = PT) : st.PadAt (PT - 1) := by
  have hsp := hwf.span h e he
  have h2u := two_le_units e.node
  have hnc : ∀ (q : Handle) (e' : Entry), st.nodes[q]? = some e' → ¬ (q ≤ PT - 1 ∧ PT - 1 < q + e'.node.units) := by
    intro q e' hq ⟨hle, hlt⟩
    have h2q := two_le_units e'.node
    rcases Nat.lt_trichotomy q h with hqh | hqh | hqh
    · have := hwf.apart q e' h e hq he hqh; ((try simp only [Handle] at *); omega)
    · subst hqh; rw [he] at hq; cases hq; ((try simp only [Handle] at *); omega)
    · have := hwf.apart h e q e' he hq hqh
      have := TilesS2.node_end_le hwf ht q e' hq (by have := (hwf.span q e' hq).1; omega)
        (by ((try simp only [Handle] at *); omega))
      ((try simp only [Handle] at *); omega)
  refine ⟨?_, hnc⟩
  rcases TilesS2.cover_or_odd ht (PT - 1) (by ((try simp only [Handle] at *); omega))
      (by ((try simp only [Handle] at *); omega)) with ⟨x, ex, hx, h1, h2⟩ | hodd
  · exact absurd ⟨h1, h2⟩ (hnc x ex hx)
  · exact hodd

end ConLecheX86.F2.Store.PackedEdge
