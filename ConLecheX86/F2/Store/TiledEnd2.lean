import ConLecheX86.F2.Store.TiledS2
import ConLecheX86.F2.Store.PadsN2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Model.Store

/-- `x` is 2 or the end of a node of `st` (the `hend` of `TiledTo2.of_splitN`). -/
def EndOr2 (st : Store) (x : Nat) : Prop :=
  x = 2 ∨ ∃ (g : Handle) (e : Entry), st.nodes[g]? = some e ∧ g + e.node.units = x

/-- A node of `st` ends one unit below `x`. -/
def EndBelow (st : Store) (x : Nat) : Prop :=
  ∃ (g : Handle) (e : Entry), st.nodes[g]? = some e ∧ g + e.node.units + 1 = x

/-- A walk that starts at an even unit and is not empty starts with a node. -/
theorem TilesS2.node_at_even {st : Store} {a b : Nat} (h : TilesS2 st a b) (hab : a ≠ b) (hev : a % 2 = 0) :
    ∃ e : Entry, st.nodes[a]? = some e := by
  cases h with
  | refl => exact absurd rfl hab
  | node _ _ ent hn _ => exact ⟨ent, hn⟩
  | pad _ _ hodd _ _ => exact absurd hodd (by omega)

/-- **The walk's end**: from a start that is 2 or a node's end, the end is 2 or a node's end, or a node ends one
unit below it (a trailing pad). The second conjunct covers a walk that starts at a node. -/
theorem TilesS2.end_or {st : Store} {a b : Nat} (h : TilesS2 st a b) :
    (EndOr2 st a → EndOr2 st b ∨ EndBelow st b) ∧
    ((∃ e : Entry, st.nodes[a]? = some e) → a ≠ b → EndOr2 st b ∨ EndBelow st b) := by
  induction h with
  | refl a =>
    exact ⟨fun hE => Or.inl hE, fun _ hne => absurd rfl hne⟩
  | node a b ent hn _ ih =>
    have hE : EndOr2 st (a + ent.node.units) := Or.inr ⟨a, ent, hn, rfl⟩
    exact ⟨fun _ => ih.1 hE, fun _ _ => ih.1 hE⟩
  | pad a b hodd hnone hrest ih =>
    refine ⟨fun hE => ?_, fun ⟨e, he⟩ _ => by rw [hnone] at he; cases he⟩
    by_cases hb : a + 1 = b
    ·
      rcases hE with h2 | ⟨g, e, hg, hge⟩
      · exact absurd hodd (by omega)
      · exact Or.inr ⟨g, e, hg, by ((try simp only [Handle] at *); omega)⟩
    ·
      exact ih.2 (hrest.node_at_even hb (by omega)) hb

/-- **Where a pad sits in a walk**: in `TilesS2 st a b` from a start that is 2 or a node's end (or a node's start), a
pad unit `u` of the store in `[a, b)` has a node ending at it, and a node starting right after it or `u + 1 = b`. -/
theorem TilesS2.pad_class {st : Store} {a b : Nat} (h : TilesS2 st a b) :
    (EndOr2 st a → ∀ u, a ≤ u → u < b → st.PadAt u →
      (∃ (g : Handle) (e : Entry), st.nodes[g]? = some e ∧ g + e.node.units = u) ∧
      ((∃ e : Entry, st.nodes[u + 1]? = some e) ∨ u + 1 = b)) ∧
    ((∃ e : Entry, st.nodes[a]? = some e) → ∀ u, a ≤ u → u < b → st.PadAt u →
      (∃ (g : Handle) (e : Entry), st.nodes[g]? = some e ∧ g + e.node.units = u) ∧
      ((∃ e : Entry, st.nodes[u + 1]? = some e) ∨ u + 1 = b)) := by
  induction h with
  | refl a =>
    exact ⟨fun _ u h1 h2 => absurd h2 (by omega), fun _ u h1 h2 => absurd h2 (by omega)⟩
  | node a b ent hn _ ih =>
    have hE : EndOr2 st (a + ent.node.units) := Or.inr ⟨a, ent, hn, rfl⟩
    have key : ∀ u, a ≤ u → u < b → st.PadAt u →
        (∃ (g : Handle) (e : Entry), st.nodes[g]? = some e ∧ g + e.node.units = u) ∧
        ((∃ e : Entry, st.nodes[u + 1]? = some e) ∨ u + 1 = b) := by
      intro u hau hub hpad
      by_cases hin : u < a + ent.node.units
      · exact absurd ⟨hau, hin⟩ (hpad.2 a ent hn)
      · exact ih.1 hE u (by omega) hub hpad
    exact ⟨fun _ => key, fun _ => key⟩
  | pad a b hodd hnone hrest ih =>
    refine ⟨fun hE u hau hub hpad => ?_, fun ⟨e, he⟩ => by rw [hnone] at he; cases he⟩
    rcases Nat.lt_or_ge a u with hlt | hge
    ·
      have hne : a + 1 ≠ b := by omega
      exact ih.2 (hrest.node_at_even hne (by omega)) u (by omega) hub hpad
    · have hu : u = a := by omega
      rw [hu]
      refine ⟨?_, ?_⟩
      · rcases hE with h2 | hend
        · exact absurd hodd (by omega)
        · exact hend
      · by_cases hb : a + 1 = b
        · exact Or.inr hb
        · exact Or.inl (hrest.node_at_even hb (by omega))

/-- **Every pad below the end of a tiling `TiledS2 st PT`** has a node ending at it, and a node starting right after
it or is the last unit `PT - 1` (a pad at unit 1 lies below the walk). -/
theorem TiledS2.pad_class {st : Store} {PT : Nat} (ht : TiledS2 st PT) (u : Nat) (h2 : 2 ≤ u) (hu : u < PT)
    (hpad : st.PadAt u) :
    (∃ (g : Handle) (e : Entry), st.nodes[g]? = some e ∧ g + e.node.units = u) ∧
      ((∃ e : Entry, st.nodes[u + 1]? = some e) ∨ u + 1 = PT) :=
  (TilesS2.pad_class ht).1 (Or.inl rfl) u h2 hu hpad

/-- The walk, with the pads' zero asked only of the pads inside the walk (`TilesS2.toTiles2` asks it of every pad
below the top). -/
theorem TilesS2.toTiles2W {st : Store} {us : List (BitVec 32)} (hwf : st.WF2)
    {a b : Nat} (h : TilesS2 st a b)
    (hz : ∀ u, a ≤ u → u < b → st.PadAt u → (us.getD u 0).toNat % 256 = 0)
    (hbelow : ∀ (g : Handle) (e : Entry), st.nodes[g]? = some e → g < a → g + e.node.units ≤ a) :
    Tiles2 st us a b := by
  induction h with
  | refl a => exact Tiles2.refl a
  | node a b ent hn hrest ih =>
    have hle := hrest.le
    have hu := Node.units_pos ent.node
    refine Tiles2.node a b ent hn (ih (fun u h1 h2 hp => hz u (by omega) h2 hp) ?_)
    intro g e hg hlt
    rcases Nat.lt_trichotomy g a with hga | hga | hga
    · have := hbelow g e hg hga; ((try simp only [Handle] at *); omega)
    · subst hga; rw [hn] at hg; cases hg; ((try simp only [Handle] at *); omega)
    · have := hwf.apart a ent g e hn hg hga; ((try simp only [Handle] at *); omega)
  | pad a b hodd hnone hrest ih =>
    have hab := hrest.le
    refine Tiles2.pad a b hodd hnone ?_ (ih (fun u h1 h2 hp => hz u (by omega) h2 hp) ?_)
    · refine hz a (Nat.le_refl _) (by omega) ⟨hodd, ?_⟩
      intro g e hg ⟨hle, hlt⟩
      rcases Nat.lt_or_ge g a with hga | hga
      · have := hbelow g e hg hga; ((try simp only [Handle] at *); omega)
      · have : g = a := by ((try simp only [Handle] at *); omega)
        subst this; rw [hnone] at hg; cases hg
    · intro g e hg hlt
      rcases Nat.lt_or_ge g a with hga | hga
      · have := hbelow g e hg hga; ((try simp only [Handle] at *); omega)
      · have : g = a := by ((try simp only [Handle] at *); omega)
        subst this; rw [hnone] at hg; cases hg

/-- **The unit below `PT` that follows a node's end has tag byte 0** (`TopEdgeZ2` at a bound `PT` other than the
top: the flush's promotion top below the retopped store's top). -/
def EdgeZAt (st : Store) (us : List (BitVec 32)) (PT : Nat) : Prop :=
  ∀ (h : Handle) (e : Entry), st.nodes[h]? = some e → h + e.node.units + 1 = PT →
    (us.getD (PT - 1) 0).toNat % 256 = 0

/-- `TopEdgeZ2` is `EdgeZAt` at the top. -/
theorem TopEdgeZ2.edgeZAt {st : Store} {us : List (BitVec 32)} (h : TopEdgeZ2 st us) : EdgeZAt st us st.top := h

/-- **The flush's walk from `PadsOK2`, at any bound**: `TiledS2 st PT`, `PadsOK2 st us`, `PT ≤ st.top`, `st.WF2`,
and the walk's last unit is covered: `PT` is the top, or a node starts at `PT`, or `PT` is 2 or a node's end, or the
unit below `PT` after a node's end is 0 (`EdgeZAt`). -/
theorem TiledTo2.of_splitOKAt {st : Store} {us : List (BitVec 32)} {PT : Nat} (hwf : st.WF2) (ht : TiledS2 st PT)
    (hz : PadsOK2 st us) (hPT : PT ≤ st.top)
    (hlast : PT = st.top ∨ (∃ e : Entry, st.nodes[PT]? = some e) ∨ EndOr2 st PT ∨ EdgeZAt st us PT) :
    TiledTo2 st us PT := by
  refine TilesS2.toTiles2W hwf ht (fun u h2 hu hpad => ?_)
    (fun g e hg hlt => by have := (hwf.span g e hg).1; ((try simp only [Handle] at *); omega))
  obtain ⟨⟨g, e, hg, hge⟩, hnext⟩ := TiledS2.pad_class ht u h2 hu hpad
  have hut : u < st.top := by omega
  rcases hnext with hr | hb
  · exact hz.1 u hut hpad ⟨g, e, hg, hge⟩ hr
  · rcases hlast with htop | hr | hE | hedge
    · have h0 := hz.2 g e hg (by ((try simp only [Handle] at *); omega))
      rw [show st.top - 1 = u by omega] at h0
      exact h0
    · exact hz.1 u hut hpad ⟨g, e, hg, hge⟩ (by rw [← hb] at hr; exact hr)
    · rcases hE with h2' | ⟨g', e', hg', hge'⟩
      · exact absurd h2' (by omega)
      exfalso
      have := Node.units_pos e'.node
      exact hpad.2 g' e' hg' ⟨by ((try simp only [Handle] at *); omega), by ((try simp only [Handle] at *); omega)⟩
    · have h0 := hedge g e hg (by ((try simp only [Handle] at *); omega))
      rw [show PT - 1 = u by omega] at h0
      exact h0

/-- **(c) at the top, with no `hend`**: `TiledS2 st st.top`, `PadsOK2 st us` and `st.WF2` give
`TiledTo2 st us st.top`. -/
theorem TiledTo2.of_splitOK {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (ht : TiledS2 st st.top)
    (hz : PadsOK2 st us) : TiledTo2 st us st.top :=
  TiledTo2.of_splitOKAt hwf ht hz (Nat.le_refl _) (Or.inl rfl)

/-- A unit tiling goes up. -/
theorem Tiles2.le2 {st : Store} {us : List (BitVec 32)} {a b : Nat} (h : Tiles2 st us a b) : a ≤ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | node a b ent _ _ ih => omega
  | pad a b _ _ _ _ ih => omega

/-- The first tile of a unit tiling: none, a node that fits, or a pad with tag byte 0. -/
theorem Tiles2.first {st : Store} {us : List (BitVec 32)} {c b : Nat} (h : Tiles2 st us c b) :
    c = b ∨ (∃ ent : Entry, st.nodes[c]? = some ent ∧ c + ent.node.units ≤ b) ∨
      ((us.getD c 0).toNat % 256 = 0 ∧ c < b) := by
  cases h with
  | refl => exact Or.inl rfl
  | node _ _ ent hn hr => exact Or.inr (Or.inl ⟨ent, hn, Tiles2.le2 hr⟩)
  | pad _ _ _ _ htag hr => exact Or.inr (Or.inr ⟨htag, by have := Tiles2.le2 hr; omega⟩)

/-- **The unit below the end of a unit tiling after a node's end is 0**: a node of the walk's range ending one unit
below `b` leaves unit `b - 1` to a pad step (a node starting there would end past `b`), whose tag byte is 0. -/
theorem Tiles2.edge_zero {st : Store} {us : List (BitVec 32)}
    (hap : ∀ (h₁ : Handle) (e₁ : Entry) (h₂ : Handle) (e₂ : Entry), st.nodes[h₁]? = some e₁ →
      st.nodes[h₂]? = some e₂ → h₁ < h₂ → h₁ + e₁.node.units ≤ h₂) {a b : Nat} (h : Tiles2 st us a b) :
    ∀ (g : Handle) (e : Entry), st.nodes[g]? = some e → a ≤ g → g + e.node.units + 1 = b →
      (us.getD (b - 1) 0).toNat % 256 = 0 := by
  induction h with
  | refl a =>
    intro g e _ hag hend
    have := Node.units_pos e.node
    ((try simp only [Handle] at *); omega)
  | node a b ent hn hrest ih =>
    intro g e hg hag hend
    rcases Nat.eq_or_lt_of_le hag with hga | hga
    · rw [← hga, hn] at hg
      cases hg
      rcases Tiles2.first hrest with hb | ⟨ent', _, hle⟩ | ⟨htag, _⟩
      · ((try simp only [Handle] at *); omega)
      · have := two_le_units ent'.node
        ((try simp only [Handle] at *); omega)
      · rw [show b - 1 = a + ent.node.units by ((try simp only [Handle] at *); omega)]
        exact htag
    · have := hap a ent g e hn hg hga
      exact ih g e hg (by ((try simp only [Handle] at *); omega)) hend
  | pad a b _ hnone _ _ ih =>
    intro g e hg hag hend
    rcases Nat.eq_or_lt_of_le hag with hga | hga
    · rw [← hga, hnone] at hg; cases hg
    · exact ih g e hg hga hend

end ConLecheX86.Model.Store
