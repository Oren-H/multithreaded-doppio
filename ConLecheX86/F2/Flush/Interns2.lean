import ConLecheX86.F2.Store.InternC2
import ConLecheX86.F2.Flush.TiledS2Flush

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.Model.Store

/-- Every node ends at or below the top, in units. -/
def NodesBelow2 (st : Store) : Prop :=
  ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → h + ent.node.units ≤ st.top

theorem WF2.nodesBelow2 {st : Store} (hwf : st.WF2) : st.NodesBelow2 :=
  fun h ent he => (hwf.span h ent he).2

theorem nodesBelow2_empty2 (cap : Nat) : (Store.empty2 cap).NodesBelow2 := by
  intro h ent he
  simp [Store.empty2] at he

/-- The empty store of the second form (top at unit 2) is tiled to its top. -/
theorem tiledS2_empty2 (cap : Nat) : (Store.empty2 cap).TiledS2 (Store.empty2 cap).top :=
  TilesS2.refl 2

/-- No node starts at or above the top. -/
theorem NodesBelow2.free {st : Store} (hb : st.NodesBelow2) :
    ∀ g : Handle, st.top ≤ g → st.nodes[g]? = none := by
  intro g hg
  cases he : st.nodes[g]? with
  | none => rfl
  | some ent =>
    have hs := hb g ent he
    have hu := Node.units_pos ent.node
    exact absurd hs (by ((try simp only [Handle] at *); omega))

/-- Two tiled ranges end to end. -/
theorem TilesS2.trans {st : Store} {a b c : Nat} (h1 : TilesS2 st a b) (h2 : TilesS2 st b c) :
    TilesS2 st a c := by
  induction h1 with
  | refl => exact h2
  | node a b ent he _ ih => exact .node a c ent he (ih h2)
  | pad a b hodd hnone _ ih => exact .pad a c hodd hnone (ih h2)

/-- **A node added at its placement keeps the tiling to the top**: the old tiling carries over (the new node is at or
above the old top) and units `[top, top')` are the new node at `top`, or the pad `top` and the node at `top + 1` (a
node that is not 12 bytes at an odd top). -/
theorem TiledS2.addNode2_below {st : Store} (v : Node) (hb : st.NodesBelow2) (hT : st.TiledS2 st.top) :
    (addNode2 st v).TiledS2 (addNode2 st v).top := by
  have hpl := top_le_place st.top v
  have hold : TilesS2 (addNode2 st v) 2 st.top :=
    TilesS2.mono (fun g ent he => by
        rw [addNode2_nodes, if_neg (by
          have := hb g ent he; have := Node.units_pos ent.node
          ((try simp only [Handle] at *); omega))]
        exact he) hT
      (fun g hg hnone => by
        rw [addNode2_nodes, if_neg (by ((try simp only [Handle] at *); omega))]
        exact hnone)
  have hnew : TilesS2 (addNode2 st v) st.top (placeU st.top v + v.units) := by
    rcases place_eq_or_pad st.top v with hp | ⟨_, hodd, hp⟩
    · refine .node st.top _ ⟨v, hdrOf st v⟩ ?_ ?_
      · rw [addNode2_nodes, if_pos hp]
      · rw [hp]; exact .refl _
    · refine .pad st.top _ hodd ?_ ?_
      · rw [addNode2_nodes, if_neg (by rw [hp]; omega)]
        exact hb.free st.top (Nat.le_refl _)
      · refine .node (st.top + 1) _ ⟨v, hdrOf st v⟩ ?_ ?_
        · rw [addNode2_nodes, if_pos hp]
        · rw [hp]; exact .refl _
  exact TilesS2.trans hold hnew

theorem NodesBelow2.addNode2 {st : Store} (v : Node) (hb : st.NodesBelow2) : (addNode2 st v).NodesBelow2 := by
  intro g ent he
  have hpl := top_le_place st.top v
  rw [addNode2_nodes] at he
  show g + ent.node.units ≤ placeU st.top v + v.units
  split at he
  · rename_i hg; cases he; subst hg; exact Nat.le_refl _
  · have := hb g ent he
    ((try simp only [Handle] at *); omega)

/-- **One `intern2` keeps the tiling to the top**: found, the store is the same;
added, `addNode2`. -/
theorem TiledS2.of_intern2_below {st st' : Store} {v : Node} {h : Handle} (hb : st.NodesBelow2)
    (hi : st.intern2 v = some (h, st')) (hT : st.TiledS2 st.top) : st'.TiledS2 st'.top := by
  rcases intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact hT
  · exact TiledS2.addNode2_below v hb hT

/-- One `intern2` keeps `NodesBelow2`. -/
theorem NodesBelow2.intern2 {st st' : Store} {v : Node} {h : Handle} (hb : st.NodesBelow2)
    (hi : st.intern2 v = some (h, st')) : st'.NodesBelow2 := by
  rcases intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact hb
  · exact NodesBelow2.addNode2 v hb

/-- **The chunk makers' top move keeps the tiling**: from `top` to `placeU top v` is nothing, or the pad at an odd
`top` (no node starts there). -/
theorem TiledS2.padTop2 {st : Store} (v : Node) (hb : st.NodesBelow2) (hT : st.TiledS2 st.top) :
    (st.padTop2 v).TiledS2 (st.padTop2 v).top := by
  have hext : TilesS2 (st.padTop2 v) 2 st.top :=
    TilesS2.mono (fun g ent he => by rw [padTop2_nodes]; exact he) hT (fun g _ hn => by rw [padTop2_nodes]; exact hn)
  show TilesS2 (st.padTop2 v) 2 (placeU st.top v)
  rcases place_eq_or_pad st.top v with hp | ⟨_, hodd, hp⟩
  · rw [hp]; exact hext
  · rw [hp]
    exact TilesS2.trans hext (.pad st.top _ hodd (hb.free st.top (Nat.le_refl _)) (.refl _))

theorem NodesBelow2.padTop2 {st : Store} (v : Node) (hb : st.NodesBelow2) : (st.padTop2 v).NodesBelow2 := by
  intro g ent he
  have := hb g ent he
  have := top_le_place st.top v
  show g + ent.node.units ≤ placeU st.top v
  ((try simp only [Handle] at *); omega)

/-- The hit state keeps the tiling to the top: a level list leaves the store as it is, another chunk kind is
`padTop2`. -/
theorem TiledS2.hitSt {st : Store} (v : Node) (hb : st.NodesBelow2) (hT : st.TiledS2 st.top) :
    (st.hitSt v).TiledS2 (st.hitSt v).top := by
  rw [hitSt_eq]; split
  · exact hT
  · exact TiledS2.padTop2 v hb hT

/-- The hit state keeps `NodesBelow2`. -/
theorem NodesBelow2.hitSt {st : Store} (v : Node) (hb : st.NodesBelow2) : (st.hitSt v).NodesBelow2 := by
  rw [hitSt_eq]; split
  · exact hb
  · exact NodesBelow2.padTop2 v hb

/-- **One `internC2` keeps the tiling to the top** (the image of `Store.intern` after store's remap): found at a fixed
kind, the same store; found at a chunk kind, the hit state (`hitSt`); added, `addNode2`. -/
theorem TiledS2.of_internC2_below {st st' : Store} {v : Node} {h : Handle} (hb : st.NodesBelow2)
    (hi : st.internC2 v = some (h, st')) (hT : st.TiledS2 st.top) : st'.TiledS2 st'.top := by
  rcases internC2_cases hi with ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩⟩ | ⟨_, _, _, _, rfl⟩
  · exact hT
  · exact TiledS2.hitSt v hb hT
  · exact TiledS2.addNode2_below v hb hT

/-- One `internC2` keeps `NodesBelow2`. -/
theorem NodesBelow2.internC2 {st st' : Store} {v : Node} {h : Handle} (hb : st.NodesBelow2)
    (hi : st.internC2 v = some (h, st')) : st'.NodesBelow2 := by
  rcases internC2_cases hi with ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩⟩ | ⟨_, _, _, _, rfl⟩
  · exact hb
  · exact NodesBelow2.hitSt v hb
  · exact NodesBelow2.addNode2 v hb

end ConLecheX86.Model.Store
